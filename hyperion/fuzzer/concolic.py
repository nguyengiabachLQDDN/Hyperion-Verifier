"""SMT-Guided Concolic Coverage Test Generator over Hyperion Unified SSA IR."""

from __future__ import annotations

import math
import random
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.octagon import lift_function_from_source
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import (
    ArrayLoadOp,
    ArrayStoreOp,
    AssertOp,
    AssignOp,
    BinaryOp,
    CallOp,
    CondBranchOp,
    Const,
    IRFunction,
    IRValue,
    JumpOp,
    PhiOp,
    ReturnOp,
    SSAVar,
    SinkOp,
    UnaryOp,
)
from hyperion.mutation.engine import IRInterpreter
from hyperion.solver.dpll_smt import (
    DPLLTSolver,
    SymBinOp,
    SymConst,
    SymExpr,
    SymNot,
    SymVar,
    collect_vars,
    eval_sym_expr,
)

_CMP_OPS = {"==", "!=", "<", "<=", ">", ">="}
_NEG_CMP = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", "<=": ">", ">": "<="}
_FLIP_CMP = {"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}
_TAINT_TOKENS = ("input", "user", "query", "payload", "cmd", "packet", "raw", "untrusted")


def _to_sym(val: IRValue, env: Dict[str, SymExpr]) -> SymExpr:
    if isinstance(val, Const):
        if isinstance(val.value, bool):
            return SymConst(1 if val.value else 0)
        if isinstance(val.value, (int, float)):
            return SymConst(int(val.value))
        return SymConst(len(str(val.value)))
    if isinstance(val, SSAVar):
        return env.get(val.key(), SymVar(val.name))
    return SymConst(0)


def _simplify(expr: SymExpr) -> SymExpr:
    if isinstance(expr, (SymVar, SymConst)):
        return expr
    if isinstance(expr, SymNot):
        inner = _simplify(expr.expr)
        if isinstance(inner, SymConst):
            return SymConst(0 if inner.value else 1)
        if isinstance(inner, SymNot):
            return inner.expr
        if isinstance(inner, SymBinOp) and inner.op in _NEG_CMP:
            return _simplify(SymBinOp(_NEG_CMP[inner.op], inner.left, inner.right))
        return SymNot(inner)
    if isinstance(expr, SymBinOp):
        l = _simplify(expr.left)
        r = _simplify(expr.right)
        op = expr.op
        if isinstance(l, SymConst) and isinstance(r, SymConst):
            a, b = l.value, r.value
            if op == "+":
                return SymConst(a + b)
            if op == "-":
                return SymConst(a - b)
            if op == "*":
                return SymConst(a * b)
            if op == "//" and b != 0:
                return SymConst(a // b)
            if op == "/" and b != 0 and a % b == 0:
                return SymConst(a // b)
            if op == "%" and b != 0:
                return SymConst(a % b)
            if op == "==":
                return SymConst(1 if a == b else 0)
            if op == "!=":
                return SymConst(1 if a != b else 0)
            if op == "<":
                return SymConst(1 if a < b else 0)
            if op == "<=":
                return SymConst(1 if a <= b else 0)
            if op == ">":
                return SymConst(1 if a > b else 0)
            if op == ">=":
                return SymConst(1 if a >= b else 0)
            if op == "and":
                return SymConst(1 if (a != 0 and b != 0) else 0)
            if op == "or":
                return SymConst(1 if (a != 0 or b != 0) else 0)
        if op in ("+", "-") and isinstance(r, SymConst) and r.value == 0:
            return l
        if op == "+" and isinstance(l, SymConst) and l.value == 0:
            return r
        if op == "*":
            if (isinstance(l, SymConst) and l.value == 0) or (isinstance(r, SymConst) and r.value == 0):
                return SymConst(0)
            if isinstance(r, SymConst) and r.value == 1:
                return l
            if isinstance(l, SymConst) and l.value == 1:
                return r
        if op in _CMP_OPS and isinstance(l, SymConst) and isinstance(r, SymVar):
            l, r, op = r, l, _FLIP_CMP[op]
        return SymBinOp(op, l, r)
    return expr


def _flatten_conjuncts(expr: SymExpr, out: List[SymExpr]) -> None:
    s = _simplify(expr)
    if isinstance(s, SymBinOp) and s.op == "and":
        _flatten_conjuncts(s.left, out)
        _flatten_conjuncts(s.right, out)
    elif isinstance(s, SymNot) and isinstance(s.expr, SymBinOp) and s.expr.op == "or":
        _flatten_conjuncts(SymNot(s.expr.left), out)
        _flatten_conjuncts(SymNot(s.expr.right), out)
    else:
        out.append(s)


def _extract_affine(expr: SymExpr) -> Optional[Tuple[Dict[str, int], int]]:
    """Extract linear form (coeffs, const) representing sum(c_i * v_i) + const."""
    if isinstance(expr, SymConst):
        return {}, int(expr.value)
    if isinstance(expr, SymVar):
        return {expr.name: 1}, 0
    if isinstance(expr, SymBinOp):
        if expr.op in ("+", "-"):
            lf = _extract_affine(expr.left)
            rf = _extract_affine(expr.right)
            if lf is None or rf is None:
                return None
            sign = 1 if expr.op == "+" else -1
            coeffs = dict(lf[0])
            for k, v in rf[0].items():
                nv = coeffs.get(k, 0) + sign * v
                if nv == 0:
                    coeffs.pop(k, None)
                else:
                    coeffs[k] = nv
            return coeffs, lf[1] + sign * rf[1]
        if expr.op == "*":
            lf = _extract_affine(expr.left)
            rf = _extract_affine(expr.right)
            if lf is None or rf is None:
                return None
            if not lf[0]:
                k = lf[1]
                return ({v: c * k for v, c in rf[0].items() if c * k != 0}, rf[1] * k)
            if not rf[0]:
                k = rf[1]
                return ({v: c * k for v, c in lf[0].items() if c * k != 0}, lf[1] * k)
    return None


def _collect_consts(expr: SymExpr, out: List[int]) -> None:
    if isinstance(expr, SymConst):
        out.append(int(expr.value))
    elif isinstance(expr, SymNot):
        _collect_consts(expr.expr, out)
    elif isinstance(expr, SymBinOp):
        _collect_consts(expr.left, out)
        _collect_consts(expr.right, out)


def _check_all(atoms: List[SymExpr], model: Dict[str, int]) -> bool:
    for a in atoms:
        val = eval_sym_expr(a, model)
        if not val:
            return False
    return True


def _solve_affine_witness(
    atoms: List[SymExpr],
    var_names: List[str],
    seed_inputs: Dict[str, int],
    lo_bound: int,
    hi_bound: int,
) -> Optional[Dict[str, int]]:
    """Solve conjunction containing linear equations (e.g. x * 7 + y == 91) exactly over Z."""
    bounds: Dict[str, List[int]] = {v: [lo_bound, hi_bound] for v in var_names}
    eqs: List[Tuple[Dict[str, int], int]] = []
    ineqs: List[Tuple[Dict[str, int], str, int]] = []

    for a in atoms:
        if not isinstance(a, SymBinOp) or a.op not in _CMP_OPS:
            continue
        lf = _extract_affine(a.left)
        rf = _extract_affine(a.right)
        if lf is None or rf is None:
            continue
        coeffs = dict(lf[0])
        for k, v in rf[0].items():
            nv = coeffs.get(k, 0) - v
            if nv == 0:
                coeffs.pop(k, None)
            else:
                coeffs[k] = nv
        # sum(coeffs * var) op rhs
        rhs = rf[1] - lf[1]
        if len(coeffs) == 1:
            vname, k = next(iter(coeffs.items()))
            if k < 0:
                k = -k
                rhs = -rhs
                op = _FLIP_CMP[a.op]
            else:
                op = a.op
            lo, hi = bounds[vname]
            if op == "==":
                if rhs % k != 0:
                    return None
                q = rhs // k
                bounds[vname] = [max(lo, q), min(hi, q)]
            elif op == "<":
                q = (rhs - 1) // k
                bounds[vname][1] = min(hi, q)
            elif op == "<=":
                q = rhs // k
                bounds[vname][1] = min(hi, q)
            elif op == ">":
                q = (rhs // k) + 1
                bounds[vname][0] = max(lo, q)
            elif op == ">=":
                q = math.ceil(rhs / k)
                bounds[vname][0] = max(lo, q)
            if bounds[vname][0] > bounds[vname][1]:
                return None
        elif coeffs:
            if a.op == "==":
                eqs.append((coeffs, rhs))
            else:
                ineqs.append((coeffs, a.op, rhs))

    # Build base model near seed clamped into tight interval bounds
    base: Dict[str, int] = {}
    for v in var_names:
        lo, hi = bounds[v]
        sv = int(seed_inputs.get(v, 0))
        base[v] = max(lo, min(hi, sv))

    if not eqs:
        if _check_all(atoms, base):
            return base
        # Try small sweep across unit-coefficient inequalities
        for v in var_names:
            lo, hi = bounds[v]
            for cand_val in (0, 1, -1, lo, hi):
                if lo <= cand_val <= hi:
                    cand = dict(base)
                    cand[v] = cand_val
                    if _check_all(atoms, cand):
                        return cand
        return None

    # Primary linear Diophantine back-substitution (prefer coeff ±1 pivot)
    primary_coeffs, primary_rhs = eqs[0]
    pivot = None
    for v, c in primary_coeffs.items():
        if abs(c) == 1:
            pivot = v
            break
    if pivot is None:
        pivot = min(primary_coeffs.keys(), key=lambda v: abs(primary_coeffs[v]))
    p_coeff = primary_coeffs[pivot]
    others = [v for v in primary_coeffs if v != pivot]

    # Single sweep on first free variable (handles 2-var and n-var affine equations fast)
    if len(others) == 1:
        ov = others[0]
        o_lo, o_hi = bounds[ov]
        p_lo, p_hi = bounds[pivot]
        seed_o = base[ov]
        probe_vals: List[int] = []
        seen_p: Set[int] = set()
        for v in [seed_o, 0, 1, -1, 13, 10, 7, 5, 2, -2, o_lo, o_hi]:
            if o_lo <= v <= o_hi and v not in seen_p:
                seen_p.add(v)
                probe_vals.append(v)
        # Expand systematically around 0 and seed within a reasonable window
        window_lo = max(o_lo, -256)
        window_hi = min(o_hi, 256)
        for v in range(window_lo, window_hi + 1):
            if v not in seen_p:
                probe_vals.append(v)
        for oval in probe_vals:
            rem = primary_rhs - primary_coeffs[ov] * oval
            if rem % p_coeff != 0:
                continue
            pval = rem // p_coeff
            if not (p_lo <= pval <= p_hi):
                continue
            cand = dict(base)
            cand[ov] = oval
            cand[pivot] = pval
            if _check_all(atoms, cand):
                return cand
    else:
        # Multi-variable: pin all but 2 variables to base/0/lo/hi and solve the remaining pair
        free_var = others[0]
        rest = others[1:]
        f_lo, f_hi = bounds[free_var]
        p_lo, p_hi = bounds[pivot]
        base_configs = [dict(base)]
        zero_cfg = dict(base)
        for rv in rest:
            rlo, rhi = bounds[rv]
            zero_cfg[rv] = max(rlo, min(rhi, 0))
        base_configs.append(zero_cfg)
        for cfg in base_configs:
            fixed_sum = sum(primary_coeffs[rv] * cfg[rv] for rv in rest)
            for fval in range(max(f_lo, -128), min(f_hi, 128) + 1):
                rem = primary_rhs - fixed_sum - primary_coeffs[free_var] * fval
                if rem % p_coeff != 0:
                    continue
                pval = rem // p_coeff
                if not (p_lo <= pval <= p_hi):
                    continue
                cand = dict(cfg)
                cand[free_var] = fval
                cand[pivot] = pval
                if _check_all(atoms, cand):
                    return cand

    # Also test secondary equations using same pivot rule
    for sec_coeffs, sec_rhs in eqs[1:]:
        cand = _solve_affine_witness(
            [SymBinOp("==", _coeffs_to_expr(sec_coeffs), SymConst(sec_rhs))] + atoms,
            var_names,
            seed_inputs,
            lo_bound,
            hi_bound,
        )
        if cand is not None:
            return cand
    return None


def _coeffs_to_expr(coeffs: Dict[str, int]) -> SymExpr:
    acc: Optional[SymExpr] = None
    for v, c in coeffs.items():
        term: SymExpr = SymVar(v) if c == 1 else SymBinOp("*", SymVar(v), SymConst(c))
        acc = term if acc is None else SymBinOp("+", acc, term)
    return acc or SymConst(0)


def _solve_constraints_dpllt(
    constraints: List[SymExpr],
    param_names: List[str],
    seed_inputs: Dict[str, int],
) -> Tuple[str, Dict[str, int]]:
    """Solve path constraints via DPLLTSolver with linear Diophantine witness fallback."""
    atoms: List[SymExpr] = []
    for c in constraints:
        _flatten_conjuncts(c, atoms)

    if not atoms:
        return "SAT", {p: int(seed_inputs.get(p, 0)) for p in param_names}

    # Constant contradiction check
    for a in atoms:
        if not collect_vars(a) and not eval_sym_expr(a, {}):
            return "UNSAT", {}

    consts: List[int] = []
    vars_found: Set[str] = set()
    for a in atoms:
        _collect_consts(a, consts)
        collect_vars(a, vars_found)

    lo_c = min(consts) if consts else 0
    hi_c = max(consts) if consts else 0
    lo_dyn = max(-4096, min(-128, lo_c - 32))
    hi_dyn = min(4096, max(128, hi_c + 32))

    # Pass 1: Direct DPLL(T) solve
    solver = DPLLTSolver(default_lo=lo_dyn, default_hi=hi_dyn)
    res = solver.solve(atoms, max_steps=640)
    if res.status == "SAT" and _check_all(atoms, res.model):
        return "SAT", {p: int(res.model.get(p, seed_inputs.get(p, 0))) for p in param_names}

    # Pass 2: Try compact non-negative / centered windows directly in DPLL(T)
    if res.status == "UNKNOWN":
        for dlo, dhi in ((0, max(64, min(256, hi_c + 16))), (-64, 64)):
            retry = DPLLTSolver(default_lo=dlo, default_hi=dhi).solve(atoms, max_steps=640)
            if retry.status == "SAT" and _check_all(atoms, retry.model):
                return "SAT", {p: int(retry.model.get(p, seed_inputs.get(p, 0))) for p in param_names}

    # Pass 3: Linear affine equation back-substitution + DPLL(T) confirmation
    sorted_vars = sorted(vars_found)
    if sorted_vars:
        witness = _solve_affine_witness(atoms, sorted_vars, seed_inputs, lo_dyn, hi_dyn)
        if witness is not None:
            # Confirm witness with DPLLTSolver over tightened witness constraints
            pinned = atoms + [SymBinOp("==", SymVar(v), SymConst(witness[v])) for v in sorted_vars]
            confirm = DPLLTSolver(default_lo=lo_dyn, default_hi=hi_dyn).solve(pinned, max_steps=160)
            if confirm.status == "SAT":
                return "SAT", {p: int(confirm.model.get(p, seed_inputs.get(p, 0))) for p in param_names}
            if _check_all(atoms, witness):
                return "SAT", {p: int(witness.get(p, seed_inputs.get(p, 0))) for p in param_names}

    return res.status, {}


def _concolic_trace(
    fn: IRFunction,
    inputs: Dict[str, Any],
    gas_limit: int = 4000,
) -> Dict[str, Any]:
    """Execute SSA function concretely while capturing CFG edges, symbolic constraints & defects."""
    env: Dict[str, Any] = {}
    sym_env: Dict[str, SymExpr] = {}
    arrays: Dict[str, List[Any]] = {}
    tainted: Set[str] = set()

    for p in fn.params:
        val = inputs.get(p.name, 0)
        env[p.key()] = list(val) if isinstance(val, list) else val
        sym_env[p.key()] = SymVar(p.name)
        if any(tok in p.name.lower() for tok in _TAINT_TOKENS):
            tainted.add(p.key())

    def val_of(v: IRValue) -> Any:
        if isinstance(v, Const):
            return v.value
        if isinstance(v, SSAVar):
            return env.get(v.key(), 0)
        return 0

    def is_tainted(v: IRValue) -> bool:
        return isinstance(v, SSAVar) and v.key() in tainted

    cur_bid: Optional[int] = fn.entry_id
    prev_bid: Optional[int] = None
    edges: Set[Tuple[int, int]] = set()
    trace_blocks: List[int] = []
    constraints: List[SymExpr] = []
    branch_records: List[Dict[str, Any]] = []
    defect_sites: List[Dict[str, Any]] = []
    defect: Optional[Dict[str, Any]] = None
    steps = 0

    while cur_bid is not None and cur_bid in fn.blocks:
        trace_blocks.append(cur_bid)
        blk = fn.blocks[cur_bid]
        next_bid: Optional[int] = None

        for ins in blk.instructions:
            steps += 1
            if steps > gas_limit:
                defect = {
                    "kind": "TIMEOUT",
                    "error": "gas_limit_exceeded",
                    "line": ins.line,
                }
                cur_bid = None
                break

            if isinstance(ins, PhiOp):
                chosen: Optional[IRValue] = None
                if prev_bid is not None:
                    for pb, pv in ins.incomings:
                        if pb == prev_bid:
                            chosen = pv
                            break
                if chosen is None and ins.incomings:
                    chosen = ins.incomings[0][1]
                if ins.dest is not None:
                    env[ins.dest.key()] = val_of(chosen) if chosen is not None else 0
                    sym_env[ins.dest.key()] = _to_sym(chosen, sym_env) if chosen is not None else SymConst(0)
                    if chosen is not None and is_tainted(chosen):
                        tainted.add(ins.dest.key())

            elif isinstance(ins, AssignOp):
                if ins.dest is not None:
                    env[ins.dest.key()] = val_of(ins.src)
                    sym_env[ins.dest.key()] = _to_sym(ins.src, sym_env)
                    if is_tainted(ins.src):
                        tainted.add(ins.dest.key())

            elif isinstance(ins, UnaryOp):
                opd = val_of(ins.operand)
                opd_sym = _to_sym(ins.operand, sym_env)
                try:
                    if ins.op == "-":
                        res = -opd
                        sres: SymExpr = SymBinOp("-", SymConst(0), opd_sym)
                    elif ins.op in ("not", "!"):
                        res = not bool(opd)
                        sres = SymNot(opd_sym)
                    elif ins.op == "~":
                        res = ~int(opd)
                        sres = SymBinOp("-", SymConst(-1), opd_sym)
                    else:
                        res = opd
                        sres = opd_sym
                except Exception as exc:
                    defect = {"kind": "RUNTIME_TRAP", "error": str(exc), "line": ins.line}
                    cur_bid = None
                    break
                if ins.dest is not None:
                    env[ins.dest.key()] = res
                    sym_env[ins.dest.key()] = _simplify(sres)
                    if is_tainted(ins.operand):
                        tainted.add(ins.dest.key())

            elif isinstance(ins, BinaryOp):
                lv = val_of(ins.left)
                rv = val_of(ins.right)
                ls = _to_sym(ins.left, sym_env)
                rs = _to_sym(ins.right, sym_env)
                op = ins.op
                if op in ("/", "//", "%"):
                    defect_sites.append(
                        {
                            "kind": "DIV_BY_ZERO",
                            "prefix": list(constraints),
                            "trigger": SymBinOp("==", rs, SymConst(0)),
                            "line": ins.line,
                        }
                    )
                    if rv == 0:
                        err = "zero_division" if op != "%" else "zero_modulo"
                        defect = {"kind": "DIV_BY_ZERO", "error": err, "line": ins.line}
                        cur_bid = None
                        break
                try:
                    if op == "+":
                        res = lv + rv
                    elif op == "-":
                        res = lv - rv
                    elif op == "*":
                        res = lv * rv
                    elif op == "/":
                        res = lv / rv
                    elif op == "//":
                        res = lv // rv
                    elif op == "%":
                        res = lv % rv
                    elif op == "==":
                        res = lv == rv
                    elif op == "!=":
                        res = lv != rv
                    elif op == "<":
                        res = lv < rv
                    elif op == "<=":
                        res = lv <= rv
                    elif op == ">":
                        res = lv > rv
                    elif op == ">=":
                        res = lv >= rv
                    elif op == "and":
                        res = bool(lv) and bool(rv)
                    elif op == "or":
                        res = bool(lv) or bool(rv)
                    elif op == "&":
                        res = int(lv) & int(rv)
                    elif op == "|":
                        res = int(lv) | int(rv)
                    elif op == "^":
                        res = int(lv) ^ int(rv)
                    elif op == "<<":
                        res = int(lv) << max(0, min(int(rv), 16))
                    elif op == ">>":
                        res = int(lv) >> max(0, min(int(rv), 16))
                    else:
                        res = 0
                except Exception as exc:
                    defect = {"kind": "RUNTIME_TRAP", "error": str(exc), "line": ins.line}
                    cur_bid = None
                    break
                if ins.dest is not None:
                    env[ins.dest.key()] = res
                    sym_env[ins.dest.key()] = _simplify(SymBinOp(op, ls, rs))
                    if is_tainted(ins.left) or is_tainted(ins.right):
                        tainted.add(ins.dest.key())

            elif isinstance(ins, CallOp):
                if ins.dest is not None:
                    if ins.callee == "alloc_array" and ins.args:
                        sz = max(0, min(int(val_of(ins.args[0])), 256))
                        arrays[ins.dest.key()] = [0] * sz
                        env[ins.dest.key()] = arrays[ins.dest.key()]
                        sym_env[ins.dest.key()] = SymConst(0)
                    elif ins.callee == "len" and ins.args:
                        arg0 = val_of(ins.args[0])
                        ln_v = len(arg0) if hasattr(arg0, "__len__") else 0
                        env[ins.dest.key()] = ln_v
                        sym_env[ins.dest.key()] = SymConst(ln_v)
                    elif ins.callee == "select" and len(ins.args) == 3:
                        cval = bool(val_of(ins.args[0]))
                        chosen_a = ins.args[1] if cval else ins.args[2]
                        env[ins.dest.key()] = val_of(chosen_a)
                        sym_env[ins.dest.key()] = _to_sym(chosen_a, sym_env)
                    else:
                        acc = sum(
                            int(val_of(a)) for a in ins.args if isinstance(val_of(a), (int, float))
                        )
                        env[ins.dest.key()] = (acc * 31 + len(ins.callee)) & 0xFFFF
                        sym_env[ins.dest.key()] = SymVar(ins.dest.key())
                        if ins.is_taint_source:
                            tainted.add(ins.dest.key())
                        elif ins.is_sanitizer:
                            tainted.discard(ins.dest.key())
                        elif any(is_tainted(a) for a in ins.args):
                            tainted.add(ins.dest.key())

            elif isinstance(ins, (ArrayLoadOp, ArrayStoreOp)):
                arr_v = val_of(ins.array)
                idx_raw = val_of(ins.index)
                idx_v = int(idx_raw) if isinstance(idx_raw, (int, float)) else 0
                idx_sym = _to_sym(ins.index, sym_env)
                known_len = len(arr_v) if isinstance(arr_v, list) else ins.known_length
                defect_sites.append(
                    {
                        "kind": "BUFFER_OOB",
                        "prefix": list(constraints),
                        "trigger": SymBinOp("<", idx_sym, SymConst(0)),
                        "line": ins.line,
                    }
                )
                if known_len is not None:
                    defect_sites.append(
                        {
                            "kind": "BUFFER_OOB",
                            "prefix": list(constraints),
                            "trigger": SymBinOp(">=", idx_sym, SymConst(known_len)),
                            "line": ins.line,
                        }
                    )
                if isinstance(arr_v, list):
                    if idx_v < 0 or idx_v >= len(arr_v):
                        err = "oob_read" if isinstance(ins, ArrayLoadOp) else "oob_write"
                        defect = {"kind": "BUFFER_OOB", "error": err, "line": ins.line}
                        cur_bid = None
                        break
                    if isinstance(ins, ArrayLoadOp):
                        if ins.dest is not None:
                            env[ins.dest.key()] = arr_v[idx_v]
                            sym_env[ins.dest.key()] = SymVar(ins.dest.key())
                    else:
                        arr_v[idx_v] = val_of(ins.value)
                elif known_len is not None and (idx_v < 0 or idx_v >= known_len):
                    err = "oob_read" if isinstance(ins, ArrayLoadOp) else "oob_write"
                    defect = {"kind": "BUFFER_OOB", "error": err, "line": ins.line}
                    cur_bid = None
                    break
                elif isinstance(ins, ArrayLoadOp) and ins.dest is not None:
                    env[ins.dest.key()] = idx_v
                    sym_env[ins.dest.key()] = idx_sym

            elif isinstance(ins, AssertOp):
                cond_sym = _to_sym(ins.cond, sym_env)
                defect_sites.append(
                    {
                        "kind": "ASSERTION_VIOLATION",
                        "prefix": list(constraints),
                        "trigger": SymNot(cond_sym),
                        "line": ins.line,
                    }
                )
                if not bool(val_of(ins.cond)):
                    defect = {
                        "kind": "ASSERTION_VIOLATION",
                        "error": f"assertion_failed: {ins.message}",
                        "line": ins.line,
                    }
                    cur_bid = None
                    break

            elif isinstance(ins, SinkOp):
                if ins.dest is not None:
                    env[ins.dest.key()] = 1
                    sym_env[ins.dest.key()] = SymConst(1)
                if any(is_tainted(a) for a in ins.args):
                    defect = {
                        "kind": "TAINT_REACHABLE",
                        "error": f"taint_sink_reached: {ins.sink_kind}",
                        "line": ins.line,
                    }
                    cur_bid = None
                    break

            elif isinstance(ins, CondBranchOp):
                taken = bool(val_of(ins.cond))
                cond_sym = _to_sym(ins.cond, sym_env)
                target = ins.true_target if taken else ins.false_target
                alt_target = ins.false_target if taken else ins.true_target
                edges.add((cur_bid, target))
                branch_records.append(
                    {
                        "block_id": cur_bid,
                        "taken_target": target,
                        "alt_target": alt_target,
                        "taken": taken,
                        "prefix": list(constraints),
                        "cond": cond_sym,
                    }
                )
                constraints.append(cond_sym if taken else SymNot(cond_sym))
                next_bid = target
                break

            elif isinstance(ins, JumpOp):
                edges.add((cur_bid, ins.target))
                next_bid = ins.target
                break

            elif isinstance(ins, ReturnOp):
                next_bid = None
                break

        if cur_bid is None:
            break
        prev_bid = cur_bid
        cur_bid = next_bid

    return {
        "edges": edges,
        "trace_blocks": trace_blocks,
        "branch_records": branch_records,
        "defect_sites": defect_sites,
        "defect": defect,
    }


def _collect_seed_consts(fn: IRFunction) -> List[int]:
    vals: Set[int] = {0, 1, -1, 2, -2, 4, 5, 7, 10, -10, 13, 16, 100, -100}
    for blk in fn.blocks.values():
        for ins in blk.instructions:
            for u in ins.uses():
                if isinstance(u, Const) and isinstance(u.value, int) and not isinstance(u.value, bool):
                    if -10000 <= u.value <= 10000:
                        vals.add(u.value)
                        vals.add(u.value - 1)
                        vals.add(u.value + 1)
    return sorted(vals)


def _format_ret_val(v: Any) -> Any:
    if v is None or isinstance(v, (bool, int, str)):
        return v
    if isinstance(v, float):
        return v if math.isfinite(v) else str(v)
    if isinstance(v, list):
        return f"[array len={len(v)}]"
    return repr(v)[:64]


def run_concolic_fuzz(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
    max_iterations: int = 120,
    smt_budget: int = 32,
    seed: int = 42,
) -> Dict[str, Any]:
    """Run hybrid seeded-random + SMT-guided concolic fuzzing over an SSA-lifted function."""
    fn, norm_lang, err = lift_function_from_source(code, language=language, fn_name=fn_name)
    if fn is None:
        return {
            "ok": False,
            "function": fn_name or "",
            "language": norm_lang,
            "iterations": 0,
            "smt_queries": 0,
            "smt_solved": 0,
            "total_edges": 0,
            "covered_edges": 0,
            "coverage_pct": 0.0,
            "coverage_curve": [],
            "corpus": [],
            "crashes": [],
            "summary": err or "Không thể khởi chạy concolic fuzzer.",
        }

    optimize_function_ssa(fn)
    compute_cfg_analysis(fn)

    all_edges: Set[Tuple[int, int]] = set()
    for bid, blk in fn.blocks.items():
        for s in blk.succs:
            if s in fn.blocks:
                all_edges.add((bid, s))
        last = blk.instructions[-1] if blk.instructions else None
        if isinstance(last, CondBranchOp):
            for t in (last.true_target, last.false_target):
                if t in fn.blocks:
                    all_edges.add((bid, t))
        elif isinstance(last, JumpOp) and last.target in fn.blocks:
            all_edges.add((bid, last.target))

    total_edges = len(all_edges)
    param_names = [p.name for p in fn.params]
    rng = random.Random(seed)
    vm = IRInterpreter(gas_limit=4000)
    seed_consts = _collect_seed_consts(fn)

    max_iters = max(1, int(max_iterations))
    budget = max(0, int(smt_budget))

    covered_edges: Set[Tuple[int, int]] = set()
    seen_inputs: Set[Tuple[Tuple[str, int], ...]] = set()
    seen_crashes: Set[Tuple[str, int, str]] = set()
    attempted_branches: Set[Tuple[int, int, int]] = set()
    attempted_defect_queries: Set[Tuple[str, int, int]] = set()

    pending_queue: List[Tuple[Dict[str, int], str]] = []
    # Initial deterministic seeds
    for base_v in (0, 1, -1, 5):
        pending_queue.append(({p: base_v for p in param_names}, "seed"))

    corpus: List[Dict[str, Any]] = []
    interesting_inputs: List[Dict[str, int]] = []
    crashes: List[Dict[str, Any]] = []
    coverage_curve: List[Dict[str, Any]] = []
    branch_worklist: List[Tuple[Dict[str, Any], Dict[str, int]]] = []
    defect_worklist: List[Tuple[Dict[str, Any], Dict[str, int]]] = []

    smt_queries = 0
    smt_solved = 0
    iterations = 0

    def cov_pct() -> float:
        if total_edges == 0:
            return 100.0 if iterations > 0 else 0.0
        return round((len(covered_edges) / total_edges) * 100.0, 2)

    def next_input() -> Tuple[Dict[str, int], str]:
        if pending_queue:
            return pending_queue.pop(0)
        # Prefer mutating interesting corpus entries or sampling seed constants
        if interesting_inputs and rng.random() < 0.45:
            parent = dict(rng.choice(interesting_inputs))
            if param_names:
                k = rng.choice(param_names)
                delta = rng.choice((-10, -7, -1, 1, 2, 7, 10, rng.randint(-32, 32)))
                parent[k] = max(-256, min(256, parent.get(k, 0) + delta))
            return parent, "mutation"
        if rng.random() < 0.35:
            return {p: rng.choice(seed_consts) for p in param_names}, "random"
        return {p: rng.randint(-128, 128) for p in param_names}, "random"

    def try_schedule_smt(cur_inputs: Dict[str, int]) -> bool:
        nonlocal smt_queries, smt_solved
        if smt_queries >= budget:
            return False

        # Priority 1: Negate branches whose opposite edge is still uncovered
        for idx in range(len(branch_worklist) - 1, -1, -1):
            rec, seed_vec = branch_worklist[idx]
            alt_edge = (rec["block_id"], rec["alt_target"])
            bkey = (rec["block_id"], rec["alt_target"], len(rec["prefix"]))
            if alt_edge in covered_edges or bkey in attempted_branches:
                branch_worklist.pop(idx)
                continue
            attempted_branches.add(bkey)
            branch_worklist.pop(idx)
            neg_cond = SymNot(rec["cond"]) if rec["taken"] else rec["cond"]
            query = list(rec["prefix"]) + [neg_cond]
            smt_queries += 1
            status, model = _solve_constraints_dpllt(query, param_names, seed_vec)
            if status == "SAT" and model:
                smt_solved += 1
                pending_queue.insert(0, (model, "smt_concolic"))
                return True
            if smt_queries >= budget:
                return False

        # Priority 2: Target defect-inducing conditions inside already-reached paths
        while defect_worklist and smt_queries < budget:
            site, seed_vec = defect_worklist.pop(0)
            dkey = (site["kind"], site["line"], len(site["prefix"]))
            if dkey in attempted_defect_queries:
                continue
            if any(c["kind"] == site["kind"] and c["line"] == site["line"] for c in crashes):
                continue
            attempted_defect_queries.add(dkey)
            query = list(site["prefix"]) + [site["trigger"]]
            smt_queries += 1
            status, model = _solve_constraints_dpllt(query, param_names, seed_vec)
            if status == "SAT" and model:
                smt_solved += 1
                pending_queue.insert(0, (model, "smt_concolic"))
                return True

        return False

    while iterations < max_iters:
        if not pending_queue and smt_queries < budget:
            try_schedule_smt({})

        cand_inputs, source = next_input()
        inp_key = tuple(sorted((k, int(v)) for k, v in cand_inputs.items()))
        if inp_key in seen_inputs and source != "smt_concolic":
            # Allow a couple of fresh random draws when duplicates occur
            alt_inputs = {p: rng.randint(-512, 512) for p in param_names}
            alt_key = tuple(sorted((k, int(v)) for k, v in alt_inputs.items()))
            if alt_key in seen_inputs:
                iterations += 1
                continue
            cand_inputs, source = alt_inputs, "random"
            inp_key = alt_key
        seen_inputs.add(inp_key)
        iterations += 1

        # 1. Execute via IRInterpreter (authoritative VM outcome)
        outcome = vm.execute(fn, cand_inputs)
        # 2. Trace coverage, symbolic path prefix, and defect detectors
        tr = _concolic_trace(fn, cand_inputs, gas_limit=4000)

        new_edges_set = tr["edges"] - covered_edges
        covered_edges.update(new_edges_set)
        prev_crashes = len(crashes)

        status_str = outcome.status
        defect = tr["defect"]
        if outcome.status != "OK" and defect is None:
            err_s = outcome.error or outcome.status.lower()
            if "zero_division" in err_s or "zero_modulo" in err_s:
                dkind = "DIV_BY_ZERO"
            elif "oob_" in err_s:
                dkind = "BUFFER_OOB"
            elif "assertion_failed" in err_s:
                dkind = "ASSERTION_VIOLATION"
            elif outcome.status == "TIMEOUT":
                dkind = "TIMEOUT"
            else:
                dkind = "RUNTIME_TRAP"
            defect = {"kind": dkind, "error": err_s, "line": fn.line_start}

        if defect is not None:
            status_str = defect["kind"]
            ckey = (defect["kind"], int(defect.get("line", 0)), str(defect.get("error", "")))
            if ckey not in seen_crashes:
                seen_crashes.add(ckey)
                crashes.append(
                    {
                        "kind": defect["kind"],
                        "inputs": dict(cand_inputs),
                        "error": str(defect.get("error", "")),
                        "line": int(defect.get("line", fn.line_start)),
                        "trace_blocks": list(tr["trace_blocks"][:32]),
                    }
                )

        if new_edges_set or len(crashes) > prev_crashes or source == "seed":
            interesting_inputs.append(dict(cand_inputs))
            if len(corpus) < 64:
                corpus.append(
                    {
                        "inputs": dict(cand_inputs),
                        "status": status_str,
                        "return_value": _format_ret_val(outcome.return_value),
                        "new_edges": len(new_edges_set),
                        "source": source,
                    }
                )

        # Queue newly observed branch prefixes and defect sites for DPLL(T) negation
        for rec in tr["branch_records"]:
            if (rec["block_id"], rec["alt_target"]) not in covered_edges:
                branch_worklist.append((rec, dict(cand_inputs)))
        for site in tr["defect_sites"]:
            defect_worklist.append((site, dict(cand_inputs)))

        # Record coverage curve point on progress, first, last, or periodic checkpoints
        if (
            iterations == 1
            or new_edges_set
            or len(crashes) > prev_crashes
            or iterations % max(1, max_iters // 12) == 0
            or iterations == max_iters
        ):
            coverage_curve.append(
                {
                    "iter": iterations,
                    "covered_edges": len(covered_edges),
                    "coverage_pct": cov_pct(),
                    "crashes": len(crashes),
                }
            )

        # Trigger concolic SMT negation periodically so SMT steers exploration early
        if (
            (new_edges_set or iterations % 3 == 0)
            and smt_queries < budget
            and not any(s == "smt_concolic" for _, s in pending_queue)
        ):
            try_schedule_smt(cand_inputs)

        # Early stop when 100% edges covered AND no remaining defect SMT queries
        if (
            total_edges > 0
            and len(covered_edges) >= total_edges
            and not defect_worklist
            and not pending_queue
            and iterations >= min(max_iters, 24)
        ):
            break
        if not param_names and iterations >= 2:
            break

    # Ensure final point exists on coverage_curve
    if not coverage_curve or coverage_curve[-1]["iter"] != iterations:
        coverage_curve.append(
            {
                "iter": iterations,
                "covered_edges": len(covered_edges),
                "coverage_pct": cov_pct(),
                "crashes": len(crashes),
            }
        )

    final_cov = cov_pct()
    summary = (
        f"Concolic Fuzzing trên '{fn.name}' ({iterations} vòng lặp, {smt_queries} truy vấn SMT / {smt_solved} SAT): "
        f"phủ {len(covered_edges)}/{total_edges} cạnh CFG ({final_cov}%), "
        f"phát hiện {len(crashes)} lỗi thực thi (corpus={len(corpus)})."
    )

    return {
        "ok": True,
        "function": fn.name,
        "language": norm_lang,
        "iterations": iterations,
        "smt_queries": smt_queries,
        "smt_solved": smt_solved,
        "total_edges": total_edges,
        "covered_edges": len(covered_edges),
        "coverage_pct": final_cov,
        "coverage_curve": coverage_curve,
        "corpus": corpus,
        "crashes": crashes,
        "summary": summary,
    }
