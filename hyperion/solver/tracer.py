"""Step-by-step DPLL(T) Solver & Unified SSA IR State Tracer."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.analysis.octagon import lift_function_from_source, run_octagon_analysis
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
from hyperion.solver.dpll_smt import (
    SymBinOp,
    SymConst,
    SymExpr,
    SymNot,
    SymVar,
    collect_vars,
    eval_sym_expr,
)

MAX_SOLVER_STEPS = 160
_FLIP_CMP = {"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}
_NEG_CMP = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", "<=": ">", ">": "<="}


def _fmt_sym(expr: SymExpr) -> str:
    if isinstance(expr, SymConst):
        return str(expr.value)
    if isinstance(expr, SymVar):
        return expr.name
    if isinstance(expr, SymNot):
        return f"¬({_fmt_sym(expr.expr)})"
    if isinstance(expr, SymBinOp):
        return f"({_fmt_sym(expr.left)} {expr.op} {_fmt_sym(expr.right)})"
    return "?"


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


def _fmt_bounds(bounds: Dict[str, List[int]]) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for k in sorted(bounds.keys())[:12]:
        lo, hi = bounds[k]
        out[k] = str(lo) if lo == hi else f"[{lo}, {hi}]"
    return out


class _TraceRecorder:
    def __init__(self, max_steps: int = MAX_SOLVER_STEPS) -> None:
        self.max_steps = max_steps
        self.steps: List[Dict[str, Any]] = []
        self.stats: Dict[str, int] = {
            "queries": 0,
            "decisions": 0,
            "propagations": 0,
            "conflicts": 0,
            "learned_clauses": 0,
            "sat": 0,
            "unsat": 0,
        }

    def full(self) -> bool:
        return len(self.steps) >= self.max_steps

    def emit(
        self,
        phase: str,
        detail: str,
        query_id: int,
        assignment: Optional[Dict[str, Any]] = None,
        learned_clause: Optional[str] = None,
        conflict: Optional[str] = None,
    ) -> None:
        if phase == "DECISION":
            self.stats["decisions"] += 1
        elif phase == "UNIT_PROP":
            self.stats["propagations"] += 1
        elif phase == "CONFLICT":
            self.stats["conflicts"] += 1
            if learned_clause:
                self.stats["learned_clauses"] += 1
        elif phase == "SAT":
            self.stats["sat"] += 1
        elif phase == "UNSAT":
            self.stats["unsat"] += 1

        if len(self.steps) >= self.max_steps:
            return

        self.steps.append(
            {
                "step": len(self.steps) + 1,
                "phase": phase,
                "detail": detail,
                "assignment": dict(assignment or {}),
                "learned_clause": learned_clause,
                "conflict": conflict,
                "query_id": query_id,
            }
        )


class _TracingDPLLTSolver:
    """DPLL(T) solver instrumented to emit real CDCL & interval-theory trace events."""

    def __init__(self, recorder: _TraceRecorder, default_lo: int = -64, default_hi: int = 64) -> None:
        self.rec = recorder
        self.default_lo = default_lo
        self.default_hi = default_hi

    def _decompose(self, expr: SymExpr, out: List[SymExpr]) -> None:
        if isinstance(expr, SymNot) and isinstance(expr.expr, SymNot):
            self._decompose(expr.expr.expr, out)
        elif isinstance(expr, SymBinOp) and expr.op == "and":
            self._decompose(expr.left, out)
            self._decompose(expr.right, out)
        elif isinstance(expr, SymNot) and isinstance(expr.expr, SymBinOp) and expr.expr.op == "or":
            self._decompose(SymNot(expr.expr.left), out)
            self._decompose(SymNot(expr.expr.right), out)
        elif isinstance(expr, SymNot) and isinstance(expr.expr, SymBinOp) and expr.expr.op == "and":
            out.append(SymBinOp("or", SymNot(expr.expr.left), SymNot(expr.expr.right)))
        else:
            out.append(expr)

    def _normalize_atom(self, expr: SymExpr) -> SymExpr:
        while isinstance(expr, SymNot) and isinstance(expr.expr, SymNot):
            expr = expr.expr.expr
        if isinstance(expr, SymNot) and isinstance(expr.expr, SymBinOp):
            if expr.expr.op in _NEG_CMP:
                return SymBinOp(_NEG_CMP[expr.expr.op], expr.expr.left, expr.expr.right)
        return expr

    def _propagate_bounds(
        self,
        atoms: List[SymExpr],
        bounds: Dict[str, List[int]],
        neq_bans: Dict[str, Set[int]],
        qid: int,
    ) -> Tuple[bool, Optional[str]]:
        changed = True
        iters = 0
        while changed and iters < 16:
            changed = False
            iters += 1
            for raw in atoms:
                atom = self._normalize_atom(raw)
                if not collect_vars(atom):
                    if not eval_sym_expr(atom, {}):
                        return False, f"Hằng số mâu thuẫn: {_fmt_sym(atom)}"
                    continue
                if isinstance(atom, SymVar):
                    neq_bans[atom.name].add(0)
                    lo, hi = bounds[atom.name]
                    if lo == 0 and hi == 0:
                        return False, f"{atom.name} = 0 mâu thuẫn với ràng buộc khác 0"
                    continue
                if isinstance(atom, SymNot) and isinstance(atom.expr, SymVar):
                    vn = atom.expr.name
                    lo, hi = max(bounds[vn][0], 0), min(bounds[vn][1], 0)
                    if lo > hi or 0 in neq_bans[vn]:
                        return False, f"Ràng buộc {vn} = 0 mâu thuẫn miền [{lo}, {hi}]"
                    if [lo, hi] != bounds[vn]:
                        bounds[vn] = [lo, hi]
                        self.rec.emit(
                            "UNIT_PROP",
                            f"Suy diễn {vn} ∈ [{lo}, {hi}] từ {_fmt_sym(atom)}",
                            qid,
                            _fmt_bounds(bounds),
                        )
                        changed = True
                    continue
                if not isinstance(atom, SymBinOp):
                    continue
                l, r, op = atom.left, atom.right, atom.op
                if isinstance(l, SymConst) and isinstance(r, SymVar) and op in _FLIP_CMP:
                    l, r, op = r, l, _FLIP_CMP[op]

                if isinstance(l, SymVar) and isinstance(r, SymConst):
                    lo, hi = bounds[l.name]
                    c = r.value
                    if op == "==":
                        lo, hi = max(lo, c), min(hi, c)
                    elif op == "<":
                        hi = min(hi, c - 1)
                    elif op == "<=":
                        hi = min(hi, c)
                    elif op == ">":
                        lo = max(lo, c + 1)
                    elif op == ">=":
                        lo = max(lo, c)
                    elif op == "!=":
                        neq_bans[l.name].add(c)
                    if lo > hi or (lo == hi and lo in neq_bans[l.name]):
                        return (
                            False,
                            f"Miền rỗng cho {l.name}: [{lo}, {hi}] khi áp dụng {_fmt_sym(atom)}",
                        )
                    if [lo, hi] != bounds[l.name]:
                        bounds[l.name] = [lo, hi]
                        self.rec.emit(
                            "UNIT_PROP",
                            f"Thu hẹp {l.name} ∈ [{lo}, {hi}] từ {_fmt_sym(atom)}",
                            qid,
                            _fmt_bounds(bounds),
                        )
                        changed = True
                    continue

                offset_var: Optional[Tuple[str, int]] = None
                if isinstance(l, SymBinOp) and isinstance(r, SymConst):
                    if l.op in ("+", "-") and isinstance(l.left, SymVar) and isinstance(l.right, SymConst):
                        offset_var = (l.left.name, l.right.value if l.op == "+" else -l.right.value)
                    elif l.op == "+" and isinstance(l.left, SymConst) and isinstance(l.right, SymVar):
                        offset_var = (l.right.name, l.left.value)
                if offset_var is not None:
                    vn, k = offset_var
                    target = r.value - k
                    lo, hi = bounds[vn]
                    if op == "==":
                        lo, hi = max(lo, target), min(hi, target)
                    elif op == "<":
                        hi = min(hi, target - 1)
                    elif op == "<=":
                        hi = min(hi, target)
                    elif op == ">":
                        lo = max(lo, target + 1)
                    elif op == ">=":
                        lo = max(lo, target)
                    elif op == "!=":
                        neq_bans[vn].add(target)
                    if lo > hi or (lo == hi and lo in neq_bans[vn]):
                        return (
                            False,
                            f"Miền rỗng cho {vn}: [{lo}, {hi}] từ ràng buộc tuyến tính {_fmt_sym(atom)}",
                        )
                    if [lo, hi] != bounds[vn]:
                        bounds[vn] = [lo, hi]
                        self.rec.emit(
                            "UNIT_PROP",
                            f"Lan truyền tuyến tính {vn} ∈ [{lo}, {hi}] từ {_fmt_sym(atom)}",
                            qid,
                            _fmt_bounds(bounds),
                        )
                        changed = True
                    continue

                if isinstance(l, SymVar) and isinstance(r, SymVar):
                    lo_x, hi_x = bounds[l.name]
                    lo_y, hi_y = bounds[r.name]
                    if op == "==":
                        nlo, nhi = max(lo_x, lo_y), min(hi_x, hi_y)
                        if nlo > nhi:
                            return False, f"Mâu thuẫn {l.name} == {r.name} ([{lo_x},{hi_x}] ∩ [{lo_y},{hi_y}] = ∅)"
                        if [nlo, nhi] != [lo_x, hi_x] or [nlo, nhi] != [lo_y, hi_y]:
                            bounds[l.name] = [nlo, nhi]
                            bounds[r.name] = [nlo, nhi]
                            self.rec.emit(
                                "UNIT_PROP",
                                f"Đồng bộ {l.name}, {r.name} ∈ [{nlo}, {nhi}]",
                                qid,
                                _fmt_bounds(bounds),
                            )
                            changed = True
                    elif op in ("<", "<=", ">", ">="):
                        if op == "<":
                            nhi_x, nlo_y = min(hi_x, hi_y - 1), max(lo_y, lo_x + 1)
                            if lo_x > nhi_x or nlo_y > hi_y:
                                return False, f"Mâu thuẫn {l.name} < {r.name}"
                            if nhi_x != hi_x or nlo_y != lo_y:
                                bounds[l.name][1] = nhi_x
                                bounds[r.name][0] = nlo_y
                                self.rec.emit(
                                    "UNIT_PROP",
                                    f"Quan hệ {l.name} < {r.name}: {l.name}≤{nhi_x}, {r.name}≥{nlo_y}",
                                    qid,
                                    _fmt_bounds(bounds),
                                )
                                changed = True
                        elif op == "<=":
                            nhi_x, nlo_y = min(hi_x, hi_y), max(lo_y, lo_x)
                            if lo_x > nhi_x or nlo_y > hi_y:
                                return False, f"Mâu thuẫn {l.name} <= {r.name}"
                            if nhi_x != hi_x or nlo_y != lo_y:
                                bounds[l.name][1] = nhi_x
                                bounds[r.name][0] = nlo_y
                                self.rec.emit(
                                    "UNIT_PROP",
                                    f"Quan hệ {l.name} <= {r.name}: {l.name}≤{nhi_x}, {r.name}≥{nlo_y}",
                                    qid,
                                    _fmt_bounds(bounds),
                                )
                                changed = True
                        elif op == ">":
                            nlo_x, nhi_y = max(lo_x, lo_y + 1), min(hi_y, hi_x - 1)
                            if nlo_x > hi_x or lo_y > nhi_y:
                                return False, f"Mâu thuẫn {l.name} > {r.name}"
                            if nlo_x != lo_x or nhi_y != hi_y:
                                bounds[l.name][0] = nlo_x
                                bounds[r.name][1] = nhi_y
                                self.rec.emit(
                                    "UNIT_PROP",
                                    f"Quan hệ {l.name} > {r.name}: {l.name}≥{nlo_x}, {r.name}≤{nhi_y}",
                                    qid,
                                    _fmt_bounds(bounds),
                                )
                                changed = True
                        elif op == ">=":
                            nlo_x, nhi_y = max(lo_x, lo_y), min(hi_y, hi_x)
                            if nlo_x > hi_x or lo_y > nhi_y:
                                return False, f"Mâu thuẫn {l.name} >= {r.name}"
                            if nlo_x != lo_x or nhi_y != hi_y:
                                bounds[l.name][0] = nlo_x
                                bounds[r.name][1] = nhi_y
                                self.rec.emit(
                                    "UNIT_PROP",
                                    f"Quan hệ {l.name} >= {r.name}: {l.name}≥{nlo_x}, {r.name}≤{nhi_y}",
                                    qid,
                                    _fmt_bounds(bounds),
                                )
                                changed = True
        return True, None

    def _trace_cdcl_clauses(self, or_clauses: List[SymExpr], qid: int) -> bool:
        lit_map: Dict[str, int] = {}
        rev_map: Dict[int, str] = {}
        cnf: List[List[int]] = []

        def lit_id(sub: SymExpr) -> int:
            s = _fmt_sym(sub)
            if s not in lit_map:
                idx = len(lit_map) + 1
                lit_map[s] = idx
                rev_map[idx] = s
            return lit_map[s]

        for oc in or_clauses:
            if isinstance(oc, SymBinOp) and oc.op == "or":
                cnf.append([lit_id(oc.left), lit_id(oc.right)])

        if not cnf:
            return True

        assign: Dict[int, bool] = {}
        level_of: Dict[int, int] = {}
        reason_of: Dict[int, Optional[List[int]]] = {}
        trail: List[int] = []
        dec_level = 0
        learned: List[List[int]] = []
        conflicts = 0

        def lit_val(lit: int) -> Optional[bool]:
            v = abs(lit)
            if v not in assign:
                return None
            return assign[v] if lit > 0 else not assign[v]

        def snap() -> Dict[str, str]:
            return {f"b{k}": ("T" if val else "F") for k, val in sorted(assign.items())}

        def fmt_clause(cl: List[int]) -> str:
            return "(" + " ∨ ".join((f"¬{rev_map.get(abs(l), abs(l))}" if l < 0 else f"{rev_map.get(abs(l), abs(l))}") for l in cl) + ")"

        while conflicts < 16:
            changed = True
            conflict_cl = None
            while changed and conflict_cl is None:
                changed = False
                for cl in cnf + learned:
                    unassigned: List[int] = []
                    sat = False
                    for lit in cl:
                        val = lit_val(lit)
                        if val is True:
                            sat = True
                            break
                        if val is None:
                            unassigned.append(lit)
                    if sat:
                        continue
                    if not unassigned:
                        conflict_cl = cl
                        break
                    if len(unassigned) == 1:
                        unit = unassigned[0]
                        v = abs(unit)
                        assign[v] = unit > 0
                        level_of[v] = dec_level
                        reason_of[v] = cl
                        trail.append(v)
                        self.rec.emit(
                            "UNIT_PROP",
                            f"CDCL unit prop: {rev_map.get(v, v)} = {assign[v]} từ {fmt_clause(cl)}",
                            qid,
                            snap(),
                        )
                        changed = True

            if conflict_cl is not None:
                conflicts += 1
                dec_lits = [
                    (-v if assign[v] else v)
                    for v in trail
                    if reason_of.get(v) is None and level_of[v] > 0
                ]
                learned_s = fmt_clause(dec_lits) if dec_lits else "⊥"
                self.rec.emit(
                    "CONFLICT",
                    f"Xung đột mệnh đề CDCL ở mức quyết định {dec_level}",
                    qid,
                    snap(),
                    learned_clause=learned_s,
                    conflict=fmt_clause(conflict_cl),
                )
                if dec_level == 0 or not dec_lits:
                    return False
                learned.append(dec_lits)
                dec_level -= 1
                while trail and level_of[trail[-1]] > dec_level:
                    v = trail.pop()
                    assign.pop(v, None)
                    level_of.pop(v, None)
                    reason_of.pop(v, None)
                self.rec.emit(
                    "BACKJUMP",
                    f"Backjump về mức quyết định {dec_level} sau khi học mệnh đề {learned_s}",
                    qid,
                    snap(),
                )
                continue

            next_v = next((v for v in range(1, len(lit_map) + 1) if v not in assign), None)
            if next_v is None:
                return True
            dec_level += 1
            assign[next_v] = True
            level_of[next_v] = dec_level
            reason_of[next_v] = None
            trail.append(next_v)
            self.rec.emit(
                "DECISION",
                f"CDCL quyết định (mức {dec_level}): {rev_map.get(next_v, next_v)} = True",
                qid,
                snap(),
            )
        return True

    def solve(self, constraints: List[SymExpr], label: str) -> str:
        self.rec.stats["queries"] += 1
        qid = self.rec.stats["queries"]
        formula_s = " ∧ ".join(_fmt_sym(c) for c in constraints) if constraints else "True"
        self.rec.emit("QUERY_START", f"[{label}] {formula_s}", qid)

        if not constraints:
            self.rec.emit("SAT", "Truy vấn rỗng luôn thỏa mãn (SAT).", qid, {})
            return "SAT"

        atoms: List[SymExpr] = []
        for c in constraints:
            self._decompose(c, atoms)

        var_names: Set[str] = set()
        or_clauses: List[SymExpr] = []
        conj_atoms: List[SymExpr] = []
        for a in atoms:
            collect_vars(a, var_names)
            if isinstance(a, SymBinOp) and a.op == "or":
                or_clauses.append(a)
            else:
                conj_atoms.append(a)

        sorted_vars = sorted(var_names)
        if not sorted_vars:
            ok = all(bool(eval_sym_expr(a, {})) for a in atoms)
            self.rec.emit(
                "SAT" if ok else "UNSAT",
                "Đánh giá hằng số: SAT" if ok else "Đánh giá hằng số: UNSAT",
                qid,
                {},
            )
            return "SAT" if ok else "UNSAT"

        if or_clauses:
            if not self._trace_cdcl_clauses(or_clauses, qid):
                self.rec.emit("UNSAT", "Khung Boolean CDCL vô nghiệm (UNSAT).", qid, {})
                return "UNSAT"

        bounds: Dict[str, List[int]] = {v: [self.default_lo, self.default_hi] for v in sorted_vars}
        neq_bans: Dict[str, Set[int]] = {v: set() for v in sorted_vars}

        self.rec.emit(
            "THEORY_CHECK",
            f"Kiểm tra miền lý thuyết số nguyên (LIA) cho {len(sorted_vars)} biến.",
            qid,
            _fmt_bounds(bounds),
        )
        ok_p, conflict_msg = self._propagate_bounds(conj_atoms, bounds, neq_bans, qid)
        if not ok_p:
            learned = f"¬({formula_s[:96]})"
            self.rec.emit(
                "CONFLICT",
                conflict_msg or "Xung đột miền số nguyên",
                qid,
                _fmt_bounds(bounds),
                learned_clause=learned,
                conflict=conflict_msg,
            )
            self.rec.emit("UNSAT", "Hệ ràng buộc vô nghiệm (UNSAT) ngay sau lan truyền miền.", qid, _fmt_bounds(bounds))
            return "UNSAT"

        def check_model(cand: Dict[str, int]) -> bool:
            return all(bool(eval_sym_expr(a, cand)) for a in atoms)

        steps_left = [96]

        def search(cur_b: Dict[str, List[int]], depth: int) -> Optional[Dict[str, int]]:
            steps_left[0] -= 1
            if steps_left[0] < 0 or self.rec.full():
                return None

            witness: Dict[str, int] = {}
            for v in sorted_vars:
                lo, hi = cur_b[v]
                bans = neq_bans[v]
                picked = lo
                for probe in (0, 1, -1, lo, hi, (lo + hi) // 2):
                    if lo <= probe <= hi and probe not in bans:
                        picked = probe
                        break
                witness[v] = picked

            if depth <= 2:
                self.rec.emit(
                    "THEORY_CHECK",
                    f"Thử nghiệm mẫu {witness} trên {len(atoms)} nguyên tử.",
                    qid,
                    witness,
                )
            if check_model(witness):
                return witness

            split_var = None
            best_w = 0
            for v in sorted_vars:
                w = cur_b[v][1] - cur_b[v][0]
                if w > best_w:
                    best_w = w
                    split_var = v
            if split_var is None:
                self.rec.emit(
                    "CONFLICT",
                    f"Điểm đơn trị {witness} vi phạm ràng buộc.",
                    qid,
                    witness,
                    learned_clause=" ∨ ".join(f"({k} ≠ {val})" for k, val in witness.items()),
                    conflict="theory_lemma_violation",
                )
                return None

            lo, hi = cur_b[split_var]
            mid = (lo + hi) // 2
            self.rec.emit(
                "DECISION",
                f"Chia miền {split_var}: [{lo}, {mid}] rồi [{mid + 1}, {hi}]",
                qid,
                _fmt_bounds(cur_b),
            )
            for sub_lo, sub_hi in ((lo, mid), (mid + 1, hi)):
                nxt_b = {k: list(v) for k, v in cur_b.items()}
                nxt_b[split_var] = [sub_lo, sub_hi]
                res_m = search(nxt_b, depth + 1)
                if res_m is not None:
                    return res_m
            if depth <= 2:
                self.rec.emit(
                    "BACKJUMP",
                    f"Quay lui sau khi hết miền [{lo}, {hi}] của {split_var}.",
                    qid,
                    _fmt_bounds(cur_b),
                )
            return None

        model = search(bounds, 0)
        if model is not None:
            self.rec.emit("SAT", f"Tìm được nghiệm thỏa mãn: {model}", qid, model)
            return "SAT"
        self.rec.emit("UNSAT", "Không tìm được nghiệm trong miền tìm kiếm (UNSAT).", qid, _fmt_bounds(bounds))
        return "UNSAT"


@dataclass
class _TraceSymState:
    block_id: int
    prev_block_id: Optional[int]
    env: Dict[str, SymExpr]
    tainted: Set[str]
    constraints: List[SymExpr]
    trace: List[int]
    depth: int = 0


def _build_ir_timeline(fn: IRFunction, cfg: Any, iv_map: Dict[str, str], oct_blocks: Dict[str, List[str]]) -> List[Dict[str, Any]]:
    rpo = cfg.rpo_order or sorted(fn.blocks.keys())
    back_set = set(cfg.back_edges)
    timeline: List[Dict[str, Any]] = []
    param_keys = {p.key() for p in fn.params}

    for bid in rpo:
        blk = fn.blocks[bid]
        block_vars: Set[str] = set(param_keys) if bid == fn.entry_id else set()
        for ins in blk.instructions:
            for d in ins.defs():
                block_vars.add(d.key())
            for u in ins.uses():
                if isinstance(u, SSAVar):
                    block_vars.add(u.key())

        local_ivs = {k: iv_map[k] for k in sorted(block_vars) if k in iv_map}
        outgoing: List[Dict[str, Any]] = []
        last = blk.instructions[-1] if blk.instructions else None
        for s in blk.succs:
            kind = "flow"
            if (bid, s) in back_set:
                kind = "back_edge"
            elif isinstance(last, CondBranchOp):
                if s == last.true_target:
                    kind = "true"
                elif s == last.false_target:
                    kind = "false"
            outgoing.append({"target": s, "kind": kind})

        timeline.append(
            {
                "block_id": bid,
                "label": blk.label,
                "instructions": [ins.format() for ins in blk.instructions],
                "intervals": local_ivs,
                "octagon_invariants": list(oct_blocks.get(str(bid), [])),
                "outgoing_edges": outgoing,
            }
        )
    return timeline


def trace_solver_and_ir(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
    max_paths: int = 32,
) -> Dict[str, Any]:
    """Trace step-by-step DPLL(T) solver decisions/propagations/conflicts alongside IR block states."""
    fn, norm_lang, err = lift_function_from_source(code, language=language, fn_name=fn_name)
    if fn is None:
        return {
            "ok": False,
            "function": fn_name or "",
            "language": norm_lang,
            "solver_steps": [],
            "ir_timeline": [],
            "stats": {
                "queries": 0,
                "decisions": 0,
                "propagations": 0,
                "conflicts": 0,
                "learned_clauses": 0,
                "sat": 0,
                "unsat": 0,
            },
            "summary": err or "Không thể truy vết bộ giải và IR.",
        }

    optimize_function_ssa(fn)
    cfg = compute_cfg_analysis(fn)
    iv_res = run_abstract_interpretation(fn, cfg)
    oct_res = run_octagon_analysis(fn, cfg)
    ir_timeline = _build_ir_timeline(fn, cfg, iv_res.intervals, oct_res.get("block_states", {}))

    recorder = _TraceRecorder(max_steps=MAX_SOLVER_STEPS)
    solver = _TracingDPLLTSolver(recorder, default_lo=-64, default_hi=64)

    init_env: Dict[str, SymExpr] = {p.key(): SymVar(p.name) for p in fn.params}
    init_tainted: Set[str] = {
        p.key()
        for p in fn.params
        if any(tok in p.name.lower() for tok in ("input", "user", "query", "payload", "cmd", "packet", "raw", "untrusted"))
    }

    queue: List[_TraceSymState] = [
        _TraceSymState(
            block_id=fn.entry_id,
            prev_block_id=None,
            env=init_env,
            tainted=init_tainted,
            constraints=[],
            trace=[fn.entry_id],
            depth=0,
        )
    ]
    explored = 0
    path_cap = max(1, int(max_paths))

    while queue and explored < path_cap and not recorder.full():
        st = queue.pop(0)
        explored += 1
        blk = fn.blocks[st.block_id]
        env = dict(st.env)
        tainted = set(st.tainted)
        constraints = list(st.constraints)

        for ins in blk.instructions:
            if recorder.full():
                break
            if isinstance(ins, PhiOp):
                chosen: Optional[IRValue] = None
                if st.prev_block_id is not None:
                    for pb, pv in ins.incomings:
                        if pb == st.prev_block_id:
                            chosen = pv
                            break
                if chosen is None and ins.incomings:
                    chosen = ins.incomings[0][1]
                if ins.dest is not None and chosen is not None:
                    env[ins.dest.key()] = _to_sym(chosen, env)
                    if isinstance(chosen, SSAVar) and chosen.key() in tainted:
                        tainted.add(ins.dest.key())
            elif isinstance(ins, AssignOp) and ins.dest is not None:
                env[ins.dest.key()] = _to_sym(ins.src, env)
                if isinstance(ins.src, SSAVar) and ins.src.key() in tainted:
                    tainted.add(ins.dest.key())
            elif isinstance(ins, UnaryOp) and ins.dest is not None:
                opd = _to_sym(ins.operand, env)
                if ins.op in ("not", "!"):
                    env[ins.dest.key()] = SymNot(opd)
                elif ins.op == "-":
                    env[ins.dest.key()] = SymBinOp("-", SymConst(0), opd)
                else:
                    env[ins.dest.key()] = opd
            elif isinstance(ins, BinaryOp):
                ls = _to_sym(ins.left, env)
                rs = _to_sym(ins.right, env)
                if ins.op in ("/", "//", "%"):
                    solver.solve(
                        constraints + [SymBinOp("==", rs, SymConst(0))],
                        f"B{blk.id}:L{ins.line}:div0",
                    )
                if ins.dest is not None:
                    env[ins.dest.key()] = SymBinOp(ins.op, ls, rs)
            elif isinstance(ins, CallOp) and ins.dest is not None:
                env[ins.dest.key()] = SymVar(ins.dest.key())
                if ins.is_taint_source:
                    tainted.add(ins.dest.key())
                elif ins.is_sanitizer:
                    tainted.discard(ins.dest.key())
            elif isinstance(ins, AssertOp):
                cs = _to_sym(ins.cond, env)
                solver.solve(constraints + [SymNot(cs)], f"B{blk.id}:L{ins.line}:assert")
            elif isinstance(ins, (ArrayLoadOp, ArrayStoreOp)):
                idx_s = _to_sym(ins.index, env)
                solver.solve(constraints + [SymBinOp("<", idx_s, SymConst(0))], f"B{blk.id}:L{ins.line}:oob_lo")
                if ins.known_length is not None and not recorder.full():
                    solver.solve(
                        constraints + [SymBinOp(">=", idx_s, SymConst(ins.known_length))],
                        f"B{blk.id}:L{ins.line}:oob_hi",
                    )
            elif isinstance(ins, SinkOp) and any(isinstance(a, SSAVar) and a.key() in tainted for a in ins.args):
                solver.solve(constraints, f"B{blk.id}:L{ins.line}:sink:{ins.sink_kind}")
            elif isinstance(ins, CondBranchOp):
                cond_s = _to_sym(ins.cond, env)
                for take_true, target in ((True, ins.true_target), (False, ins.false_target)):
                    if recorder.full():
                        break
                    if st.trace.count(target) >= 3:
                        continue
                    nxt_c = constraints + ([cond_s] if take_true else [SymNot(cond_s)])
                    tag = "T" if take_true else "F"
                    status = solver.solve(nxt_c, f"B{blk.id}->B{target}({tag})")
                    if status == "SAT" and target in fn.blocks:
                        queue.append(
                            _TraceSymState(
                                block_id=target,
                                prev_block_id=blk.id,
                                env=env,
                                tainted=tainted,
                                constraints=nxt_c,
                                trace=st.trace + [target],
                                depth=st.depth + 1,
                            )
                        )
            elif isinstance(ins, JumpOp):
                if st.trace.count(ins.target) < 3 and ins.target in fn.blocks:
                    queue.append(
                        _TraceSymState(
                            block_id=ins.target,
                            prev_block_id=blk.id,
                            env=env,
                            tainted=tainted,
                            constraints=constraints,
                            trace=st.trace + [ins.target],
                            depth=st.depth + 1,
                        )
                    )
            elif isinstance(ins, ReturnOp):
                if constraints and not recorder.full():
                    solver.solve(constraints, f"B{blk.id}:ret")

    # Guarantee at least one explicit trace entry if straight-line code had zero branches/checks
    if not recorder.steps:
        solver.solve([], f"B{fn.entry_id}:entry")

    st_dict = recorder.stats
    summary = (
        f"Truy vết DPLL(T) & IR trên '{fn.name}': ghi nhận {len(recorder.steps)} bước bộ giải "
        f"({st_dict['queries']} truy vấn, {st_dict['decisions']} quyết định, "
        f"{st_dict['propagations']} lan truyền, {st_dict['conflicts']} xung đột, "
        f"{st_dict['sat']} SAT / {st_dict['unsat']} UNSAT) và {len(ir_timeline)} khối SSA."
    )

    return {
        "ok": True,
        "function": fn.name,
        "language": norm_lang,
        "solver_steps": recorder.steps,
        "ir_timeline": ir_timeline,
        "stats": st_dict,
        "summary": summary,
    }
