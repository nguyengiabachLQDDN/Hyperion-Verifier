"""Cross-Language Semantic Equivalence Prover (Python / TypeScript / C / WebAssembly)."""

from dataclasses import dataclass, field
import math
from typing import Any, Dict, List, Optional, Set, Tuple, Union

from hyperion.frontends.c_lifter import lift_c_source
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.frontends.wasm_lifter import (
    build_demo_wasm_modules,
    lift_wasm_base64,
    lift_wasm_bytes,
)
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
    IRModule,
    IRValue,
    JumpOp,
    PhiOp,
    ReturnOp,
    SSAVar,
    SinkOp,
    UnaryOp,
)
from hyperion.equivalence.prover import (
    _collect_int_constants,
    _extract_equalities,
    _is_bool_like,
    _poly_add,
    _select_fn,
    _simplify_sym_expr,
    _solve_constraints,
    _subst_sym,
    _to_poly,
)
from hyperion.solver.dpll_smt import (
    DPLLTSolver,
    SymBinOp,
    SymConst,
    SymExpr,
    SymNot,
    SymVar,
)

INT32_MIN = -(1 << 31)  # -2147483648
INT32_MAX = (1 << 31) - 1  # 2147483647
_INF = 10 ** 18

_LANG_ALIASES: Dict[str, str] = {
    "python": "python",
    "py": "python",
    "typescript": "typescript",
    "ts": "typescript",
    "javascript": "typescript",
    "js": "typescript",
    "c": "c",
    "c99": "c",
    "c11": "c",
    "wasm": "wasm",
    "webassembly": "wasm",
    "wat": "wasm",
}


def _normalize_lang(lang: str) -> Optional[str]:
    return _LANG_ALIASES.get((lang or "").strip().lower())


def _is_i32_lang(lang: str) -> bool:
    return lang in ("c", "wasm")


def _div_semantics(lang: str) -> str:
    # "floor" for Python, "trunc" for C / WASM / TypeScript-JS
    return "floor" if lang == "python" else "trunc"


def _wrap_i32(v: int) -> int:
    return ((int(v) + 0x80000000) & 0xFFFFFFFF) - 0x80000000


def _trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _trunc_rem(a: int, b: int) -> int:
    return a - _trunc_div(a, b) * b


def _lift_source(
    code: Union[str, bytes, bytearray, memoryview],
    lang: str,
    mod_name: str,
) -> IRModule:
    if lang == "python":
        return lift_python_source(str(code), mod_name, f"<{mod_name}>.py")
    if lang == "typescript":
        return parse_ts_dsl_source(str(code), mod_name, f"<{mod_name}>.ts")
    if lang == "c":
        return lift_c_source(str(code), mod_name, f"<{mod_name}>.c")
    if lang == "wasm":
        if isinstance(code, (bytes, bytearray, memoryview)):
            return lift_wasm_bytes(bytes(code), module_name=mod_name, source_file=f"<{mod_name}>.wasm")
        s = str(code).strip()
        if s.startswith("\x00asm"):
            return lift_wasm_bytes(s.encode("latin-1"), module_name=mod_name, source_file=f"<{mod_name}>.wasm")
        # Support bare demo name as convenience if matches known demo
        demos = build_demo_wasm_modules()
        if s in demos:
            return lift_wasm_base64(f"demo:{s}", module_name=s)
        return lift_wasm_base64(s, module_name=mod_name)
    return IRModule(
        name=mod_name,
        language=lang,
        source_file="<unknown>",
        source_code="",
        parse_errors=[f"Ngôn ngữ không được hỗ trợ: {lang}"],
    )


# ---------------------------------------------------------------------------
# Language-Aware Concrete Differential VM
# ---------------------------------------------------------------------------


@dataclass
class _LangVMOutcome:
    status: str  # "OK" | "TRAP" | "TIMEOUT"
    return_value: Any = None
    steps: int = 0
    error: str = ""
    saw_i32_overflow: bool = False
    saw_neg_div_diff: bool = False
    saw_i32_div_trap: bool = False


class _LangIRInterpreter:
    """Sandboxed SSA IR VM enforcing authentic Python / TS / C / WASM integer & division semantics."""

    def __init__(self, language: str, gas_limit: int = 4000) -> None:
        self.language = language
        self.gas_limit = gas_limit

    def execute(self, fn: IRFunction, args: Dict[str, Any]) -> _LangVMOutcome:
        if not fn.blocks or fn.entry_id not in fn.blocks:
            return _LangVMOutcome(status="OK", return_value=None, steps=0)

        lang = self.language
        is_i32 = _is_i32_lang(lang)
        env: Dict[str, Any] = {}
        arrays: Dict[str, List[Any]] = {}
        saw_i32_ovf = False
        saw_neg_div = False
        saw_i32_div_trap = False

        for p in fn.params:
            raw_v = args.get(p.name, 0)
            if is_i32 and isinstance(raw_v, int) and not isinstance(raw_v, bool):
                w = _wrap_i32(raw_v)
                if w != raw_v:
                    saw_i32_ovf = True
                env[p.key()] = w
            else:
                env[p.key()] = raw_v

        cur_bid: Optional[int] = fn.entry_id
        prev_bid: Optional[int] = None
        steps = 0

        def val_of(v: IRValue) -> Any:
            if isinstance(v, Const):
                return v.value
            if isinstance(v, SSAVar):
                return env.get(v.key(), 0)
            return 0

        def to_num(v: Any) -> Any:
            if isinstance(v, bool):
                return 1 if v else 0
            return v

        def trap(err: str) -> _LangVMOutcome:
            return _LangVMOutcome(
                status="TRAP",
                return_value=None,
                steps=steps,
                error=err,
                saw_i32_overflow=saw_i32_ovf,
                saw_neg_div_diff=saw_neg_div,
                saw_i32_div_trap=saw_i32_div_trap,
            )

        while cur_bid is not None and cur_bid in fn.blocks:
            blk = fn.blocks[cur_bid]
            next_bid: Optional[int] = None

            for ins in blk.instructions:
                steps += 1
                if steps > self.gas_limit:
                    return _LangVMOutcome(
                        status="TIMEOUT",
                        steps=steps,
                        error="gas_limit_exceeded",
                        saw_i32_overflow=saw_i32_ovf,
                        saw_neg_div_diff=saw_neg_div,
                        saw_i32_div_trap=saw_i32_div_trap,
                    )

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

                elif isinstance(ins, AssignOp):
                    if ins.dest is not None:
                        env[ins.dest.key()] = val_of(ins.src)

                elif isinstance(ins, UnaryOp):
                    opd = val_of(ins.operand)
                    try:
                        if ins.op == "-":
                            n = to_num(opd)
                            raw = -n
                            if is_i32 and isinstance(raw, int):
                                res = _wrap_i32(raw)
                                if res != raw:
                                    saw_i32_ovf = True
                            else:
                                res = raw
                        elif ins.op in ("not", "!"):
                            res = not bool(opd)
                        elif ins.op == "~":
                            raw = ~int(opd)
                            res = _wrap_i32(raw) if lang in ("c", "wasm", "typescript") else raw
                        else:
                            res = opd
                    except Exception as exc:
                        return trap(str(exc))
                    if ins.dest is not None:
                        env[ins.dest.key()] = res

                elif isinstance(ins, BinaryOp):
                    lv = to_num(val_of(ins.left))
                    rv = to_num(val_of(ins.right))
                    op = ins.op
                    try:
                        if op == "+":
                            raw = lv + rv
                            if is_i32 and isinstance(raw, int):
                                res = _wrap_i32(raw)
                                if res != raw:
                                    saw_i32_ovf = True
                            else:
                                res = raw
                        elif op == "-":
                            raw = lv - rv
                            if is_i32 and isinstance(raw, int):
                                res = _wrap_i32(raw)
                                if res != raw:
                                    saw_i32_ovf = True
                            else:
                                res = raw
                        elif op == "*":
                            raw = lv * rv
                            if is_i32 and isinstance(raw, int):
                                res = _wrap_i32(raw)
                                if res != raw:
                                    saw_i32_ovf = True
                            else:
                                res = raw
                        elif op in ("/", "//"):
                            if rv == 0:
                                return trap("zero_division")
                            if is_i32:
                                il, ir = int(lv), int(rv)
                                if il == INT32_MIN and ir == -1:
                                    saw_i32_ovf = True
                                    saw_i32_div_trap = True
                                    return trap("int32_div_overflow")
                                res = _trunc_div(il, ir)
                                if res != (il // ir):
                                    saw_neg_div = True
                            elif lang == "typescript":
                                if op == "//":
                                    il, ir = int(lv), int(rv)
                                    res = _trunc_div(il, ir)
                                    if res != (il // ir):
                                        saw_neg_div = True
                                else:
                                    res = lv / rv
                            else:
                                res = lv // rv if op == "//" else lv / rv
                        elif op == "%":
                            if rv == 0:
                                return trap("zero_modulo")
                            if is_i32:
                                il, ir = int(lv), int(rv)
                                if il == INT32_MIN and ir == -1:
                                    if lang == "c":
                                        saw_i32_ovf = True
                                        saw_i32_div_trap = True
                                        return trap("int32_rem_overflow")
                                    res = 0
                                else:
                                    res = _trunc_rem(il, ir)
                                    if res != (il % ir):
                                        saw_neg_div = True
                            elif lang == "typescript":
                                il, ir = int(lv), int(rv)
                                res = _trunc_rem(il, ir)
                                if res != (il % ir):
                                    saw_neg_div = True
                            else:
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
                            raw = int(lv) & int(rv)
                            res = _wrap_i32(raw) if lang in ("c", "wasm", "typescript") else raw
                        elif op == "|":
                            raw = int(lv) | int(rv)
                            res = _wrap_i32(raw) if lang in ("c", "wasm", "typescript") else raw
                        elif op == "^":
                            raw = int(lv) ^ int(rv)
                            res = _wrap_i32(raw) if lang in ("c", "wasm", "typescript") else raw
                        elif op == "<<":
                            if is_i32 or lang == "typescript":
                                sh = int(rv) & 31
                                raw = _wrap_i32(int(lv)) << sh
                                res = _wrap_i32(raw)
                                if is_i32 and res != raw:
                                    saw_i32_ovf = True
                            else:
                                sh = max(0, min(int(rv), 64))
                                res = int(lv) << sh
                        elif op == ">>":
                            if is_i32 or lang == "typescript":
                                sh = int(rv) & 31
                                res = _wrap_i32(int(lv)) >> sh
                            else:
                                sh = max(0, min(int(rv), 64))
                                res = int(lv) >> sh
                        else:
                            res = 0
                    except Exception as exc:
                        return trap(str(exc))
                    if ins.dest is not None:
                        env[ins.dest.key()] = res

                elif isinstance(ins, CallOp):
                    if ins.dest is not None:
                        if ins.callee == "alloc_array" and ins.args:
                            sz = max(0, min(int(val_of(ins.args[0])), 256))
                            arr_key = ins.dest.key()
                            arrays[arr_key] = [0] * sz
                            env[arr_key] = arrays[arr_key]
                        elif ins.callee == "len" and ins.args:
                            arg0 = val_of(ins.args[0])
                            env[ins.dest.key()] = len(arg0) if hasattr(arg0, "__len__") else 0
                        elif ins.callee == "select" and len(ins.args) == 3:
                            env[ins.dest.key()] = (
                                val_of(ins.args[1]) if val_of(ins.args[0]) else val_of(ins.args[2])
                            )
                        elif ins.callee == "trunc" and ins.args:
                            v0 = val_of(ins.args[0])
                            env[ins.dest.key()] = int(math.trunc(v0)) if isinstance(v0, (int, float)) else 0
                        elif ins.callee == "floor" and ins.args:
                            v0 = val_of(ins.args[0])
                            env[ins.dest.key()] = int(math.floor(v0)) if isinstance(v0, (int, float)) else 0
                        else:
                            acc = sum(
                                int(val_of(a))
                                for a in ins.args
                                if isinstance(val_of(a), (int, float))
                            )
                            env[ins.dest.key()] = (acc * 31 + len(ins.callee)) & 0xFFFF

                elif isinstance(ins, ArrayLoadOp):
                    arr_v = val_of(ins.array)
                    idx_raw = val_of(ins.index)
                    idx_v = int(idx_raw) if isinstance(idx_raw, (int, float)) else 0
                    if isinstance(arr_v, list):
                        if idx_v < 0 or idx_v >= len(arr_v):
                            return trap("oob_read")
                        val = arr_v[idx_v]
                    elif ins.known_length is not None and (idx_v < 0 or idx_v >= ins.known_length):
                        return trap("oob_read")
                    else:
                        val = idx_v
                    if ins.dest is not None:
                        env[ins.dest.key()] = val

                elif isinstance(ins, ArrayStoreOp):
                    arr_v = val_of(ins.array)
                    idx_raw = val_of(ins.index)
                    idx_v = int(idx_raw) if isinstance(idx_raw, (int, float)) else 0
                    if isinstance(arr_v, list):
                        if idx_v < 0 or idx_v >= len(arr_v):
                            return trap("oob_write")
                        arr_v[idx_v] = val_of(ins.value)
                    elif ins.known_length is not None and (idx_v < 0 or idx_v >= ins.known_length):
                        return trap("oob_write")

                elif isinstance(ins, AssertOp):
                    if not bool(val_of(ins.cond)):
                        return trap("assertion_failed")

                elif isinstance(ins, SinkOp):
                    if ins.dest is not None:
                        env[ins.dest.key()] = 1

                elif isinstance(ins, CondBranchOp):
                    taken = bool(val_of(ins.cond))
                    next_bid = ins.true_target if taken else ins.false_target
                    break

                elif isinstance(ins, JumpOp):
                    next_bid = ins.target
                    break

                elif isinstance(ins, ReturnOp):
                    ret_v = val_of(ins.value) if ins.value is not None else None
                    if isinstance(ret_v, bool):
                        ret_v = 1 if ret_v else 0
                    return _LangVMOutcome(
                        status="OK",
                        return_value=ret_v,
                        steps=steps,
                        saw_i32_overflow=saw_i32_ovf,
                        saw_neg_div_diff=saw_neg_div,
                        saw_i32_div_trap=saw_i32_div_trap,
                    )

            prev_bid = cur_bid
            cur_bid = next_bid

        return _LangVMOutcome(
            status="OK",
            return_value=None,
            steps=steps,
            saw_i32_overflow=saw_i32_ovf,
            saw_neg_div_diff=saw_neg_div,
            saw_i32_div_trap=saw_i32_div_trap,
        )


# ---------------------------------------------------------------------------
# Symbolic Path Extraction Tracking Arithmetic & Division Operations
# ---------------------------------------------------------------------------


@dataclass
class _CrossPathSummary:
    constraints: List[SymExpr]
    ret_expr: Optional[SymExpr] = None
    is_void_return: bool = False
    is_trap: bool = False
    trap_kind: str = ""
    arith_exprs: List[SymExpr] = field(default_factory=list)
    div_ops: List[Tuple[str, SymExpr, SymExpr]] = field(default_factory=list)
    trace: List[int] = field(default_factory=list)


@dataclass
class _CrossExtractMeta:
    hit_bound: bool = False
    solver_unknown: bool = False
    has_opaque_ops: bool = False
    has_float_div: bool = False
    smt_queries: int = 0


@dataclass
class _CrossSymState:
    block_id: int
    prev_block_id: Optional[int]
    inst_idx: int
    env: Dict[str, SymExpr]
    alloc_arrays: Dict[str, int]
    array_elems: Dict[str, Optional[List[SymExpr]]]
    constraints: List[SymExpr]
    arith_exprs: List[SymExpr]
    div_ops: List[Tuple[str, SymExpr, SymExpr]]
    trace: List[int]
    depth: int = 0


def _val_to_sym(val: IRValue, env: Dict[str, SymExpr], side_tag: str) -> SymExpr:
    if isinstance(val, Const):
        if isinstance(val.value, bool):
            return SymConst(1 if val.value else 0)
        if isinstance(val.value, (int, float)):
            return SymConst(int(val.value))
        return SymConst(len(str(val.value)))
    if isinstance(val, SSAVar):
        if val.key() in env:
            return env[val.key()]
        return SymVar(f"{side_tag}:{val.key()}")
    return SymConst(0)


def _extract_cross_paths(
    fn: IRFunction,
    lang: str,
    canon_params: List[str],
    side_tag: str,
    solver: DPLLTSolver,
    max_paths: int = 64,
    max_depth: int = 24,
    max_unroll: int = 3,
) -> Tuple[List[_CrossPathSummary], _CrossExtractMeta]:
    meta = _CrossExtractMeta()
    if not fn.blocks or fn.entry_id not in fn.blocks:
        return [], meta

    init_env: Dict[str, SymExpr] = {
        p.key(): SymVar(cp) for p, cp in zip(fn.params, canon_params)
    }
    queue: List[_CrossSymState] = [
        _CrossSymState(
            block_id=fn.entry_id,
            prev_block_id=None,
            inst_idx=0,
            env=init_env,
            alloc_arrays={},
            array_elems={},
            constraints=[],
            arith_exprs=[],
            div_ops=[],
            trace=[fn.entry_id],
            depth=0,
        )
    ]
    summaries: List[_CrossPathSummary] = []
    explored = 0

    while queue and explored < max_paths:
        st = queue.pop(0)
        explored += 1
        blk = fn.blocks[st.block_id]
        env = dict(st.env)
        alloc_arrays = dict(st.alloc_arrays)
        array_elems: Dict[str, Optional[List[SymExpr]]] = {
            k: (list(v) if v is not None else None) for k, v in st.array_elems.items()
        }
        constraints = list(st.constraints)
        arith_exprs = list(st.arith_exprs)
        div_ops = list(st.div_ops)
        terminated = False

        for idx in range(st.inst_idx, len(blk.instructions)):
            ins = blk.instructions[idx]

            if isinstance(ins, PhiOp):
                chosen: Optional[IRValue] = None
                if st.prev_block_id is not None:
                    for pb, pv in ins.incomings:
                        if pb == st.prev_block_id:
                            chosen = pv
                            break
                if chosen is None and ins.incomings:
                    chosen = ins.incomings[0][1]
                if ins.dest is not None:
                    if chosen is not None:
                        env[ins.dest.key()] = _val_to_sym(chosen, env, side_tag)
                        if isinstance(chosen, SSAVar) and chosen.key() in alloc_arrays:
                            alloc_arrays[ins.dest.key()] = alloc_arrays[chosen.key()]
                            el = array_elems.get(chosen.key())
                            array_elems[ins.dest.key()] = list(el) if el is not None else None
                    else:
                        env[ins.dest.key()] = SymConst(0)

            elif isinstance(ins, AssignOp):
                if ins.dest is not None:
                    env[ins.dest.key()] = _val_to_sym(ins.src, env, side_tag)
                    if isinstance(ins.src, SSAVar) and ins.src.key() in alloc_arrays:
                        alloc_arrays[ins.dest.key()] = alloc_arrays[ins.src.key()]
                        el = array_elems.get(ins.src.key())
                        array_elems[ins.dest.key()] = list(el) if el is not None else None

            elif isinstance(ins, UnaryOp):
                if ins.dest is not None:
                    opd = _val_to_sym(ins.operand, env, side_tag)
                    if ins.op in ("not", "!"):
                        env[ins.dest.key()] = SymNot(opd)
                    elif ins.op == "-":
                        neg_e = _simplify_sym_expr(SymBinOp("-", SymConst(0), opd))
                        arith_exprs.append(neg_e)
                        env[ins.dest.key()] = neg_e
                    elif ins.op == "~":
                        env[ins.dest.key()] = SymBinOp("-", SymConst(-1), opd)
                    else:
                        env[ins.dest.key()] = opd

            elif isinstance(ins, BinaryOp):
                l_sym = _val_to_sym(ins.left, env, side_tag)
                r_sym = _val_to_sym(ins.right, env, side_tag)
                if ins.op in ("/", "//", "%"):
                    trap_c = constraints + [SymBinOp("==", r_sym, SymConst(0))]
                    st_trap, _, q = _solve_constraints(solver, trap_c, max_steps=160)
                    meta.smt_queries += q
                    if st_trap == "UNKNOWN":
                        meta.solver_unknown = True
                    if st_trap in ("SAT", "UNKNOWN"):
                        summaries.append(
                            _CrossPathSummary(
                                constraints=trap_c,
                                is_trap=True,
                                trap_kind="DIV_BY_ZERO",
                                arith_exprs=list(arith_exprs),
                                div_ops=list(div_ops),
                                trace=list(st.trace),
                            )
                        )
                    constraints = constraints + [SymBinOp("!=", r_sym, SymConst(0))]
                    div_ops.append((ins.op, l_sym, r_sym))
                    if ins.op == "/" and lang in ("python", "typescript"):
                        ls = _simplify_sym_expr(l_sym)
                        rs = _simplify_sym_expr(r_sym)
                        if not (
                            isinstance(ls, SymConst)
                            and isinstance(rs, SymConst)
                            and rs.value != 0
                            and ls.value % rs.value == 0
                        ):
                            meta.has_float_div = True
                elif ins.op == "**":
                    meta.has_opaque_ops = True

                res_expr = _simplify_sym_expr(SymBinOp(ins.op, l_sym, r_sym))
                if ins.op in ("+", "-", "*", "<<"):
                    arith_exprs.append(res_expr)
                if ins.dest is not None:
                    env[ins.dest.key()] = res_expr

            elif isinstance(ins, CallOp):
                if ins.callee == "select" and len(ins.args) == 3 and ins.dest is not None:
                    cond_s = _simplify_sym_expr(_val_to_sym(ins.args[0], env, side_tag))
                    t_s = _val_to_sym(ins.args[1], env, side_tag)
                    f_s = _val_to_sym(ins.args[2], env, side_tag)
                    if isinstance(cond_s, SymConst):
                        env[ins.dest.key()] = t_s if cond_s.value != 0 else f_s
                    else:
                        false_c = constraints + [SymNot(cond_s)]
                        st_f, _, q_f = _solve_constraints(solver, false_c, max_steps=160)
                        meta.smt_queries += q_f
                        if st_f == "UNKNOWN":
                            meta.solver_unknown = True
                        if st_f in ("SAT", "UNKNOWN"):
                            f_env = dict(env)
                            f_env[ins.dest.key()] = f_s
                            queue.append(
                                _CrossSymState(
                                    block_id=blk.id,
                                    prev_block_id=st.prev_block_id,
                                    inst_idx=idx + 1,
                                    env=f_env,
                                    alloc_arrays=dict(alloc_arrays),
                                    array_elems={
                                        k: (list(v) if v is not None else None)
                                        for k, v in array_elems.items()
                                    },
                                    constraints=false_c,
                                    arith_exprs=list(arith_exprs),
                                    div_ops=list(div_ops),
                                    trace=list(st.trace),
                                    depth=st.depth,
                                )
                            )
                        true_c = constraints + [cond_s]
                        st_t, _, q_t = _solve_constraints(solver, true_c, max_steps=160)
                        meta.smt_queries += q_t
                        if st_t == "UNKNOWN":
                            meta.solver_unknown = True
                        if st_t == "UNSAT":
                            terminated = True
                            break
                        constraints = true_c
                        env[ins.dest.key()] = t_s
                elif ins.callee == "alloc_array" and ins.args and ins.dest is not None:
                    sz_sym = _simplify_sym_expr(_val_to_sym(ins.args[0], env, side_tag))
                    sz = max(0, min(sz_sym.value, 256)) if isinstance(sz_sym, SymConst) else 0
                    alloc_arrays[ins.dest.key()] = sz
                    array_elems[ins.dest.key()] = [SymConst(0)] * sz if sz <= 16 else None
                    env[ins.dest.key()] = SymConst(0)
                elif ins.callee == "len" and ins.args and ins.dest is not None:
                    arg0 = ins.args[0]
                    if isinstance(arg0, SSAVar) and arg0.key() in alloc_arrays:
                        env[ins.dest.key()] = SymConst(alloc_arrays[arg0.key()])
                    else:
                        meta.has_opaque_ops = True
                        env[ins.dest.key()] = SymConst(0)
                elif ins.dest is not None:
                    meta.has_opaque_ops = True
                    env[ins.dest.key()] = SymVar(f"{side_tag}:{ins.dest.key()}")
                else:
                    meta.has_opaque_ops = True

            elif isinstance(ins, ArrayLoadOp):
                idx_sym = _val_to_sym(ins.index, env, side_tag)
                arr_key = ins.array.key() if isinstance(ins.array, SSAVar) else ""
                arr_len = alloc_arrays.get(arr_key, ins.known_length)
                if arr_len is not None:
                    for oob_c in (
                        SymBinOp("<", idx_sym, SymConst(0)),
                        SymBinOp(">=", idx_sym, SymConst(arr_len)),
                    ):
                        trap_c = constraints + [oob_c]
                        st_trap, _, q = _solve_constraints(solver, trap_c, max_steps=160)
                        meta.smt_queries += q
                        if st_trap == "UNKNOWN":
                            meta.solver_unknown = True
                        if st_trap in ("SAT", "UNKNOWN"):
                            summaries.append(
                                _CrossPathSummary(
                                    constraints=trap_c,
                                    is_trap=True,
                                    trap_kind="BUFFER_OOB",
                                    arith_exprs=list(arith_exprs),
                                    div_ops=list(div_ops),
                                    trace=list(st.trace),
                                )
                            )
                    constraints = constraints + [
                        SymBinOp(">=", idx_sym, SymConst(0)),
                        SymBinOp("<", idx_sym, SymConst(arr_len)),
                    ]
                    if ins.dest is not None:
                        elems = array_elems.get(arr_key)
                        idx_simple = _simplify_sym_expr(idx_sym)
                        if (
                            elems is not None
                            and isinstance(idx_simple, SymConst)
                            and 0 <= idx_simple.value < len(elems)
                        ):
                            env[ins.dest.key()] = elems[idx_simple.value]
                        else:
                            meta.has_opaque_ops = True
                            env[ins.dest.key()] = SymVar(f"{side_tag}:{ins.dest.key()}")
                else:
                    meta.has_opaque_ops = True
                    if ins.dest is not None:
                        env[ins.dest.key()] = idx_sym

            elif isinstance(ins, ArrayStoreOp):
                idx_sym = _val_to_sym(ins.index, env, side_tag)
                arr_key = ins.array.key() if isinstance(ins.array, SSAVar) else ""
                arr_len = alloc_arrays.get(arr_key, ins.known_length)
                if arr_len is not None:
                    for oob_c in (
                        SymBinOp("<", idx_sym, SymConst(0)),
                        SymBinOp(">=", idx_sym, SymConst(arr_len)),
                    ):
                        trap_c = constraints + [oob_c]
                        st_trap, _, q = _solve_constraints(solver, trap_c, max_steps=160)
                        meta.smt_queries += q
                        if st_trap == "UNKNOWN":
                            meta.solver_unknown = True
                        if st_trap in ("SAT", "UNKNOWN"):
                            summaries.append(
                                _CrossPathSummary(
                                    constraints=trap_c,
                                    is_trap=True,
                                    trap_kind="BUFFER_OOB",
                                    arith_exprs=list(arith_exprs),
                                    div_ops=list(div_ops),
                                    trace=list(st.trace),
                                )
                            )
                    constraints = constraints + [
                        SymBinOp(">=", idx_sym, SymConst(0)),
                        SymBinOp("<", idx_sym, SymConst(arr_len)),
                    ]
                    elems = array_elems.get(arr_key)
                    idx_simple = _simplify_sym_expr(idx_sym)
                    if (
                        elems is not None
                        and isinstance(idx_simple, SymConst)
                        and 0 <= idx_simple.value < len(elems)
                    ):
                        elems[idx_simple.value] = _val_to_sym(ins.value, env, side_tag)
                    else:
                        array_elems[arr_key] = None
                else:
                    meta.has_opaque_ops = True

            elif isinstance(ins, AssertOp):
                cond_sym = _val_to_sym(ins.cond, env, side_tag)
                trap_c = constraints + [SymNot(cond_sym)]
                st_trap, _, q = _solve_constraints(solver, trap_c, max_steps=160)
                meta.smt_queries += q
                if st_trap == "UNKNOWN":
                    meta.solver_unknown = True
                if st_trap in ("SAT", "UNKNOWN"):
                    summaries.append(
                        _CrossPathSummary(
                            constraints=trap_c,
                            is_trap=True,
                            trap_kind="ASSERTION_VIOLATION",
                            arith_exprs=list(arith_exprs),
                            div_ops=list(div_ops),
                            trace=list(st.trace),
                        )
                    )
                constraints = constraints + [cond_sym]

            elif isinstance(ins, SinkOp):
                meta.has_opaque_ops = True
                if ins.dest is not None:
                    env[ins.dest.key()] = SymConst(1)

            elif isinstance(ins, CondBranchOp):
                terminated = True
                if st.depth >= max_depth:
                    meta.hit_bound = True
                    break
                cond_sym = _val_to_sym(ins.cond, env, side_tag)
                for take_true, target_id in ((True, ins.true_target), (False, ins.false_target)):
                    branch_c = cond_sym if take_true else SymNot(cond_sym)
                    nxt_c = constraints + [branch_c]
                    st_br, _, q = _solve_constraints(solver, nxt_c, max_steps=160)
                    meta.smt_queries += q
                    if st_br == "UNKNOWN":
                        meta.solver_unknown = True
                    if st_br == "UNSAT":
                        continue
                    if st.trace.count(target_id) >= max_unroll:
                        meta.hit_bound = True
                        continue
                    queue.append(
                        _CrossSymState(
                            block_id=target_id,
                            prev_block_id=blk.id,
                            inst_idx=0,
                            env=env,
                            alloc_arrays=alloc_arrays,
                            array_elems=array_elems,
                            constraints=nxt_c,
                            arith_exprs=arith_exprs,
                            div_ops=div_ops,
                            trace=st.trace + [target_id],
                            depth=st.depth + 1,
                        )
                    )
                break

            elif isinstance(ins, JumpOp):
                terminated = True
                if st.depth >= max_depth or st.trace.count(ins.target) >= max_unroll:
                    meta.hit_bound = True
                    break
                queue.append(
                    _CrossSymState(
                        block_id=ins.target,
                        prev_block_id=blk.id,
                        inst_idx=0,
                        env=env,
                        alloc_arrays=alloc_arrays,
                        array_elems=array_elems,
                        constraints=constraints,
                        arith_exprs=arith_exprs,
                        div_ops=div_ops,
                        trace=st.trace + [ins.target],
                        depth=st.depth + 1,
                    )
                )
                break

            elif isinstance(ins, ReturnOp):
                terminated = True
                ret_e = None if ins.value is None else _val_to_sym(ins.value, env, side_tag)
                summaries.append(
                    _CrossPathSummary(
                        constraints=constraints,
                        ret_expr=ret_e,
                        is_void_return=(ins.value is None),
                        is_trap=False,
                        arith_exprs=list(arith_exprs),
                        div_ops=list(div_ops),
                        trace=list(st.trace),
                    )
                )
                break

        if not terminated:
            summaries.append(
                _CrossPathSummary(
                    constraints=constraints,
                    ret_expr=None,
                    is_void_return=True,
                    is_trap=False,
                    arith_exprs=list(arith_exprs),
                    div_ops=list(div_ops),
                    trace=list(st.trace),
                )
            )

    if queue:
        meta.hit_bound = True
    return summaries, meta


# ---------------------------------------------------------------------------
# Path-Constrained Interval Soundness Checker (i32 Overflow & Neg-Div Safety)
# ---------------------------------------------------------------------------


def _derive_param_intervals(
    constraints: List[SymExpr],
    canon_params: List[str],
    default_lo: int = INT32_MIN,
    default_hi: int = INT32_MAX,
) -> Optional[Dict[str, Tuple[int, int]]]:
    """Derive sound [lo, hi] interval bounds for parameters under conjunction of constraints."""
    bounds: Dict[str, List[int]] = {cp: [default_lo, default_hi] for cp in canon_params}
    flat: List[SymExpr] = []
    for c in constraints:
        s = _simplify_sym_expr(c)
        stack = [s]
        while stack:
            cur = stack.pop()
            if isinstance(cur, SymBinOp) and cur.op == "and":
                stack.append(cur.left)
                stack.append(cur.right)
            else:
                flat.append(cur)

    for _ in range(8):
        changed = False
        for atom in flat:
            if not isinstance(atom, SymBinOp):
                continue
            l, r, op = atom.left, atom.right, atom.op
            if isinstance(l, SymVar) and l.name in bounds and isinstance(r, SymConst):
                lo, hi = bounds[l.name]
                c = int(r.value)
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
                    if lo == c:
                        lo += 1
                    elif hi == c:
                        hi -= 1
                if lo > hi:
                    return None
                if [lo, hi] != bounds[l.name]:
                    bounds[l.name] = [lo, hi]
                    changed = True
            elif isinstance(l, SymVar) and r.__class__ is SymVar and l.name in bounds and r.name in bounds:
                lx, hx = bounds[l.name]
                ly, hy = bounds[r.name]
                if op == "==":
                    nlo, nhi = max(lx, ly), min(hx, hy)
                    if nlo > nhi:
                        return None
                    if [nlo, nhi] != [lx, hx] or [nlo, nhi] != [ly, hy]:
                        bounds[l.name] = [nlo, nhi]
                        bounds[r.name] = [nlo, nhi]
                        changed = True
                elif op == "<":
                    nhx = min(hx, hy - 1)
                    nly = max(ly, lx + 1)
                    if lx > nhx or nly > hy:
                        return None
                    if nhx != hx or nly != ly:
                        bounds[l.name][1] = nhx
                        bounds[r.name][0] = nly
                        changed = True
                elif op == "<=":
                    nhx = min(hx, hy)
                    nly = max(ly, lx)
                    if lx > nhx or nly > hy:
                        return None
                    if nhx != hx or nly != ly:
                        bounds[l.name][1] = nhx
                        bounds[r.name][0] = nly
                        changed = True
                elif op == ">":
                    nlx = max(lx, ly + 1)
                    nhy = min(hy, hx - 1)
                    if nlx > hx or ly > nhy:
                        return None
                    if nlx != lx or nhy != hy:
                        bounds[l.name][0] = nlx
                        bounds[r.name][1] = nhy
                        changed = True
                elif op == ">=":
                    nlx = max(lx, ly)
                    nhy = min(hy, hx)
                    if nlx > hx or ly > nhy:
                        return None
                    if nlx != lx or nhy != hy:
                        bounds[l.name][0] = nlx
                        bounds[r.name][1] = nhy
                        changed = True
        if not changed:
            break
    return {k: (v[0], v[1]) for k, v in bounds.items()}


def _eval_sym_interval(expr: SymExpr, bounds: Dict[str, Tuple[int, int]]) -> Tuple[int, int]:
    if isinstance(expr, SymConst):
        v = int(expr.value)
        return (v, v)
    if isinstance(expr, SymVar):
        return bounds.get(expr.name, (-_INF, _INF))
    if isinstance(expr, SymNot):
        return (0, 1)
    if isinstance(expr, SymBinOp):
        l_lo, l_hi = _eval_sym_interval(expr.left, bounds)
        r_lo, r_hi = _eval_sym_interval(expr.right, bounds)
        op = expr.op
        if op == "+":
            return (max(-_INF, l_lo + r_lo), min(_INF, l_hi + r_hi))
        if op == "-":
            return (max(-_INF, l_lo - r_hi), min(_INF, l_hi - r_lo))
        if op == "*":
            prods = [l_lo * r_lo, l_lo * r_hi, l_hi * r_lo, l_hi * r_hi]
            return (max(-_INF, min(prods)), min(_INF, max(prods)))
        if op in ("//", "/"):
            if r_lo <= 0 <= r_hi:
                return (-_INF, _INF)
            vals = [l_lo // r_lo, l_lo // r_hi, l_hi // r_lo, l_hi // r_hi]
            return (min(vals), max(vals))
        if op == "%":
            if r_lo <= 0 <= r_hi:
                return (-_INF, _INF)
            m = max(abs(r_lo), abs(r_hi))
            return (-m, m)
        if op == "<<":
            if r_lo < 0 or r_hi > 31:
                return (-_INF, _INF)
            vals = [l_lo << r_lo, l_lo << r_hi, l_hi << r_lo, l_hi << r_hi]
            return (max(-_INF, min(vals)), min(_INF, max(vals)))
        if op == ">>":
            if r_lo < 0 or r_hi > 31:
                return (-_INF, _INF)
            vals = [l_lo >> r_lo, l_lo >> r_hi, l_hi >> r_lo, l_hi >> r_hi]
            return (min(vals), max(vals))
        if op in ("==", "!=", "<", "<=", ">", ">=", "and", "or"):
            return (0, 1)
    return (-_INF, _INF)


# ---------------------------------------------------------------------------
# Counterexample Classification & Formatting
# ---------------------------------------------------------------------------


def _fmt_outcome(out: _LangVMOutcome) -> Dict[str, Any]:
    return {
        "status": out.status,
        "return_value": out.return_value,
        "error": out.error,
    }


def _classify_divergence(
    old_lang: str,
    new_lang: str,
    o_out: _LangVMOutcome,
    n_out: _LangVMOutcome,
) -> Tuple[str, str]:
    """Return (divergence_kind, Vietnamese reason string)."""
    if o_out.status != n_out.status:
        if o_out.saw_i32_div_trap or n_out.saw_i32_div_trap:
            return (
                "TRAP_MISMATCH",
                f"Tràn phép chia i32 (INT32_MIN / -1) gây bẫy phần cứng trên ngôn ngữ 32-bit "
                f"({old_lang}: {o_out.status}/{o_out.error or o_out.return_value}, "
                f"{new_lang}: {n_out.status}/{n_out.error or n_out.return_value}).",
            )
        return (
            "TRAP_MISMATCH",
            f"Sai khác trạng thái ngoại lệ giữa {old_lang} ({o_out.status}: {o_out.error or o_out.return_value}) "
            f"và {new_lang} ({n_out.status}: {n_out.error or n_out.return_value}).",
        )

    if o_out.saw_i32_overflow or n_out.saw_i32_overflow:
        return (
            "I32_OVERFLOW",
            f"Tràn số nguyên có dấu 32-bit (two's-complement i32 wrap-around): "
            f"{old_lang} trả về {o_out.return_value}, trong khi {new_lang} trả về {n_out.return_value}.",
        )

    if o_out.saw_neg_div_diff or n_out.saw_neg_div_diff:
        return (
            "NEG_DIV_SEMANTICS",
            f"Sai khác ngữ nghĩa phép chia/dư số âm (floor division ở Python vs truncation-toward-zero ở C/WASM/JS): "
            f"{old_lang} trả về {o_out.return_value}, trong khi {new_lang} trả về {n_out.return_value}.",
        )

    return (
        "VALUE_MISMATCH",
        f"Sai khác giá trị trả về trực tiếp: {old_lang} trả về {o_out.return_value}, "
        f"trong khi {new_lang} trả về {n_out.return_value}.",
    )


def _make_counterexample(
    old_ir: IRFunction,
    new_ir: IRFunction,
    old_lang: str,
    new_lang: str,
    vals: List[int],
    o_out: _LangVMOutcome,
    n_out: _LangVMOutcome,
) -> Tuple[str, Dict[str, Any]]:
    div_kind, reason = _classify_divergence(old_lang, new_lang, o_out, n_out)
    old_inputs = {p.name: v for p, v in zip(old_ir.params, vals)}
    new_inputs = {p.name: v for p, v in zip(new_ir.params, vals)}
    cx = {
        "inputs": old_inputs,
        "new_inputs": new_inputs,
        "old_result": _fmt_outcome(o_out),
        "new_result": _fmt_outcome(n_out),
        "reason": reason,
    }
    return div_kind, cx


# ---------------------------------------------------------------------------
# Public Cross-Language Equivalence API
# ---------------------------------------------------------------------------


def prove_cross_language_equivalence(
    old_code: Union[str, bytes, bytearray, memoryview],
    new_code: Union[str, bytes, bytearray, memoryview],
    old_lang: str = "python",
    new_lang: str = "c",
    old_fn: Optional[str] = None,
    new_fn: Optional[str] = None,
) -> Dict[str, Any]:
    """Prove or refute semantic equivalence across Python, TypeScript, C, and WebAssembly."""
    n_old_lang = _normalize_lang(old_lang)
    n_new_lang = _normalize_lang(new_lang)

    def err_reply(
        msg: str,
        parse_errors: List[str],
        ol: str = n_old_lang or str(old_lang),
        nl: str = n_new_lang or str(new_lang),
        ofn: str = old_fn or "",
        nfn: str = new_fn or "",
    ) -> Dict[str, Any]:
        return {
            "ok": False,
            "equivalent": False,
            "status": "ERROR",
            "old_language": ol,
            "new_language": nl,
            "old_function": ofn,
            "new_function": nfn,
            "divergence_kind": "",
            "counterexample": None,
            "paths_checked": 0,
            "smt_queries": 0,
            "summary": msg,
            "details": {"parse_errors": parse_errors},
        }

    if n_old_lang is None:
        return err_reply(
            f"Ngôn ngữ cũ không được hỗ trợ: '{old_lang}'. Hỗ trợ: python, typescript, c, wasm.",
            [f"Unsupported old_lang: {old_lang}"],
        )
    if n_new_lang is None:
        return err_reply(
            f"Ngôn ngữ mới không được hỗ trợ: '{new_lang}'. Hỗ trợ: python, typescript, c, wasm.",
            [f"Unsupported new_lang: {new_lang}"],
        )

    def _is_empty_code(c: Any) -> bool:
        if c is None:
            return True
        if isinstance(c, (bytes, bytearray, memoryview)):
            return len(c) == 0
        return not str(c).strip()

    empty_errs: List[str] = []
    if _is_empty_code(old_code):
        empty_errs.append("Mã nguồn Hàm Cũ đang trống.")
    if _is_empty_code(new_code):
        empty_errs.append("Mã nguồn Hàm Mới đang trống.")
    if empty_errs:
        return err_reply(" ".join(empty_errs), empty_errs)

    old_mod = _lift_source(old_code, n_old_lang, "old_module")
    new_mod = _lift_source(new_code, n_new_lang, "new_module")

    parse_errors: List[str] = list(old_mod.parse_errors) + list(new_mod.parse_errors)
    if not old_mod.functions:
        parse_errors.append(f"Không tìm thấy định nghĩa hàm hợp lệ trong mã nguồn {n_old_lang} (cũ).")
    if not new_mod.functions:
        parse_errors.append(f"Không tìm thấy định nghĩa hàm hợp lệ trong mã nguồn {n_new_lang} (mới).")
    if parse_errors:
        return err_reply(
            f"Lỗi phân tích / giải mã khi nâng lên SSA IR: {'; '.join(parse_errors)}",
            parse_errors,
        )

    old_ir_raw = _select_fn(old_mod, old_fn)
    new_ir_raw = _select_fn(new_mod, new_fn)
    if old_ir_raw is None or new_ir_raw is None:
        missing: List[str] = []
        if old_ir_raw is None:
            missing.append(f"Không tìm thấy hàm '{old_fn}' trong mô-đun {n_old_lang}")
        if new_ir_raw is None:
            missing.append(f"Không tìm thấy hàm '{new_fn}' trong mô-đun {n_new_lang}")
        return err_reply("; ".join(missing) + ".", missing)

    if len(old_ir_raw.params) != len(new_ir_raw.params):
        return err_reply(
            (
                f"Số lượng tham số không khớp giữa '{old_ir_raw.name}' ({len(old_ir_raw.params)} tham số, {n_old_lang}) "
                f"và '{new_ir_raw.name}' ({len(new_ir_raw.params)} tham số, {n_new_lang})."
            ),
            ["Parameter arity mismatch"],
            ofn=old_ir_raw.name,
            nfn=new_ir_raw.name,
        )

    # Preserve unfolded IR for authentic language-specific concrete VM execution
    # (so Python constant folding never erases C/WASM i32 wrap or trunc-div constants!)
    old_ir_sym = old_ir_raw.clone()
    new_ir_sym = new_ir_raw.clone()
    if n_old_lang == "python":
        optimize_function_ssa(old_ir_sym)
    if n_new_lang == "python":
        optimize_function_ssa(new_ir_sym)

    arity = len(old_ir_raw.params)
    canon_params = [f"p{i}" for i in range(arity)]
    public_params = [p.name for p in old_ir_raw.params]

    old_vm = _LangIRInterpreter(n_old_lang, gas_limit=4000)
    new_vm = _LangIRInterpreter(n_new_lang, gas_limit=4000)

    needs_i32_check = _is_i32_lang(n_old_lang) != _is_i32_lang(n_new_lang)
    needs_div_check = _div_semantics(n_old_lang) != _div_semantics(n_new_lang)

    vectors_tested = 0

    def check_concrete(vals: List[int]) -> Optional[Tuple[str, Dict[str, Any]]]:
        nonlocal vectors_tested
        vectors_tested += 1
        o_args = {p.name: v for p, v in zip(old_ir_raw.params, vals)}
        n_args = {p.name: v for p, v in zip(new_ir_raw.params, vals)}
        o_out = old_vm.execute(old_ir_raw, o_args)
        n_out = new_vm.execute(new_ir_raw, n_args)
        if o_out.status != n_out.status:
            return _make_counterexample(old_ir_raw, new_ir_raw, n_old_lang, n_new_lang, vals, o_out, n_out)
        if o_out.status == "OK":
            ov, nv = o_out.return_value, n_out.return_value
            if ov != nv:
                return _make_counterexample(old_ir_raw, new_ir_raw, n_old_lang, n_new_lang, vals, o_out, n_out)
        return None

    def non_equiv_reply(
        div_kind: str,
        cx: Dict[str, Any],
        paths_checked: int,
        smt_queries: int,
        phase: str,
    ) -> Dict[str, Any]:
        return {
            "ok": True,
            "equivalent": False,
            "status": "NON_EQUIVALENT",
            "old_language": n_old_lang,
            "new_language": n_new_lang,
            "old_function": old_ir_raw.name,
            "new_function": new_ir_raw.name,
            "divergence_kind": div_kind,
            "counterexample": cx,
            "paths_checked": paths_checked,
            "smt_queries": smt_queries,
            "summary": (
                f"Phát hiện KHÔNG tương đương ngữ nghĩa [{div_kind}] giữa "
                f"{n_old_lang}:{old_ir_raw.name} và {n_new_lang}:{new_ir_raw.name} "
                f"với đầu vào {cx['inputs']} — {cx['reason']}"
            ),
            "details": {
                "params": public_params,
                "vectors_tested": vectors_tested,
                "detected_phase": phase,
                "i32_checked": needs_i32_check,
                "neg_div_checked": needs_div_check,
                "parse_errors": [],
            },
        }

    # -----------------------------------------------------------------------
    # Step 1: Language-Aware Differential Concrete Probing
    # Phase 1A: Small, constant-neighbor & negative-division vectors FIRST
    # Phase 1B: i32 overflow & INT32_MIN/INT32_MAX extreme boundary vectors SECOND
    # -----------------------------------------------------------------------
    all_consts = sorted(set(_collect_int_constants(old_ir_raw) + _collect_int_constants(new_ir_raw)))
    small_pool: List[int] = []
    seen_s: Set[int] = set()
    for v in (0, 1, -1, 2, -2, 3, -3, -5, 5, -7, 7, -9, 10, -10, 64, -64):
        if v not in seen_s:
            seen_s.add(v)
            small_pool.append(v)
    for c in all_consts[:12]:
        for delta in (-1, 0, 1):
            v = c + delta
            if INT32_MIN <= v <= INT32_MAX and v not in seen_s:
                seen_s.add(v)
                small_pool.append(v)

    overflow_pool: List[int] = [
        INT32_MAX,
        INT32_MIN,
        INT32_MAX - 1,
        INT32_MIN + 1,
        1073741824,
        -1073741824,
        1073741823,
        65536,
        -65536,
        46341,
        -46341,
        50000,
        100000,
    ]

    phase_a: List[List[int]] = []
    phase_b: List[List[int]] = []
    seen_tuples: Set[Tuple[int, ...]] = set()

    def push_vec(bucket: List[List[int]], vec: List[int], limit: int) -> None:
        if len(bucket) >= limit:
            return
        kt = tuple(vec)
        if kt not in seen_tuples:
            seen_tuples.add(kt)
            bucket.append(vec)

    if arity == 0:
        push_vec(phase_a, [], 4)
    elif arity == 1:
        for v in small_pool:
            push_vec(phase_a, [v], 64)
        for v in overflow_pool:
            push_vec(phase_b, [v], 64)
    else:
        # Priority zero-trap and negative-division pairs
        neg_div_seeds = [
            (0, 0),
            (1, 0),
            (-7, 0),
            (-7, 2),
            (-5, 3),
            (7, -2),
            (-9, 2),
            (-1, 2),
            (1, -2),
            (-3, 2),
            (5, -3),
        ]
        for a, b in neg_div_seeds:
            row = [1] * arity
            row[0], row[1] = a, b
            push_vec(phase_a, row, 128)
        for v in small_pool:
            push_vec(phase_a, [v] * arity, 128)
        for anchor in (0, 1, 2, -1, -7):
            for axis in range(arity):
                for v in small_pool[:10]:
                    row = [anchor] * arity
                    row[axis] = v
                    push_vec(phase_a, row, 128)
        for v1 in small_pool[:6]:
            for v2 in small_pool[:6]:
                row = [0] * arity
                row[0], row[1] = v1, v2
                push_vec(phase_a, row, 128)

        # Priority i32 overflow pairs
        ovf_seeds = [
            (INT32_MAX, 1),
            (INT32_MAX, 2),
            (INT32_MAX, 0),
            (INT32_MIN, -1),
            (INT32_MIN, 1),
            (INT32_MIN, 0),
            (1073741824, 1073741824),
            (-1073741824, -1073741825),
            (46341, 46341),
            (65536, 65536),
            (INT32_MAX, INT32_MAX),
            (1, 31),
            (1, 30),
            (INT32_MAX, -1),
            (INT32_MIN, 2),
        ]
        for a, b in ovf_seeds:
            row = [1] * arity
            row[0], row[1] = a, b
            push_vec(phase_b, row, 128)
        for v in overflow_pool:
            push_vec(phase_b, [v] * arity, 128)
        for anchor in (1, -1, 2, 0, INT32_MAX, INT32_MIN):
            for axis in range(arity):
                for v in overflow_pool[:8]:
                    row = [anchor] * arity
                    row[axis] = v
                    push_vec(phase_b, row, 128)

    for vals in phase_a:
        hit = check_concrete(vals)
        if hit is not None:
            return non_equiv_reply(hit[0], hit[1], 0, 0, "concrete_boundary_and_neg_div")

    for vals in phase_b:
        hit = check_concrete(vals)
        if hit is not None:
            return non_equiv_reply(hit[0], hit[1], 0, 0, "concrete_i32_overflow_edge")

    # -----------------------------------------------------------------------
    # Step 2: Unified SSA IR Symbolic Path Extraction + DPLL(T) Equivalence
    # -----------------------------------------------------------------------
    max_abs = max((abs(c) for c in all_consts), default=0)
    bound_mag = min(16384, max(128, max_abs + 32))
    solver = DPLLTSolver(default_lo=-bound_mag, default_hi=bound_mag)

    old_sums, old_meta = _extract_cross_paths(old_ir_sym, n_old_lang, canon_params, "old", solver)
    new_sums, new_meta = _extract_cross_paths(new_ir_sym, n_new_lang, canon_params, "new", solver)

    smt_queries = old_meta.smt_queries + new_meta.smt_queries
    hit_bound = old_meta.hit_bound or new_meta.hit_bound
    solver_unknown = old_meta.solver_unknown or new_meta.solver_unknown
    has_opaque_ops = old_meta.has_opaque_ops or new_meta.has_opaque_ops
    has_float_div = old_meta.has_float_div or new_meta.has_float_div
    spurious_witness_seen = False
    unproven_i32_overflow = False
    unproven_neg_div = False
    paths_checked = 0

    def try_diff_query(
        q_constraints: List[SymExpr],
        custom_solver: Optional[DPLLTSolver] = None,
        max_steps: int = 640,
    ) -> Optional[Tuple[str, Dict[str, Any]]]:
        nonlocal smt_queries, solver_unknown, spurious_witness_seen
        s_obj = custom_solver or solver
        st, model, q_cnt = _solve_constraints(s_obj, q_constraints, max_steps=max_steps)
        smt_queries += q_cnt
        if st == "UNKNOWN":
            solver_unknown = True
            return None
        if st == "SAT" and model is not None:
            vals = [int(model.get(cp, 0)) for cp in canon_params]
            hit = check_concrete(vals)
            if hit is not None:
                return hit
            # Probe ±1 neighbors around SMT model (especially useful for non-multiple neg-div!)
            for axis in range(arity):
                for delta in (-1, 1):
                    alt = list(vals)
                    cand = alt[axis] + delta
                    if INT32_MIN <= cand <= INT32_MAX:
                        alt[axis] = cand
                        hit2 = check_concrete(alt)
                        if hit2 is not None:
                            return hit2
            spurious_witness_seen = True
        return None

    for s_old in old_sums:
        for s_new in new_sums:
            paths_checked += 1
            joint = s_old.constraints + s_new.constraints

            # Quick feasibility check via interval bounds before heavy work
            p_bounds = _derive_param_intervals(
                joint,
                canon_params,
                default_lo=INT32_MIN,
                default_hi=INT32_MAX,
            )
            if p_bounds is None:
                continue

            if s_old.is_trap and s_new.is_trap:
                continue
            if s_old.is_trap != s_new.is_trap:
                hit = try_diff_query(joint)
                if hit is not None:
                    return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_trap_mismatch")
                continue

            if s_old.is_void_return and s_new.is_void_return:
                continue
            if s_old.is_void_return != s_new.is_void_return:
                hit = try_diff_query(joint)
                if hit is not None:
                    return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_void_mismatch")
                continue

            assert s_old.ret_expr is not None and s_new.ret_expr is not None
            subs = _extract_equalities(joint)
            ro = _simplify_sym_expr(_subst_sym(s_old.ret_expr, subs))
            rn = _simplify_sym_expr(_subst_sym(s_new.ret_expr, subs))

            algebraically_equal = ro == rn
            if not algebraically_equal:
                po = _to_poly(ro)
                pn = _to_poly(rn)
                if po is not None and pn is not None:
                    diff = _poly_add(po, pn, -1)
                    if not diff:
                        algebraically_equal = True
                    elif len(diff) == 1 and () in diff:
                        hit = try_diff_query(joint)
                        if hit is not None:
                            return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_const_diff")
                        continue
                    else:
                        var_terms = [(k, v) for k, v in diff.items() if len(k) == 1]
                        const_term = diff.get((), 0)
                        if (
                            len(diff) == len(var_terms) + (1 if () in diff else 0)
                            and len(var_terms) == 1
                        ):
                            (vname,), coeff = var_terms[0]
                            if coeff != 0 and const_term % coeff == 0:
                                root = -const_term // coeff
                                hit = try_diff_query(
                                    joint + [SymBinOp("!=", SymVar(vname), SymConst(root))]
                                )
                                if hit is not None:
                                    return non_equiv_reply(
                                        hit[0], hit[1], paths_checked, smt_queries, "smt_affine_diff"
                                    )
                                continue

            if not algebraically_equal:
                if _is_bool_like(ro) and _is_bool_like(rn):
                    for diff_q in ([ro, SymNot(rn)], [SymNot(ro), rn]):
                        hit = try_diff_query(joint + diff_q)
                        if hit is not None:
                            return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_bool_diff")
                else:
                    hit = try_diff_query(joint + [SymBinOp("!=", ro, rn)])
                    if hit is not None:
                        return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_value_diff")
                    for cmp_op in ("<", ">"):
                        hit = try_diff_query(joint + [SymBinOp(cmp_op, ro, rn)])
                        if hit is not None:
                            return non_equiv_reply(hit[0], hit[1], paths_checked, smt_queries, "smt_order_diff")

            # ---------------------------------------------------------------
            # Step 3: Cross-Language Soundness Verification on Joint Path
            # Check i32 overflow-freedom and neg-div safety over [INT32_MIN, INT32_MAX]
            # ---------------------------------------------------------------
            if needs_i32_check or needs_div_check:
                # Only need to check if joint constraints are actually feasible
                st_j, j_model, q_j = _solve_constraints(solver, joint, max_steps=160)
                smt_queries += q_j
                if st_j == "UNSAT":
                    continue
                if st_j == "UNKNOWN":
                    solver_unknown = True

                # 3A. Check i32 overflow on arithmetic ops of the i32 side
                if needs_i32_check:
                    i32_arith = s_old.arith_exprs if _is_i32_lang(n_old_lang) else s_new.arith_exprs
                    for a_expr in i32_arith:
                        a_sub = _simplify_sym_expr(_subst_sym(a_expr, subs))
                        iv_lo, iv_hi = _eval_sym_interval(a_sub, p_bounds)
                        if iv_lo < INT32_MIN or iv_hi > INT32_MAX:
                            # Try extreme interval corner points directly on the concrete VM
                            corner_lo = [p_bounds[cp][0] for cp in canon_params]
                            corner_hi = [p_bounds[cp][1] for cp in canon_params]
                            for cand_vec in (corner_lo, corner_hi):
                                hit = check_concrete(cand_vec)
                                if hit is not None:
                                    return non_equiv_reply(
                                        hit[0], hit[1], paths_checked, smt_queries, "smt_i32_corner_overflow"
                                    )
                            # Try single-axis extreme mixtures
                            if j_model is not None:
                                base_v = [int(j_model.get(cp, 0)) for cp in canon_params]
                                for axis, cp in enumerate(canon_params):
                                    for ep in p_bounds[cp]:
                                        alt = list(base_v)
                                        alt[axis] = ep
                                        hit = check_concrete(alt)
                                        if hit is not None:
                                            return non_equiv_reply(
                                                hit[0],
                                                hit[1],
                                                paths_checked,
                                                smt_queries,
                                                "smt_i32_axis_overflow",
                                            )
                            unproven_i32_overflow = True

                # 3B. Check negative division / modulo semantics
                if needs_div_check:
                    all_divs = s_old.div_ops + s_new.div_ops
                    for _dop, l_e, r_e in all_divs:
                        ls = _simplify_sym_expr(_subst_sym(l_e, subs))
                        rs = _simplify_sym_expr(_subst_sym(r_e, subs))
                        l_lo, l_hi = _eval_sym_interval(ls, p_bounds)
                        r_lo, r_hi = _eval_sym_interval(rs, p_bounds)

                        # Proven identical iff numerator is 0, divisor is 1, or both strictly same sign
                        # (and INT32_MIN / -1 unreachable)
                        int32_min_div_risk = (
                            l_lo <= INT32_MIN <= l_hi and r_lo <= -1 <= r_hi
                        )
                        same_pos = l_lo >= 0 and r_lo > 0
                        same_neg = l_hi <= 0 and r_hi < 0 and not int32_min_div_risk
                        trivial_safe = (l_lo == 0 and l_hi == 0) or (r_lo == 1 and r_hi == 1)
                        if same_pos or same_neg or trivial_safe:
                            continue

                        # Query SMT for opposite-sign operands along this path
                        opp_queries = [
                            [SymBinOp("<", ls, SymConst(0)), SymBinOp(">", rs, SymConst(0))],
                            [SymBinOp(">", ls, SymConst(0)), SymBinOp("<", rs, SymConst(0))],
                        ]
                        for oq in opp_queries:
                            hit = try_diff_query(joint + oq)
                            if hit is not None:
                                return non_equiv_reply(
                                    hit[0], hit[1], paths_checked, smt_queries, "smt_neg_div_witness"
                                )
                        unproven_neg_div = True

    if (
        not hit_bound
        and not has_opaque_ops
        and not has_float_div
        and not spurious_witness_seen
        and not unproven_i32_overflow
        and not unproven_neg_div
        and paths_checked > 0
    ):
        return {
            "ok": True,
            "equivalent": True,
            "status": "EQUIVALENT",
            "old_language": n_old_lang,
            "new_language": n_new_lang,
            "old_function": old_ir_raw.name,
            "new_function": new_ir_raw.name,
            "divergence_kind": "",
            "counterexample": None,
            "paths_checked": paths_checked,
            "smt_queries": smt_queries,
            "summary": (
                f"Đã chứng minh TƯƠNG ĐƯƠNG ngữ nghĩa đa ngôn ngữ ({n_old_lang}:{old_ir_raw.name} ≡ "
                f"{n_new_lang}:{new_ir_raw.name}) trên toàn bộ {paths_checked} cặp đường chạy khả thi "
                f"({smt_queries} truy vấn SMT DPLL(T), {vectors_tested} vector biên i32/chia-âm sạch)."
            ),
            "details": {
                "params": public_params,
                "old_paths": len(old_sums),
                "new_paths": len(new_sums),
                "vectors_tested": vectors_tested,
                "i32_checked": needs_i32_check,
                "neg_div_checked": needs_div_check,
                "parse_errors": [],
            },
        }

    reasons: List[str] = []
    if hit_bound:
        reasons.append("chạm giới hạn độ sâu hoặc vòng lặp")
    if solver_unknown:
        reasons.append("bộ giải SMT trả về UNKNOWN cho ràng buộc phức tạp")
    if has_float_div:
        reasons.append("có phép chia thực '/'")
    if has_opaque_ops:
        reasons.append("có lời gọi hàm ngoài hoặc thao tác bộ nhớ tổng quát")
    if unproven_i32_overflow:
        reasons.append("chưa thể chứng minh tuyệt đối không tràn số i32 trên toàn miền")
    if unproven_neg_div:
        reasons.append("chưa thể chứng minh tuyệt đối không sai khác chia/dư số âm")
    if spurious_witness_seen:
        reasons.append("mô hình SMT cần kiểm tra bổ sung")
    if paths_checked == 0:
        reasons.append("không trích xuất được cặp đường chạy hoàn chỉnh")

    return {
        "ok": True,
        "equivalent": False,
        "status": "UNKNOWN",
        "old_language": n_old_lang,
        "new_language": n_new_lang,
        "old_function": old_ir_raw.name,
        "new_function": new_ir_raw.name,
        "divergence_kind": "",
        "counterexample": None,
        "paths_checked": paths_checked,
        "smt_queries": smt_queries,
        "summary": (
            f"Chưa thể kết luận tương đương hoàn toàn giữa {n_old_lang}:{old_ir_raw.name} "
            f"và {n_new_lang}:{new_ir_raw.name} ({', '.join(reasons)}); "
            f"không phát hiện sai khác trên {vectors_tested} vector kiểm thử và {paths_checked} cặp đường chạy."
        ),
        "details": {
            "params": public_params,
            "old_paths": len(old_sums),
            "new_paths": len(new_sums),
            "vectors_tested": vectors_tested,
            "i32_checked": needs_i32_check,
            "neg_div_checked": needs_div_check,
            "reasons": reasons,
            "parse_errors": [],
        },
    }
