"""Inter-Procedural Call-Graph Taint Analyzer powered by HYPERION SSA IR, Abstract Interpretation & DPLL(T)."""

import ast
from dataclasses import dataclass, field
from pathlib import Path
import re
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.frontends.python_lifter import (
    SANITIZERS as PY_SANITIZERS,
    TAINT_SOURCES as PY_TAINT_SOURCES,
    lift_python_source,
)
from hyperion.frontends.ts_dsl_parser import (
    TS_SANITIZERS,
    TS_TAINT_SOURCES,
    parse_ts_dsl_source,
)
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import (
    ArrayLoadOp,
    ArrayStoreOp,
    AssignOp,
    BinaryOp,
    CallOp,
    IRFunction,
    IRModule,
    IRValue,
    PhiOp,
    ReturnOp,
    SSAVar,
    SinkOp,
    UnaryOp,
)
from hyperion.symbolic.engine import run_symbolic_execution

SUPPORTED_EXTS = {".py", ".ts", ".tsx", ".js", ".jsx"}
SKIP_DIRS = {".git", "__pycache__", "node_modules", ".pytest_cache", "data", "docs"}
MAX_FILE_BYTES = 512 * 1024
MAX_GRAPH_NODES = 80
MAX_PROPAGATION_ITERS = 32
MAX_CHAIN_LEN = 10

CRITICAL_BUG_KINDS = {"DIV_BY_ZERO", "BUFFER_OOB", "TAINT_REACHABLE", "ASSERTION_VIOLATION"}

KNOWN_TAINT_SOURCES: Set[str] = (
    {s.lower() for s in PY_TAINT_SOURCES}
    | {s.lower() for s in TS_TAINT_SOURCES}
    | {
        "input",
        "raw_input",
        "read_packet",
        "readpacket",
        "recv",
        "request",
        "getenv",
        "get_param",
        "getparam",
        "get_query_param",
        "getqueryparam",
        "get_user_input",
        "getuserinput",
        "read_input",
        "readinput",
        "req_body",
        "reqbody",
        "read_line",
        "readline",
        "prompt",
        "argv",
        "untrusted_input",
        "untrustedinput",
    }
)

KNOWN_SANITIZERS: Set[str] = (
    {s.lower() for s in PY_SANITIZERS}
    | {s.lower() for s in TS_SANITIZERS}
    | {
        "sanitize",
        "sanitize_input",
        "sanitize_sql",
        "sanitize_html",
        "escape",
        "escape_sql",
        "escape_html",
        "escapesql",
        "escapehtml",
        "html_escape",
        "validate",
        "validate_int",
        "validateint",
        "validate_input",
        "validateinput",
        "validate_id",
        "clamp",
        "parse_int",
        "parseint",
        "clean_input",
        "cleaninput",
        "quote",
    }
)

HEURISTIC_TAINT_SUBSTRS = (
    "input",
    "user",
    "query",
    "payload",
    "cmd",
    "packet",
    "raw",
    "untrusted",
)
HEURISTIC_TAINT_TOKENS = {"req", "request", "body", "param", "params", "sql"}

IGNORED_SYNTHETIC_CALLEES = {"alloc_array", "dynamic_call", "select", "len"}
GENERIC_AMBIGUOUS_NAMES = {
    "get",
    "set",
    "run",
    "init",
    "__init__",
    "parse",
    "format",
    "clone",
    "uses",
    "defs",
    "to_dict",
    "keys",
    "values",
    "items",
    "handle",
    "emit",
    "main",
    "reset",
    "clear",
    "close",
    "read",
    "write",
    "update",
    "delete",
    "load",
    "save",
    "check",
    "render",
}

CWE_MAP = {
    "DIV_BY_ZERO": "CWE-369",
    "BUFFER_OOB": "CWE-125",
    "TAINT_REACHABLE": "CWE-89",
    "TAINT_MULTIHOP": "CWE-89",
    "ASSERTION_VIOLATION": "CWE-617",
}

RULE_MAP = {
    "TAINT_MULTIHOP": "HYP-TAINT-MULTIHOP",
    "TAINT_REACHABLE": "HYP-TAINT-SINK",
    "DIV_BY_ZERO": "HYP-DIV-ZERO",
    "BUFFER_OOB": "HYP-BUFFER-OOB",
    "ASSERTION_VIOLATION": "HYP-ASSERT-FAIL",
}

_TS_IMPORT_RE = re.compile(
    r"""import\s+(?:type\s+)?(?:\{([^}]+)\}|(\w+)|\*\s+as\s+(\w+))\s+from\s+['"]([^'"]+)['"]""",
    re.MULTILINE,
)
_CAMEL_RE = re.compile(r"([a-z0-9])([A-Z])")


def _detect_lang(path: Path) -> Optional[str]:
    ext = path.suffix.lower()
    if ext == ".py":
        return "python"
    if ext in (".ts", ".tsx", ".js", ".jsx"):
        return "typescript"
    return None


def _is_test_file(rel_path: str) -> bool:
    p = Path(rel_path)
    parts = {part.lower() for part in p.parts}
    name = p.name.lower()
    if "tests" in parts or "__tests__" in parts:
        return True
    return (
        name.startswith("test_")
        or name.endswith(("_test.py", ".test.ts", ".spec.ts", ".test.js", ".spec.js", ".test.tsx", ".test.jsx"))
    )


def _split_ident_tokens(name: str) -> Set[str]:
    s = _CAMEL_RE.sub(r"\1_\2", name)
    return {tok for tok in re.split(r"[^a-zA-Z0-9]+", s.lower()) if tok}


def _is_heuristic_tainted_param(param_name: str) -> bool:
    low = param_name.lower()
    if any(tok in low for tok in HEURISTIC_TAINT_SUBSTRS):
        return True
    tokens = _split_ident_tokens(param_name)
    return bool(tokens & HEURISTIC_TAINT_TOKENS)


def _is_source_call(ins: CallOp) -> bool:
    if ins.is_taint_source:
        return True
    short = ins.callee.split(".")[-1].lower()
    if short.startswith("getattr_"):
        return False
    return short in KNOWN_TAINT_SOURCES or short.startswith(("untrusted_", "untrusted"))


def _is_sanitizer_call(ins: CallOp) -> bool:
    if ins.is_sanitizer:
        return True
    short = ins.callee.split(".")[-1].lower()
    if short.startswith("getattr_"):
        return False
    return short in KNOWN_SANITIZERS or short.startswith(("sanitize_", "sanitize", "escape_", "escapesql", "escapehtml"))


def _collect_source_files(
    target: Path, max_files: int, include_tests: bool
) -> Tuple[Path, List[Tuple[Path, str]], List[str]]:
    """Collect supported source files safely within target boundary."""
    errors: List[str] = []
    cap = max(1, min(int(max_files), 300))

    if target.is_file():
        if _detect_lang(target) is None:
            return target.parent, [], [f"Định dạng tệp chưa được hỗ trợ: {target.name}"]
        if target.stat().st_size > MAX_FILE_BYTES:
            return target.parent, [], [f"Tệp vượt quá giới hạn {MAX_FILE_BYTES // 1024}KB: {target.name}"]
        return target.parent, [(target, target.name)], []

    root = target.resolve()
    collected: List[Tuple[Path, str]] = []
    stack: List[Path] = [root]

    while stack and len(collected) < cap:
        cur = stack.pop()
        try:
            entries = sorted(cur.iterdir(), key=lambda p: p.name.lower())
        except OSError as exc:
            errors.append(f"Không thể đọc thư mục {cur.name}: {exc}")
            continue
        subdirs: List[Path] = []
        for entry in entries:
            if entry.is_symlink():
                continue
            name = entry.name
            if entry.is_dir():
                if name in SKIP_DIRS or name.startswith(".venv"):
                    continue
                subdirs.append(entry)
                continue
            if not entry.is_file():
                continue
            if _detect_lang(entry) is None:
                continue
            try:
                resolved = entry.resolve()
                rel = resolved.relative_to(root).as_posix()
            except ValueError:
                continue
            if not include_tests and _is_test_file(rel):
                continue
            try:
                if resolved.stat().st_size > MAX_FILE_BYTES:
                    continue
            except OSError:
                continue
            collected.append((resolved, rel))
            if len(collected) >= cap:
                break
        for sd in reversed(subdirs):
            stack.append(sd)

    return root, collected, errors


def _extract_imports(src: str, lang: str, rel_file: str) -> Dict[str, List[str]]:
    """Return map: local_symbol_or_module -> list of candidate module stem/path hints."""
    hints: Dict[str, List[str]] = {}
    if lang == "python":
        try:
            tree = ast.parse(src)
        except SyntaxError:
            return hints
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                mod = (node.module or "").replace(".", "/")
                if not mod:
                    continue
                for alias in node.names:
                    local = alias.asname or alias.name
                    hints.setdefault(local, []).append(mod)
                    if alias.name != "*":
                        hints.setdefault(alias.name, []).append(mod)
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    mod = alias.name.replace(".", "/")
                    local = alias.asname or alias.name.split(".")[-1]
                    hints.setdefault(local, []).append(mod)
    else:
        for m in _TS_IMPORT_RE.finditer(src):
            named, default_imp, ns_imp, mod_spec = m.groups()
            mod_clean = mod_spec.lstrip("./").replace("\\", "/")
            if named:
                for raw_item in named.split(","):
                    part = raw_item.strip()
                    if not part:
                        continue
                    if " as " in part:
                        orig, alias = [x.strip() for x in part.split(" as ", 1)]
                        hints.setdefault(alias, []).append(mod_clean)
                        hints.setdefault(orig, []).append(mod_clean)
                    else:
                        hints.setdefault(part, []).append(mod_clean)
            if default_imp:
                hints.setdefault(default_imp, []).append(mod_clean)
            if ns_imp:
                hints.setdefault(ns_imp, []).append(mod_clean)
    return hints


def _lift_source(code: str, lang: str, rel_path: str) -> IRModule:
    stem = Path(rel_path).stem or "module"
    if lang == "typescript":
        return parse_ts_dsl_source(code, module_name=stem, source_file=rel_path)
    return lift_python_source(code, module_name=stem, source_file=rel_path)


@dataclass
class _CallSite:
    callee_name: str
    callee_fid: Optional[str]
    line: int
    arg_param_deps: List[List[int]] = field(default_factory=list)
    arg_source_deps: List[List[str]] = field(default_factory=list)
    returns_to: Optional[str] = None
    is_source: bool = False
    is_sanitizer: bool = False


@dataclass
class _FunctionRecord:
    fid: str
    name: str
    short_name: str
    class_prefix: str
    rel_file: str
    language: str
    line_start: int
    fn: IRFunction
    imports: Dict[str, List[str]]
    heuristic_tainted_params: Set[int] = field(default_factory=set)
    is_source: bool = False
    is_sanitizer: bool = False
    has_sink: bool = False
    direct_sources: Set[str] = field(default_factory=set)
    sink_entries: List[Tuple[str, int]] = field(default_factory=list)
    calls: List[_CallSite] = field(default_factory=list)
    # Propagated inter-procedural summary state
    param_to_return: Set[int] = field(default_factory=set)
    source_to_return: Set[str] = field(default_factory=set)
    # (param_idx, sink_kind) -> (sink_fid, sink_line, chain_fids)
    param_to_sink: Dict[Tuple[int, str], Tuple[str, int, List[str]]] = field(default_factory=dict)
    # (source_name, sink_kind) -> (sink_fid, sink_line, chain_fids)
    source_to_sink: Dict[Tuple[str, str], Tuple[str, int, List[str]]] = field(default_factory=dict)
    # Incoming tainted param indices propagated from callers
    incoming_tainted_params: Set[int] = field(default_factory=set)
    local_bugs: List[Dict[str, Any]] = field(default_factory=list)
    smt_queries: int = 0
    paths_explored: int = 0


def _resolve_callee(
    callee_name: str,
    caller: _FunctionRecord,
    by_file_name: Dict[Tuple[str, str], str],
    by_file_short: Dict[Tuple[str, str], List[str]],
    by_global_name: Dict[str, List[str]],
    by_global_short: Dict[str, List[str]],
    records: Dict[str, _FunctionRecord],
) -> Optional[str]:
    if not callee_name or callee_name in IGNORED_SYNTHETIC_CALLEES or callee_name.startswith("getattr_"):
        return None
    short = callee_name.split(".")[-1]
    if short in KNOWN_TAINT_SOURCES or short in KNOWN_SANITIZERS:
        # Still allow local wrapper function with same name? No, treat known APIs as leaves.
        if short.lower() in KNOWN_TAINT_SOURCES or short.lower() in KNOWN_SANITIZERS:
            return None

    # 1. Exact qualified name in same file
    same_exact = by_file_name.get((caller.rel_file, callee_name))
    if same_exact is not None:
        return same_exact

    # 1b. Same class method call in same file (e.g. self.helper())
    if caller.class_prefix and "." not in callee_name:
        cls_exact = by_file_name.get((caller.rel_file, f"{caller.class_prefix}.{callee_name}"))
        if cls_exact is not None:
            return cls_exact

    # 2. Exact short name in same file
    same_short = by_file_short.get((caller.rel_file, short), [])
    if len(same_short) == 1:
        return same_short[0]
    if len(same_short) > 1:
        # Prefer top-level function over method if caller is top-level
        if not caller.class_prefix:
            for cand in same_short:
                if not records[cand].class_prefix:
                    return cand
        return same_short[0]

    # 3. Exact qualified name globally if unambiguous or imported
    glob_exact = by_global_name.get(callee_name, [])
    if len(glob_exact) == 1:
        return glob_exact[0]

    # 4. Exact short name globally via import hints
    glob_short = by_global_short.get(short, [])
    if not glob_short:
        return None

    hints = caller.imports.get(short, []) + caller.imports.get(callee_name, [])
    if hints:
        for cand in glob_short:
            cand_file = records[cand].rel_file
            cand_stem = cand_file.rsplit(".", 1)[0]
            for h in hints:
                if cand_stem == h or cand_stem.endswith("/" + h) or Path(cand_file).stem == Path(h).name:
                    return cand

    # 5. Unambiguous global short name (skip generic names across unrelated files if lang differs)
    if len(glob_short) == 1:
        cand = glob_short[0]
        if records[cand].language == caller.language:
            return cand
        if short.lower() not in GENERIC_AMBIGUOUS_NAMES:
            return cand
        return None

    # 6. Ambiguous global short name: best match only for non-generic names in same dir/language
    if short.lower() in GENERIC_AMBIGUOUS_NAMES:
        return None
    caller_dir = Path(caller.rel_file).parent.as_posix()
    same_lang = [c for c in glob_short if records[c].language == caller.language]
    pool = same_lang or glob_short
    same_dir = [c for c in pool if Path(records[c].rel_file).parent.as_posix() == caller_dir]
    if len(same_dir) == 1:
        return same_dir[0]
    return None


def _eval_function_taint(
    rec: _FunctionRecord,
    records: Dict[str, _FunctionRecord],
    resolver_ctx: Tuple[Any, ...],
    record_calls: bool = False,
) -> Tuple[
    Set[int],
    Set[str],
    Dict[Tuple[int, str], Tuple[str, int, List[str]]],
    Dict[Tuple[str, str], Tuple[str, int, List[str]]],
    bool,
    bool,
    bool,
]:
    """Run monotone intra-procedural SSA taint summary transfer using current callee summaries."""
    fn = rec.fn
    var_params: Dict[str, Set[int]] = {}
    var_sources: Dict[str, Set[str]] = {}
    for idx, p in enumerate(fn.params):
        var_params[p.key()] = {idx}
        var_sources[p.key()] = set()

    def get_deps(val: IRValue) -> Tuple[Set[int], Set[str]]:
        if isinstance(val, SSAVar):
            return var_params.get(val.key(), set()), var_sources.get(val.key(), set())
        return set(), set()

    def merge_into(key: str, ps: Set[int], ss: Set[str]) -> bool:
        cur_p = var_params.setdefault(key, set())
        cur_s = var_sources.setdefault(key, set())
        before_p, before_s = len(cur_p), len(cur_s)
        cur_p.update(ps)
        cur_s.update(ss)
        return len(cur_p) != before_p or len(cur_s) != before_s

    is_source = False
    is_sanitizer = False
    has_sink = False
    sink_entries: List[Tuple[str, int]] = []
    calls_out: List[_CallSite] = []
    call_sites_by_id: Dict[int, _CallSite] = {}

    (
        by_file_name,
        by_file_short,
        by_global_name,
        by_global_short,
    ) = resolver_ctx

    # Bounded intra-procedural fixed point handles loops & Phi nodes cleanly
    ordered_bids = sorted(fn.blocks.keys())
    for _ in range(8):
        changed = False
        for bid in ordered_bids:
            blk = fn.blocks[bid]
            for ins in blk.instructions:
                if isinstance(ins, AssignOp):
                    if ins.dest is not None:
                        ps, ss = get_deps(ins.src)
                        if merge_into(ins.dest.key(), ps, ss):
                            changed = True
                elif isinstance(ins, UnaryOp):
                    if ins.dest is not None:
                        ps, ss = get_deps(ins.operand)
                        if merge_into(ins.dest.key(), ps, ss):
                            changed = True
                elif isinstance(ins, BinaryOp):
                    if ins.dest is not None:
                        lp, ls = get_deps(ins.left)
                        rp, rs = get_deps(ins.right)
                        if merge_into(ins.dest.key(), lp | rp, ls | rs):
                            changed = True
                elif isinstance(ins, PhiOp):
                    if ins.dest is not None:
                        ap: Set[int] = set()
                        asrc: Set[str] = set()
                        for _, val in ins.incomings:
                            vp, vs = get_deps(val)
                            ap.update(vp)
                            asrc.update(vs)
                        if merge_into(ins.dest.key(), ap, asrc):
                            changed = True
                elif isinstance(ins, ArrayLoadOp):
                    if ins.dest is not None:
                        ap, asrc = get_deps(ins.array)
                        ip, isrc = get_deps(ins.index)
                        if merge_into(ins.dest.key(), ap | ip, asrc | isrc):
                            changed = True
                elif isinstance(ins, ArrayStoreOp):
                    # Conservatively propagate stored element taint back to array variable if tracked
                    if isinstance(ins.array, SSAVar):
                        vp, vs = get_deps(ins.value)
                        if merge_into(ins.array.key(), vp, vs):
                            changed = True
                elif isinstance(ins, CallOp):
                    src_call = _is_source_call(ins)
                    san_call = _is_sanitizer_call(ins)
                    if src_call:
                        is_source = True
                        if ins.dest is not None:
                            short = ins.callee.split(".")[-1]
                            if merge_into(ins.dest.key(), set(), {short}):
                                changed = True
                    elif san_call:
                        is_sanitizer = True
                        if ins.dest is not None:
                            var_params.setdefault(ins.dest.key(), set())
                            var_sources.setdefault(ins.dest.key(), set())
                    elif ins.callee == "alloc_array":
                        if ins.dest is not None:
                            var_params.setdefault(ins.dest.key(), set())
                            var_sources.setdefault(ins.dest.key(), set())
                    elif ins.callee == "len":
                        if ins.dest is not None:
                            var_params.setdefault(ins.dest.key(), set())
                            var_sources.setdefault(ins.dest.key(), set())
                    elif ins.callee == "select":
                        if ins.dest is not None:
                            sp: Set[int] = set()
                            ssrc: Set[str] = set()
                            for arg in ins.args[1:]:
                                vp, vs = get_deps(arg)
                                sp.update(vp)
                                ssrc.update(vs)
                            if merge_into(ins.dest.key(), sp, ssrc):
                                changed = True
                    else:
                        callee_fid = _resolve_callee(
                            ins.callee,
                            rec,
                            by_file_name,
                            by_file_short,
                            by_global_name,
                            by_global_short,
                            records,
                        )
                        if callee_fid is not None:
                            callee_rec = records[callee_fid]
                            if ins.dest is not None:
                                rp: Set[int] = set()
                                rsrc: Set[str] = set(callee_rec.source_to_return)
                                for arg_idx, arg in enumerate(ins.args):
                                    if arg_idx in callee_rec.param_to_return:
                                        vp, vs = get_deps(arg)
                                        rp.update(vp)
                                        rsrc.update(vs)
                                if merge_into(ins.dest.key(), rp, rsrc):
                                    changed = True
                        else:
                            # Unknown external / getattr_*: propagate argument taints conservatively
                            if ins.dest is not None:
                                ap = set()
                                asrc = set()
                                for arg in ins.args:
                                    vp, vs = get_deps(arg)
                                    ap.update(vp)
                                    asrc.update(vs)
                                if merge_into(ins.dest.key(), ap, asrc):
                                    changed = True
                elif isinstance(ins, SinkOp):
                    has_sink = True
                    if ins.dest is not None:
                        ap = set()
                        asrc = set()
                        for arg in ins.args:
                            vp, vs = get_deps(arg)
                            ap.update(vp)
                            asrc.update(vs)
                        if merge_into(ins.dest.key(), ap, asrc):
                            changed = True
        if not changed:
            break

    # Collect outputs after intra-procedural convergence
    param_to_return: Set[int] = set()
    source_to_return: Set[str] = set()
    param_to_sink: Dict[Tuple[int, str], Tuple[str, int, List[str]]] = {}
    source_to_sink: Dict[Tuple[str, str], Tuple[str, int, List[str]]] = {}

    def record_p2s(p_idx: int, skind: str, sink_fid: str, sline: int, chain: List[str]) -> None:
        if len(chain) > MAX_CHAIN_LEN:
            return
        k = (p_idx, skind)
        existing = param_to_sink.get(k)
        if existing is None or len(chain) < len(existing[2]):
            param_to_sink[k] = (sink_fid, sline, chain)

    def record_s2s(src: str, skind: str, sink_fid: str, sline: int, chain: List[str]) -> None:
        if len(chain) > MAX_CHAIN_LEN:
            return
        k = (src, skind)
        existing = source_to_sink.get(k)
        if existing is None or len(chain) < len(existing[2]):
            source_to_sink[k] = (sink_fid, sline, chain)

    for bid in ordered_bids:
        blk = fn.blocks[bid]
        for ins in blk.instructions:
            if isinstance(ins, ReturnOp) and ins.value is not None:
                vp, vs = get_deps(ins.value)
                param_to_return.update(vp)
                source_to_return.update(vs)
            elif isinstance(ins, SinkOp):
                if record_calls:
                    sink_entries.append((ins.sink_kind, ins.line))
                for arg in ins.args:
                    vp, vs = get_deps(arg)
                    for p_idx in vp:
                        record_p2s(p_idx, ins.sink_kind, rec.fid, ins.line, [rec.fid])
                    for src in vs:
                        record_s2s(src, ins.sink_kind, rec.fid, ins.line, [rec.fid])
            elif isinstance(ins, CallOp):
                src_call = _is_source_call(ins)
                san_call = _is_sanitizer_call(ins)
                if src_call and record_calls:
                    rec.direct_sources.add(ins.callee.split(".")[-1])
                callee_fid = None
                if not src_call and not san_call:
                    callee_fid = _resolve_callee(
                        ins.callee,
                        rec,
                        by_file_name,
                        by_file_short,
                        by_global_name,
                        by_global_short,
                        records,
                    )
                if record_calls and not ins.callee.startswith("getattr_") and ins.callee not in IGNORED_SYNTHETIC_CALLEES:
                    arg_ps = [sorted(get_deps(a)[0]) for a in ins.args]
                    arg_ss = [sorted(get_deps(a)[1]) for a in ins.args]
                    cs = _CallSite(
                        callee_name=ins.callee,
                        callee_fid=callee_fid,
                        line=ins.line,
                        arg_param_deps=arg_ps,
                        arg_source_deps=arg_ss,
                        returns_to=ins.dest.key() if ins.dest is not None else None,
                        is_source=src_call,
                        is_sanitizer=san_call,
                    )
                    calls_out.append(cs)
                    call_sites_by_id[ins.id] = cs
                if callee_fid is not None and callee_fid != rec.fid:
                    callee_rec = records[callee_fid]
                    # Propagate callee's direct source_to_sink if caller invokes callee
                    for (src_name, skind), (sfid, sline, schain) in callee_rec.source_to_sink.items():
                        if rec.fid not in schain:
                            record_s2s(src_name, skind, sfid, sline, [rec.fid] + schain)
                    # Propagate caller's arg taint into callee's param_to_sink
                    for arg_idx, arg in enumerate(ins.args):
                        vp, vs = get_deps(arg)
                        if not vp and not vs:
                            continue
                        for (c_pidx, skind), (sfid, sline, schain) in callee_rec.param_to_sink.items():
                            if c_pidx != arg_idx or rec.fid in schain:
                                continue
                            new_chain = [rec.fid] + schain
                            for p_idx in vp:
                                record_p2s(p_idx, skind, sfid, sline, new_chain)
                            for src_name in vs:
                                record_s2s(src_name, skind, sfid, sline, new_chain)

    if record_calls:
        rec.calls = calls_out
        rec.sink_entries = sink_entries

    return (
        param_to_return,
        source_to_return,
        param_to_sink,
        source_to_sink,
        is_source,
        is_sanitizer,
        has_sink,
    )


def _refresh_call_site_deps(
    rec: _FunctionRecord,
    records: Dict[str, _FunctionRecord],
) -> None:
    """Refresh per-callsite arg_param_deps / arg_source_deps after fixed-point propagation."""
    fn = rec.fn
    var_params: Dict[str, Set[int]] = {p.key(): {i} for i, p in enumerate(fn.params)}
    var_sources: Dict[str, Set[str]] = {p.key(): set() for p in fn.params}

    def get_deps(val: IRValue) -> Tuple[Set[int], Set[str]]:
        if isinstance(val, SSAVar):
            return var_params.get(val.key(), set()), var_sources.get(val.key(), set())
        return set(), set()

    def merge_into(key: str, ps: Set[int], ss: Set[str]) -> bool:
        cp = var_params.setdefault(key, set())
        cs = var_sources.setdefault(key, set())
        bp, bs = len(cp), len(cs)
        cp.update(ps)
        cs.update(ss)
        return len(cp) != bp or len(cs) != bs

    ordered_bids = sorted(fn.blocks.keys())
    for _ in range(8):
        changed = False
        for bid in ordered_bids:
            for ins in fn.blocks[bid].instructions:
                if isinstance(ins, AssignOp) and ins.dest is not None:
                    if merge_into(ins.dest.key(), *get_deps(ins.src)):
                        changed = True
                elif isinstance(ins, UnaryOp) and ins.dest is not None:
                    if merge_into(ins.dest.key(), *get_deps(ins.operand)):
                        changed = True
                elif isinstance(ins, BinaryOp) and ins.dest is not None:
                    lp, ls = get_deps(ins.left)
                    rp, rs = get_deps(ins.right)
                    if merge_into(ins.dest.key(), lp | rp, ls | rs):
                        changed = True
                elif isinstance(ins, PhiOp) and ins.dest is not None:
                    ap: Set[int] = set()
                    asrc: Set[str] = set()
                    for _, val in ins.incomings:
                        vp, vs = get_deps(val)
                        ap.update(vp)
                        asrc.update(vs)
                    if merge_into(ins.dest.key(), ap, asrc):
                        changed = True
                elif isinstance(ins, ArrayLoadOp) and ins.dest is not None:
                    ap, asrc = get_deps(ins.array)
                    ip, isrc = get_deps(ins.index)
                    if merge_into(ins.dest.key(), ap | ip, asrc | isrc):
                        changed = True
                elif isinstance(ins, ArrayStoreOp) and isinstance(ins.array, SSAVar):
                    if merge_into(ins.array.key(), *get_deps(ins.value)):
                        changed = True
                elif isinstance(ins, CallOp) and ins.dest is not None:
                    if _is_source_call(ins):
                        if merge_into(ins.dest.key(), set(), {ins.callee.split(".")[-1]}):
                            changed = True
                    elif _is_sanitizer_call(ins) or ins.callee in ("alloc_array", "len"):
                        var_params.setdefault(ins.dest.key(), set())
                        var_sources.setdefault(ins.dest.key(), set())
                    elif ins.callee == "select":
                        sp: Set[int] = set()
                        ssrc: Set[str] = set()
                        for a in ins.args[1:]:
                            vp, vs = get_deps(a)
                            sp.update(vp)
                            ssrc.update(vs)
                        if merge_into(ins.dest.key(), sp, ssrc):
                            changed = True
                    else:
                        matched = next(
                            (
                                c
                                for c in rec.calls
                                if c.line == ins.line and c.callee_name == ins.callee and c.returns_to == ins.dest.key()
                            ),
                            None,
                        )
                        if matched and matched.callee_fid and matched.callee_fid in records:
                            cr = records[matched.callee_fid]
                            rp: Set[int] = set()
                            rsrc: Set[str] = set(cr.source_to_return)
                            for aidx, arg in enumerate(ins.args):
                                if aidx in cr.param_to_return:
                                    vp, vs = get_deps(arg)
                                    rp.update(vp)
                                    rsrc.update(vs)
                            if merge_into(ins.dest.key(), rp, rsrc):
                                changed = True
                        else:
                            ap = set()
                            asrc = set()
                            for arg in ins.args:
                                vp, vs = get_deps(arg)
                                ap.update(vp)
                                asrc.update(vs)
                            if merge_into(ins.dest.key(), ap, asrc):
                                changed = True
                elif isinstance(ins, SinkOp) and ins.dest is not None:
                    ap = set()
                    asrc = set()
                    for arg in ins.args:
                        vp, vs = get_deps(arg)
                        ap.update(vp)
                        asrc.update(vs)
                    if merge_into(ins.dest.key(), ap, asrc):
                        changed = True
        if not changed:
            break

    call_idx = 0
    for bid in ordered_bids:
        for ins in fn.blocks[bid].instructions:
            if not isinstance(ins, CallOp):
                continue
            if ins.callee.startswith("getattr_") or ins.callee in IGNORED_SYNTHETIC_CALLEES:
                continue
            if call_idx < len(rec.calls):
                cs = rec.calls[call_idx]
                if cs.line == ins.line and cs.callee_name == ins.callee:
                    cs.arg_param_deps = [sorted(get_deps(a)[0]) for a in ins.args]
                    cs.arg_source_deps = [sorted(get_deps(a)[1]) for a in ins.args]
                    call_idx += 1


def _severity_and_level(kind: str) -> Tuple[str, str]:
    if kind in ("TAINT_MULTIHOP", "TAINT_REACHABLE", "BUFFER_OOB"):
        return "HIGH", "error"
    if kind == "DIV_BY_ZERO":
        return "HIGH", "error"
    if kind == "ASSERTION_VIOLATION":
        return "MEDIUM", "warning"
    return "LOW", "note"


def _build_markdown_report(result: Dict[str, Any]) -> str:
    stats = result["stats"]
    lines = [
        "## Báo cáo Phân tích Bảo mật Liên hàm & SARIF — HYPERION",
        "",
        f"- **Đường dẫn quét**: `{result['target_path']}`",
        f"- **Quy mô**: `{result['files_scanned']}` tệp | `{result['functions_indexed']}` hàm | "
        f"`{stats['nodes']}` nút đồ thị | `{stats['edges']}` cạnh gọi (`{stats['tainted_edges']}` cạnh taint)",
        f"- **Phát hiện**: `{stats['total_findings']}` cảnh báo "
        f"(`{stats['critical_findings']}` mức cao, `{stats['warning_findings']}` cảnh báo) | "
        f"`{stats['multi_hop_flows']}` luồng taint đa bước",
        "",
    ]
    findings = result["findings"]
    if not findings:
        lines.append("_Không phát hiện lỗ hổng hay luồng dữ liệu taint nguy hiểm trong phạm vi quét._")
        return "\n".join(lines)

    lines.append("| Rule | CWE | Mức | Vị trí | Số bước | Chuỗi gọi / Mô tả |")
    lines.append("| :--- | :---: | :---: | :--- | :---: | :--- |")
    for f in findings[:40]:
        chain_txt = " -> ".join(f["call_chain"]) if f["call_chain"] else f"{f['file']}:{f['function']}"
        lines.append(
            f"| `{f['rule_id']}` | `{f['cwe']}` | `{f['severity']}` | "
            f"`{f['file']}:{f['line']}` | {f['hops']} | `{chain_txt}` — {f['message']} |"
        )
    if len(findings) > 40:
        lines.append(f"\n_Hiển thị 40/{len(findings)} phát hiện đầu tiên._")
    return "\n".join(lines)


def _select_graph_nodes(
    all_nodes: List[Dict[str, Any]],
    edges: List[Dict[str, Any]],
    cap: int = MAX_GRAPH_NODES,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    if len(all_nodes) <= cap:
        return all_nodes, edges
    degree: Dict[str, int] = {}
    for e in edges:
        degree[e["from"]] = degree.get(e["from"], 0) + (3 if e["tainted"] else 1)
        degree[e["to"]] = degree.get(e["to"], 0) + (3 if e["tainted"] else 1)

    def priority(n: Dict[str, Any]) -> Tuple[int, int, int, int, str]:
        tainted_score = 1 if (n["tainted_params"] or n["tainted_return"] or n["has_sink"] or n["is_source"]) else 0
        bug_score = n["bug_count"]
        san_score = 1 if n["is_sanitizer"] else 0
        deg = degree.get(n["id"], 0)
        return (-tainted_score, -bug_score, -deg, -san_score, n["id"])

    chosen = sorted(all_nodes, key=priority)[:cap]
    keep_ids = {n["id"] for n in chosen}
    kept_edges = [e for e in edges if e["from"] in keep_ids and e["to"] in keep_ids]
    return chosen, kept_edges


def scan_project_security(
    target_path: str = ".",
    max_files: int = 60,
    include_tests: bool = False,
) -> Dict[str, Any]:
    """Quét tĩnh bảo mật liên hàm cho mã nguồn Python/TypeScript bằng SSA IR + DPLL(T) + Call-Graph Taint."""
    target = Path(target_path or ".").resolve()
    if not target.exists():
        msg = f"Không tìm thấy đường dẫn quét: {target}"
        return {
            "ok": False,
            "target_path": str(target),
            "files_scanned": 0,
            "functions_indexed": 0,
            "summary": msg,
            "stats": {
                "nodes": 0,
                "edges": 0,
                "tainted_edges": 0,
                "multi_hop_flows": 0,
                "critical_findings": 0,
                "warning_findings": 0,
                "total_findings": 0,
            },
            "call_graph": {"nodes": [], "edges": []},
            "summaries": {},
            "findings": [],
            "markdown_report": "",
            "errors": [msg],
        }

    root_dir, files, errors = _collect_source_files(target, max_files=max_files, include_tests=include_tests)
    records: Dict[str, _FunctionRecord] = {}
    by_file_name: Dict[Tuple[str, str], str] = {}
    by_file_short: Dict[Tuple[str, str], List[str]] = {}
    by_global_name: Dict[str, List[str]] = {}
    by_global_short: Dict[str, List[str]] = {}

    files_scanned = 0
    for fpath, rel_file in files:
        lang = _detect_lang(fpath)
        if lang is None:
            continue
        try:
            src = fpath.read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            errors.append(f"Không thể đọc tệp {rel_file}: {exc}")
            continue
        files_scanned += 1
        imports = _extract_imports(src, lang, rel_file)
        mod = _lift_source(src, lang, rel_file)
        if mod.parse_errors:
            errors.extend(f"{rel_file}: {e}" for e in mod.parse_errors[:3])

        for fn in mod.functions:
            cloned = fn.clone()
            try:
                optimize_function_ssa(cloned)
                cfg = compute_cfg_analysis(cloned)
                _ = run_abstract_interpretation(cloned, cfg)
                sym = run_symbolic_execution(cloned, max_paths=48)
            except Exception as exc:
                errors.append(f"Lỗi phân tích {rel_file}:{fn.name}: {exc}")
                continue

            base_fid = f"{rel_file}:{fn.name}"
            fid = base_fid if base_fid not in records else f"{base_fid}@{fn.line_start}"
            short_name = fn.name.split(".")[-1]
            cls_prefix = fn.name.rsplit(".", 1)[0] if "." in fn.name else ""
            heur_params = {
                idx for idx, p in enumerate(cloned.params) if _is_heuristic_tainted_param(p.name)
            }
            local_bugs = [
                cx.to_dict() for cx in sym.counterexamples if cx.kind in CRITICAL_BUG_KINDS
            ]
            rec = _FunctionRecord(
                fid=fid,
                name=fn.name,
                short_name=short_name,
                class_prefix=cls_prefix,
                rel_file=rel_file,
                language=lang,
                line_start=fn.line_start,
                fn=cloned,
                imports=imports,
                heuristic_tainted_params=heur_params,
                local_bugs=local_bugs,
                smt_queries=sym.smt_queries,
                paths_explored=sym.paths_explored,
            )
            records[fid] = rec
            by_file_name[(rel_file, fn.name)] = fid
            by_file_short.setdefault((rel_file, short_name), []).append(fid)
            by_global_name.setdefault(fn.name, []).append(fid)
            by_global_short.setdefault(short_name, []).append(fid)

    resolver_ctx = (by_file_name, by_file_short, by_global_name, by_global_short)
    fids = sorted(records.keys())

    # Pass 1: Initial per-function summary extraction & call site discovery
    for fid in fids:
        rec = records[fid]
        p2r, s2r, p2s, s2s, is_src, is_san, has_sink = _eval_function_taint(
            rec, records, resolver_ctx, record_calls=True
        )
        rec.param_to_return = p2r
        rec.source_to_return = s2r
        rec.param_to_sink = p2s
        rec.source_to_sink = s2s
        rec.is_source = is_src
        rec.is_sanitizer = is_san
        rec.has_sink = has_sink

    # Pass 2: Fixed-point inter-procedural taint propagation (bounded, cycle-safe)
    for _ in range(MAX_PROPAGATION_ITERS):
        changed = False
        for fid in fids:
            rec = records[fid]
            p2r, s2r, p2s, s2s, is_src, is_san, has_sink = _eval_function_taint(
                rec, records, resolver_ctx, record_calls=False
            )
            if p2r != rec.param_to_return:
                rec.param_to_return |= p2r
                changed = True
            if s2r != rec.source_to_return:
                rec.source_to_return |= s2r
                changed = True
            for k, val in p2s.items():
                cur = rec.param_to_sink.get(k)
                if cur is None or len(val[2]) < len(cur[2]):
                    rec.param_to_sink[k] = val
                    changed = True
            for k, val in s2s.items():
                cur = rec.source_to_sink.get(k)
                if cur is None or len(val[2]) < len(cur[2]):
                    rec.source_to_sink[k] = val
                    changed = True
            if is_src and not rec.is_source:
                rec.is_source = True
                changed = True
            if is_san and not rec.is_sanitizer:
                rec.is_sanitizer = True
                changed = True
            if has_sink and not rec.has_sink:
                rec.has_sink = True
                changed = True
        if not changed:
            break

    # Refresh call site arg deps using converged callee summaries
    for fid in fids:
        _refresh_call_site_deps(records[fid], records)

    # Propagate incoming tainted params forward along call graph (bounded, cycle-safe)
    for fid in fids:
        records[fid].incoming_tainted_params = set(records[fid].heuristic_tainted_params)

    for _ in range(MAX_PROPAGATION_ITERS):
        changed = False
        for fid in fids:
            rec = records[fid]
            for cs in rec.calls:
                if cs.callee_fid is None or cs.callee_fid not in records or cs.is_sanitizer:
                    continue
                callee_rec = records[cs.callee_fid]
                for arg_idx in range(len(cs.arg_param_deps)):
                    src_deps = cs.arg_source_deps[arg_idx] if arg_idx < len(cs.arg_source_deps) else []
                    p_deps = cs.arg_param_deps[arg_idx] if arg_idx < len(cs.arg_param_deps) else []
                    is_arg_tainted = bool(src_deps) or any(p in rec.incoming_tainted_params for p in p_deps)
                    if not is_arg_tainted:
                        continue
                    # Only propagate taint into callee if callee does not drop/sanitize that param
                    if arg_idx < len(callee_rec.fn.params):
                        reaches_sink = any(pk == arg_idx for pk, _ in callee_rec.param_to_sink)
                        flows_out = arg_idx in callee_rec.param_to_return
                        forwards_arg = any(
                            not c2.is_sanitizer and any(arg_idx in dps for dps in c2.arg_param_deps)
                            for c2 in callee_rec.calls
                        )
                        if reaches_sink or flows_out or forwards_arg:
                            if arg_idx not in callee_rec.incoming_tainted_params:
                                callee_rec.incoming_tainted_params.add(arg_idx)
                                changed = True
        if not changed:
            break

    # Build deduplicated call-graph edges
    edge_map: Dict[Tuple[str, str], Dict[str, Any]] = {}
    for fid in fids:
        rec = records[fid]
        for cs in rec.calls:
            if cs.callee_fid is None or cs.callee_fid not in records or cs.is_sanitizer:
                continue
            callee_rec = records[cs.callee_fid]
            param_flows: Set[str] = set()
            tainted_edge = False
            for arg_idx in range(len(cs.arg_param_deps)):
                p_deps = cs.arg_param_deps[arg_idx]
                s_deps = cs.arg_source_deps[arg_idx] if arg_idx < len(cs.arg_source_deps) else []
                reaches_sink = any(pk == arg_idx for pk, _ in callee_rec.param_to_sink)
                flows_out = arg_idx in callee_rec.param_to_return
                forwards_arg = any(
                    not c2.is_sanitizer and any(arg_idx in dps for dps in c2.arg_param_deps)
                    for c2 in callee_rec.calls
                )
                propagates = reaches_sink or flows_out or forwards_arg
                for p in p_deps:
                    param_flows.add(f"p{p}->p{arg_idx}")
                    if p in rec.incoming_tainted_params and propagates:
                        tainted_edge = True
                for s in s_deps:
                    param_flows.add(f"src:{s}->p{arg_idx}")
                    if propagates:
                        tainted_edge = True
            if callee_rec.source_to_sink and any(s for s in cs.arg_source_deps):
                tainted_edge = True

            ekey = (fid, cs.callee_fid)
            existing = edge_map.get(ekey)
            if existing is None:
                edge_map[ekey] = {
                    "from": fid,
                    "to": cs.callee_fid,
                    "line": cs.line,
                    "tainted": tainted_edge,
                    "param_flow": sorted(param_flows),
                }
            else:
                existing["tainted"] = bool(existing["tainted"] or tainted_edge)
                existing["param_flow"] = sorted(set(existing["param_flow"]) | param_flows)
                existing["line"] = min(existing["line"], cs.line)

    all_edges = sorted(edge_map.values(), key=lambda e: (not e["tainted"], e["from"], e["to"]))

    # Emit multi-hop taint findings & suppress subsumed shorter sub-chains
    raw_multihop: List[Dict[str, Any]] = []

    for fid in fids:
        rec = records[fid]
        # 1. Explicit taint source call -> sink across >= 2 hops
        for (src_name, skind), (sfid, sline, chain_fids) in sorted(rec.source_to_sink.items()):
            if len(chain_fids) < 2:
                continue
            # Prefer starting at the function that actually calls the source (skip upstream wrappers unless cyclic)
            if src_name not in rec.direct_sources and any(
                e["to"] == fid and e["tainted"] and e["from"] not in chain_fids for e in all_edges
            ):
                continue
            raw_multihop.append(
                {
                    "fid": fid,
                    "sink_fid": sfid,
                    "sink_line": sline,
                    "sink_kind": skind,
                    "origin": f"nguồn taint '{src_name}()'",
                    "chain_fids": list(chain_fids),
                    "is_explicit_source": src_name in rec.direct_sources,
                }
            )
        # 2. Tainted parameter -> sink across >= 2 hops
        for (p_idx, skind), (sfid, sline, chain_fids) in sorted(rec.param_to_sink.items()):
            if len(chain_fids) < 2:
                continue
            if p_idx not in rec.heuristic_tainted_params:
                continue
            # If an external caller (outside this chain) already passes tainted data into this exact param, keep maximal chain
            has_tainted_caller = any(
                e["to"] == fid
                and e["tainted"]
                and e["from"] not in chain_fids
                and any(f"->p{p_idx}" in pf for pf in e["param_flow"])
                for e in all_edges
            )
            if has_tainted_caller:
                continue
            p_name = rec.fn.params[p_idx].name if p_idx < len(rec.fn.params) else f"arg{p_idx}"
            raw_multihop.append(
                {
                    "fid": fid,
                    "sink_fid": sfid,
                    "sink_line": sline,
                    "sink_kind": skind,
                    "origin": f"tham số không tin cậy '{p_name}'",
                    "chain_fids": list(chain_fids),
                    "is_explicit_source": False,
                }
            )

    # Deduplicate & keep maximal chain per (sink_fid, sink_line, sink_kind)
    raw_multihop.sort(key=lambda item: (-len(item["chain_fids"]), not item["is_explicit_source"], item["fid"]))
    kept_multihop: List[Dict[str, Any]] = []
    covered_sinks: Set[Tuple[str, int]] = set()
    covered_chains: Set[Tuple[str, ...]] = set()
    for item in raw_multihop:
        ctuple = tuple(item["chain_fids"])
        # Skip if identical or strict suffix of an already kept chain ending at same sink
        is_suffix = any(
            len(existing) > len(ctuple) and existing[-len(ctuple):] == ctuple
            for existing in covered_chains
        )
        if ctuple in covered_chains or is_suffix:
            continue
        covered_chains.add(ctuple)
        covered_sinks.add((item["sink_fid"], item["sink_line"]))
        kept_multihop.append(item)

    findings: List[Dict[str, Any]] = []
    seen_finding_keys: Set[Tuple[str, str, int, Tuple[str, ...]]] = set()
    bug_count_by_fid: Dict[str, int] = {fid: 0 for fid in fids}

    for mh in kept_multihop:
        entry_rec = records[mh["fid"]]
        sink_rec = records[mh["sink_fid"]]
        kind = "TAINT_MULTIHOP"
        rule_id = RULE_MAP[kind]
        sev, lvl = _severity_and_level(kind)
        cwe = CWE_MAP[kind]
        chain = list(mh["chain_fids"])
        fkey = (rule_id, entry_rec.rel_file, entry_rec.line_start, tuple(chain))
        if fkey in seen_finding_keys:
            continue
        seen_finding_keys.add(fkey)
        msg = (
            f"Luồng taint đa bước ({len(chain)} bước) từ {mh['origin']} "
            f"đi tới sink '{mh['sink_kind']}' tại {sink_rec.rel_file}:{sink_rec.name} (dòng {mh['sink_line']})."
        )
        findings.append(
            {
                "id": f"HYP-{len(findings) + 1:04d}",
                "rule_id": rule_id,
                "cwe": cwe,
                "kind": kind,
                "severity": sev,
                "sarif_level": lvl,
                "file": entry_rec.rel_file,
                "function": entry_rec.name,
                "line": entry_rec.line_start,
                "message": msg,
                "call_chain": chain,
                "hops": len(chain),
                "inputs": {},
            }
        )
        bug_count_by_fid[entry_rec.fid] = bug_count_by_fid.get(entry_rec.fid, 0) + 1

    # Add intra-procedural symbolic counterexample findings (deduplicated, suppressing covered single-hop sinks)
    for fid in fids:
        rec = records[fid]
        for bug in rec.local_bugs:
            kind = str(bug.get("kind", ""))
            line_no = int(bug.get("line", rec.line_start) or rec.line_start)
            if kind == "TAINT_REACHABLE" and (fid, line_no) in covered_sinks:
                continue
            rule_id = RULE_MAP.get(kind, "HYP-GENERIC")
            cwe = CWE_MAP.get(kind, "CWE-703")
            sev, lvl = _severity_and_level(kind)
            chain = [fid]
            fkey = (rule_id, rec.rel_file, line_no, tuple(chain))
            if fkey in seen_finding_keys:
                continue
            seen_finding_keys.add(fkey)
            desc = str(bug.get("description") or f"Phát hiện {kind} tại {rec.name}")
            findings.append(
                {
                    "id": f"HYP-{len(findings) + 1:04d}",
                    "rule_id": rule_id,
                    "cwe": cwe,
                    "kind": kind,
                    "severity": sev,
                    "sarif_level": lvl,
                    "file": rec.rel_file,
                    "function": rec.name,
                    "line": line_no,
                    "message": desc,
                    "call_chain": chain,
                    "hops": 1,
                    "inputs": dict(bug.get("inputs") or {}),
                }
            )
            bug_count_by_fid[fid] = bug_count_by_fid.get(fid, 0) + 1

    # Sort findings: multi-hop taint first, then error before warning, then path/line
    findings.sort(
        key=lambda f: (
            0 if f["kind"] == "TAINT_MULTIHOP" else 1,
            0 if f["sarif_level"] == "error" else 1,
            -f["hops"],
            f["file"],
            f["line"],
        )
    )
    for idx, f in enumerate(findings, start=1):
        f["id"] = f"HYP-{idx:04d}"

    # Build summaries & graph nodes
    summaries: Dict[str, Dict[str, Any]] = {}
    all_nodes: List[Dict[str, Any]] = []
    for fid in fids:
        rec = records[fid]
        p2s_list = [
            {
                "param_idx": p_idx,
                "sink": skind,
                "line": sline,
                "chain": list(chain),
            }
            for (p_idx, skind), (_, sline, chain) in sorted(rec.param_to_sink.items())
        ]
        s2s_list = [
            {
                "source": src_name,
                "sink": skind,
                "line": sline,
                "chain": list(chain),
            }
            for (src_name, skind), (_, sline, chain) in sorted(rec.source_to_sink.items())
        ]
        calls_list = [
            {
                "callee_name": cs.callee_name,
                "callee_id": cs.callee_fid,
                "line": cs.line,
                "arg_param_deps": cs.arg_param_deps,
                "returns_to": cs.returns_to,
            }
            for cs in rec.calls
        ]
        summaries[fid] = {
            "id": fid,
            "name": rec.name,
            "file": rec.rel_file,
            "language": rec.language,
            "line": rec.line_start,
            "is_source": rec.is_source,
            "is_sanitizer": rec.is_sanitizer,
            "has_sink": rec.has_sink,
            "param_to_return": sorted(rec.param_to_return),
            "source_to_return": sorted(rec.source_to_return),
            "param_to_sink": p2s_list,
            "source_to_sink": s2s_list,
            "calls": calls_list,
            "smt_queries": rec.smt_queries,
            "paths_explored": rec.paths_explored,
        }
        all_nodes.append(
            {
                "id": fid,
                "name": rec.name,
                "file": rec.rel_file,
                "language": rec.language,
                "line": rec.line_start,
                "is_source": rec.is_source,
                "is_sanitizer": rec.is_sanitizer,
                "has_sink": rec.has_sink,
                "tainted_params": sorted(rec.incoming_tainted_params),
                "tainted_return": bool(rec.source_to_return) or bool(rec.param_to_return & rec.incoming_tainted_params),
                "bug_count": bug_count_by_fid.get(fid, 0),
            }
        )

    graph_nodes, graph_edges = _select_graph_nodes(all_nodes, all_edges, cap=MAX_GRAPH_NODES)
    tainted_edges_count = sum(1 for e in all_edges if e["tainted"])
    multi_hop_count = sum(1 for f in findings if f["kind"] == "TAINT_MULTIHOP")
    critical_count = sum(1 for f in findings if f["sarif_level"] == "error")
    warning_count = sum(1 for f in findings if f["sarif_level"] == "warning")

    stats = {
        "nodes": len(all_nodes),
        "edges": len(all_edges),
        "tainted_edges": tainted_edges_count,
        "multi_hop_flows": multi_hop_count,
        "critical_findings": critical_count,
        "warning_findings": warning_count,
        "total_findings": len(findings),
    }

    summary = (
        f"Đã quét {files_scanned} tệp ({len(all_nodes)} hàm, {len(all_edges)} cạnh gọi, "
        f"{tainted_edges_count} cạnh taint). Phát hiện {len(findings)} vấn đề "
        f"({critical_count} mức cao, {warning_count} cảnh báo, {multi_hop_count} luồng taint đa bước)."
    )

    result: Dict[str, Any] = {
        "ok": True,
        "target_path": str(root_dir if target.is_dir() else target),
        "files_scanned": files_scanned,
        "functions_indexed": len(all_nodes),
        "summary": summary,
        "stats": stats,
        "call_graph": {
            "nodes": graph_nodes,
            "edges": graph_edges,
        },
        "summaries": summaries,
        "findings": findings,
        "errors": errors,
    }
    result["markdown_report"] = _build_markdown_report(result)
    return result
