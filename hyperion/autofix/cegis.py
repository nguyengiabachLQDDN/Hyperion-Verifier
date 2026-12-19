"""CEGIS (Counterexample-Guided Inductive Synthesis) Verified Auto-Patch Engine.

Supports Python and TypeScript/JavaScript functions lifted into HYPERION's Unified SSA IR.
Zero external dependencies; verifies every candidate patch by re-running SSA optimization,
abstract interpretation, DPLL(T) symbolic execution, and IRInterpreter equivalence checks.
"""

import ast
from collections import Counter
import difflib
import re
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.frontends.python_lifter import SANITIZERS as PY_SANITIZERS
from hyperion.frontends.python_lifter import SECURITY_SINKS as PY_SINKS
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import TS_SANITIZERS, TS_SECURITY_SINKS, parse_ts_dsl_source
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import ArrayLoadOp, ArrayStoreOp, IRFunction, IRModule, SSAVar
from hyperion.mutation.engine import IRInterpreter
from hyperion.symbolic.engine import run_symbolic_execution

CRITICAL_BUG_KINDS = frozenset(
    ("DIV_BY_ZERO", "BUFFER_OOB", "TAINT_REACHABLE", "ASSERTION_VIOLATION")
)

_SEVERITY_RANK = {
    "CRITICAL": 0,
    "HIGH": 1,
    "MEDIUM": 2,
    "LOW": 3,
}

_SIMPLE_IDENT_RE = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]*$")
_SIMPLE_DOT_RE = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$.]*$")
_TS_LITERAL_RE = re.compile(
    r"^(?:-?(?:\d+(?:\.\d+)?|0x[0-9a-fA-F_]+)|\"(?:\\.|[^\"\\])*\"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`|true|false|null|undefined)$"
)
_TS_SINGLE_LINE_IF_RE = re.compile(r"^(\s*)(if\s*\((.+)\))\s+([^{\s].*)$")
_TS_ELSE_IF_RE = re.compile(r"^(\s*\}\s*)else\s+if\s*\(")
_PY_ELIF_RE = re.compile(r"^(\s*)elif\s+(.+):(\s*.*)$")
_PY_SIMPLE_IF_RE = re.compile(r"^(\s*)if\s+(.+?):(\s+\S.*)$")

_NON_SUBSCRIPT_PREV = frozenset(
    ("=", ",", "(", "[", "{", ":", ";", "?", "!", "+", "-", "*", "/", "%", "&", "|", "^", "<", ">", "return", "case", "throw")
)


def _normalize_language(language: str) -> str:
    low = (language or "python").strip().lower()
    if low in ("typescript", "ts", "js", "javascript", "tsx", "jsx"):
        return "typescript"
    return "python"


def _lift_source(code: str, lang: str, filename: str) -> IRModule:
    if lang == "typescript":
        return parse_ts_dsl_source(code, module_name="autofix_target", source_file=filename)
    return lift_python_source(code, module_name="autofix_target", source_file=filename)


def _select_function(mod: IRModule, fn_name: Optional[str]) -> Optional[IRFunction]:
    if not mod.functions:
        return None
    if fn_name:
        for fn in mod.functions:
            if fn.name == fn_name:
                return fn
        return None
    return mod.functions[0]


def _analyze_function(
    code: str,
    lang: str,
    fn_name: Optional[str],
    max_paths: int,
) -> Tuple[Optional[IRModule], Optional[IRFunction], List[Dict[str, Any]], int, List[Dict[str, int]]]:
    """Lift, optimize, abstract-interpret, and symbolically execute target function."""
    filename = "target.ts" if lang == "typescript" else "target.py"
    mod = _lift_source(code, lang, filename)
    if mod.parse_errors and not mod.functions:
        return mod, None, [], 0, []

    fn = _select_function(mod, fn_name)
    if fn is None:
        return mod, None, [], 0, []

    optimize_function_ssa(fn)
    cfg = compute_cfg_analysis(fn)
    ai = run_abstract_interpretation(fn, cfg)
    sym = run_symbolic_execution(fn, max_paths=max_paths, intervals=ai.intervals)

    bugs: List[Dict[str, Any]] = []
    seen: Set[Tuple[str, int]] = set()
    for ce in sym.counterexamples:
        if ce.kind not in CRITICAL_BUG_KINDS:
            continue
        key = (ce.kind, int(ce.line))
        if key in seen:
            continue
        seen.add(key)
        bugs.append(
            {
                "kind": ce.kind,
                "severity": ce.severity,
                "function": ce.function,
                "line": int(ce.line),
                "block_id": int(ce.block_id),
                "description": ce.description,
                "inputs": dict(ce.inputs),
            }
        )

    bugs.sort(key=lambda b: (_SEVERITY_RANK.get(b["severity"], 9), b["line"], b["kind"]))
    vectors = [dict(v) for v in sym.synthesized_test_vectors]
    return mod, fn, bugs, int(sym.smt_queries), vectors


def _values_equal(a: Any, b: Any) -> bool:
    if isinstance(a, bool) or isinstance(b, bool):
        return bool(a) == bool(b) and type(a) is type(b)
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(float(a) - float(b)) <= 1e-9
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return False
        return all(_values_equal(x, y) for x, y in zip(a, b))
    return a == b


def _collect_safe_baseline_cases(
    fn: IRFunction,
    sym_vectors: List[Dict[str, int]],
    bugs: List[Dict[str, Any]],
    max_cases: int = 24,
) -> List[Tuple[Dict[str, int], Any]]:
    """Capture baseline safe concrete inputs where original IRInterpreter returns status == OK."""
    param_names = [p.name for p in fn.params]
    candidate_vecs: List[Dict[str, int]] = []
    seen: Set[Tuple[Tuple[str, int], ...]] = set()

    def push(raw: Dict[str, int]) -> None:
        vec = {p: int(raw.get(p, 0)) for p in param_names}
        key = tuple(sorted(vec.items()))
        if key not in seen:
            seen.add(key)
            candidate_vecs.append(vec)

    if not param_names:
        push({})
    else:
        for sv in sym_vectors:
            push(sv)
        for val in (1, 2, 3, 5, 10, 0, -1, 4, 7):
            push({p: val for p in param_names})
        if len(param_names) >= 2:
            combos = [
                (10, 2),
                (6, 3),
                (8, 2),
                (4, 1),
                (1, 2),
                (2, 1),
                (3, 2),
                (0, 1),
                (1, 0),
                (5, 3),
                (2, 3),
            ]
            for idx, (v0, v1) in enumerate(combos):
                vec = {p: (v0 if i == 0 else (v1 if i == 1 else (1 + (idx + i) % 3))) for i, p in enumerate(param_names)}
                push(vec)
        # Perturb around counterexample inputs to find nearby valid inputs
        for bug in bugs:
            ce_in = bug.get("inputs") or {}
            if not ce_in:
                continue
            for p in param_names:
                base_v = int(ce_in.get(p, 0))
                for delta in (1, 2, -1, 5):
                    alt = dict(ce_in)
                    alt[p] = base_v + delta
                    push(alt)
            push({p: (int(ce_in.get(p, 0)) + 1 if int(ce_in.get(p, 0)) == 0 else int(ce_in.get(p, 0))) for p in param_names})

    vm = IRInterpreter(gas_limit=4000)
    safe_cases: List[Tuple[Dict[str, int], Any]] = []
    for vec in candidate_vecs:
        out = vm.execute(fn, vec)
        if out.status == "OK":
            safe_cases.append((vec, out.return_value))
            if len(safe_cases) >= max_cases:
                break
    return safe_cases


def _check_safe_cases(
    fn: IRFunction, safe_cases: List[Tuple[Dict[str, int], Any]]
) -> int:
    vm = IRInterpreter(gas_limit=4000)
    preserved = 0
    for vec, expected in safe_cases:
        out = vm.execute(fn, vec)
        if out.status == "OK" and _values_equal(out.return_value, expected):
            preserved += 1
    return preserved


def _find_known_array_length(fn: Optional[IRFunction], line: int, arr_name: str) -> Optional[int]:
    if fn is None:
        return None
    for blk in fn.blocks.values():
        for ins in blk.instructions:
            if isinstance(ins, (ArrayLoadOp, ArrayStoreOp)) and ins.line == line:
                if ins.known_length is not None:
                    if not arr_name or (isinstance(ins.array, SSAVar) and ins.array.name == arr_name):
                        return int(ins.known_length)
    short = arr_name.split(".")[-1]
    if arr_name in fn.array_lengths:
        return int(fn.array_lengths[arr_name])
    if short in fn.array_lengths:
        return int(fn.array_lengths[short])
    return None


def _parenthesize(expr: str) -> str:
    s = expr.strip()
    if not s:
        return s
    if _SIMPLE_DOT_RE.match(s):
        return s
    if s.isdigit():
        return s
    if s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    balanced = False
                    break
        if balanced:
            return s
    return f"({s})"


def _build_unified_diff(orig_code: str, patched_code: str, lang: str) -> str:
    filename = "target.ts" if lang == "typescript" else "target.py"
    lines_a = orig_code.splitlines(keepends=False)
    lines_b = patched_code.splitlines(keepends=False)
    diff = list(
        difflib.unified_diff(
            lines_a,
            lines_b,
            fromfile=f"a/{filename}",
            tofile=f"b/{filename}",
            lineterm="",
        )
    )
    return "\n".join(diff)


def _diff_churn(unified_diff: str) -> int:
    count = 0
    for line in unified_diff.splitlines():
        if line.startswith(("+++", "---", "@@")):
            continue
        if line.startswith(("+", "-")):
            count += 1
    return count


def _line_offset_at(text: str, line_1: int, col_0: int) -> int:
    lines = text.splitlines(keepends=True)
    if line_1 <= 1:
        return col_0
    return sum(len(l) for l in lines[: line_1 - 1]) + col_0


def _apply_span_replacements(code: str, reps: List[Tuple[int, int, str]]) -> str:
    out = code
    for start, end, repl in sorted(reps, key=lambda item: (item[0], item[1]), reverse=True):
        out = out[:start] + repl + out[end:]
    return out


# ---------------------------------------------------------------------------
# Python AST patch candidate generators
# ---------------------------------------------------------------------------


def _py_find_target_fn_node(tree: ast.AST, fn_name: Optional[str]) -> Optional[ast.AST]:
    if not isinstance(tree, ast.Module):
        return None
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not fn_name or node.name == fn_name:
                return node
        elif isinstance(node, ast.ClassDef):
            for sub in node.body:
                if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    full = f"{node.name}.{sub.name}"
                    if not fn_name or full == fn_name or sub.name == fn_name:
                        return sub
    return None


def _py_find_enclosing_stmt(
    fn_node: ast.AST, target_node: ast.AST
) -> Tuple[Optional[ast.stmt], Optional[ast.AST]]:
    """Return (enclosing_stmt, parent_node) for an AST expression/stmt inside fn_node."""
    parent_map: Dict[ast.AST, ast.AST] = {}
    for parent in ast.walk(fn_node):
        for child in ast.iter_child_nodes(parent):
            parent_map[child] = parent

    cur: Optional[ast.AST] = target_node
    while cur is not None:
        if isinstance(cur, ast.stmt):
            return cur, parent_map.get(cur)
        cur = parent_map.get(cur)
    return None, None


def _py_extract_source_span(code: str, node: ast.AST) -> str:
    seg = ast.get_source_segment(code, node)
    if seg is not None:
        return seg.strip()
    return ast.unparse(node).strip()


def _py_detect_indent_unit(lines: List[str], base_indent: str) -> str:
    base_len = len(base_indent)
    best = 4
    for ln in lines:
        stripped = ln.lstrip(" \t")
        if not stripped or stripped.startswith("#"):
            continue
        ws = ln[: len(ln) - len(stripped)]
        if len(ws) > base_len and ws.startswith(base_indent):
            diff = len(ws) - base_len
            if 1 <= diff < best:
                best = diff
    return "\t" if ("\t" in base_indent and not " " in base_indent) else " " * best


def _py_insert_guard_before_stmt(
    code: str,
    stmt: ast.stmt,
    parent: Optional[ast.AST],
    guard_cond: str,
    return_expr: str = "0",
) -> Optional[str]:
    """Insert `if <guard_cond>: return <return_expr>` cleanly before stmt."""
    lines = code.splitlines()
    ln_idx = getattr(stmt, "lineno", 1) - 1
    if ln_idx < 0 or ln_idx >= len(lines):
        return None
    raw_line = lines[ln_idx]
    indent = raw_line[: len(raw_line) - len(raw_line.lstrip(" \t"))]
    step = _py_detect_indent_unit(lines, indent)

    # Case 1: statement is an `elif` branch header (guard belongs inside `else:`)
    elif_m = _PY_ELIF_RE.match(raw_line)
    if elif_m and isinstance(stmt, ast.If) and isinstance(parent, ast.If) and stmt in parent.orelse:
        end_ln_idx = getattr(stmt, "end_lineno", stmt.lineno) - 1
        end_ln_idx = max(ln_idx, min(end_ln_idx, len(lines) - 1))
        rewritten = [
            f"{indent}else:",
            f"{indent}{step}if {guard_cond}:",
            f"{indent}{step}{step}return {return_expr}",
            f"{indent}{step}if {elif_m.group(2)}:{elif_m.group(3)}",
        ]
        for k in range(ln_idx + 1, end_ln_idx + 1):
            rewritten.append(f"{step}{lines[k]}" if lines[k].strip() else lines[k])
        new_lines = lines[:ln_idx] + rewritten + lines[end_ln_idx + 1 :]
        return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")

    # Case 2: single-line `if cond: body` where stmt itself is that body
    if isinstance(parent, ast.If) and getattr(parent, "lineno", -1) == getattr(stmt, "lineno", -2):
        simple_m = _PY_SIMPLE_IF_RE.match(raw_line)
        if simple_m and stmt in parent.body:
            p_indent = simple_m.group(1)
            cond_txt = simple_m.group(2)
            body_txt = simple_m.group(3).strip()
            rewritten = [
                f"{p_indent}if {cond_txt}:",
                f"{p_indent}{step}if {guard_cond}:",
                f"{p_indent}{step}{step}return {return_expr}",
                f"{p_indent}{step}{body_txt}",
            ]
            new_lines = lines[:ln_idx] + rewritten + lines[ln_idx + 1 :]
            return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")

    guard_lines = [
        f"{indent}if {guard_cond}:",
        f"{indent}{step}return {return_expr}",
    ]
    new_lines = lines[:ln_idx] + guard_lines + lines[ln_idx:]
    return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")


def _py_wrap_stmt_safe_branch(
    code: str,
    stmt: ast.stmt,
    parent: Optional[ast.AST],
    safe_cond: str,
    default_expr: str = "0",
) -> Optional[str]:
    """Rewrite return/assign/augassign statement with `if <safe_cond>:` default branch."""
    if isinstance(parent, ast.If) and getattr(parent, "lineno", -1) == getattr(stmt, "lineno", -2):
        return None
    lines = code.splitlines()
    ln_idx = getattr(stmt, "lineno", 1) - 1
    end_idx = getattr(stmt, "end_lineno", stmt.lineno) - 1
    if ln_idx < 0 or end_idx >= len(lines) or ln_idx > end_idx:
        return None
    raw_first = lines[ln_idx]
    indent = raw_first[: len(raw_first) - len(raw_first.lstrip(" \t"))]
    step = _py_detect_indent_unit(lines, indent)
    stmt_lines = lines[ln_idx : end_idx + 1]
    indented_stmt = [f"{step}{ln}" if ln.strip() else ln for ln in stmt_lines]

    if isinstance(stmt, ast.Return):
        repl = [f"{indent}if {safe_cond}:"] + indented_stmt + [f"{indent}return {default_expr}"]
    elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        tgt_name = stmt.targets[0].id
        repl = [f"{indent}{tgt_name} = {default_expr}", f"{indent}if {safe_cond}:"] + indented_stmt
    elif isinstance(stmt, (ast.Assign, ast.AugAssign, ast.Expr)):
        repl = [f"{indent}if {safe_cond}:"] + indented_stmt
    else:
        return None

    new_lines = lines[:ln_idx] + repl + lines[end_idx + 1 :]
    return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")


def _py_replace_stmt_lines(code: str, stmt: ast.stmt, new_stmt_lines: List[str]) -> Optional[str]:
    lines = code.splitlines()
    ln_idx = getattr(stmt, "lineno", 1) - 1
    end_idx = getattr(stmt, "end_lineno", stmt.lineno) - 1
    if ln_idx < 0 or end_idx >= len(lines) or ln_idx > end_idx:
        return None
    new_lines = lines[:ln_idx] + new_stmt_lines + lines[end_idx + 1 :]
    return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")


def _py_generate_candidates(
    code: str,
    fn_name: Optional[str],
    ir_fn: Optional[IRFunction],
    bug: Dict[str, Any],
) -> List[Tuple[str, str, str]]:
    """Return list of (strategy, title_vi, patched_code) candidates for a single Python bug."""
    candidates: List[Tuple[str, str, str]] = []
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return candidates
    fn_node = _py_find_target_fn_node(tree, fn_name)
    if fn_node is None:
        return candidates

    kind = bug["kind"]
    target_line = int(bug["line"])

    if kind == "DIV_BY_ZERO":
        div_nodes: List[ast.AST] = []
        denoms: List[str] = []
        seen_d: Set[str] = set()
        for node in ast.walk(fn_node):
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
                if getattr(node, "lineno", -1) == target_line:
                    d_src = _py_extract_source_span(code, node.right)
                    div_nodes.append(node)
                    if d_src and d_src not in seen_d:
                        seen_d.add(d_src)
                        denoms.append(d_src)
            elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
                if getattr(node, "lineno", -1) == target_line:
                    d_src = _py_extract_source_span(code, node.value)
                    div_nodes.append(node)
                    if d_src and d_src not in seen_d:
                        seen_d.add(d_src)
                        denoms.append(d_src)

        if not div_nodes or not denoms:
            return candidates
        stmt, parent = _py_find_enclosing_stmt(fn_node, div_nodes[0])
        if stmt is None:
            return candidates
        zero_cond = " or ".join(f"{_parenthesize(d)} == 0" for d in denoms)
        nonzero_cond = " and ".join(f"{_parenthesize(d)} != 0" for d in denoms)

        p1 = _py_insert_guard_before_stmt(code, stmt, parent, zero_cond, "0")
        if p1 and p1 != code:
            candidates.append(
                (
                    "early_return_guard",
                    f"Chèn kiểm tra sớm số chia khác 0 tại dòng {target_line}",
                    p1,
                )
            )
        p2 = _py_wrap_stmt_safe_branch(code, stmt, parent, nonzero_cond, "0")
        if p2 and p2 != code:
            candidates.append(
                (
                    "safe_default_branch",
                    f"Bọc nhánh an toàn giá trị mặc định 0 cho phép chia tại dòng {target_line}",
                    p2,
                )
            )

    elif kind == "BUFFER_OOB":
        sub_nodes: List[ast.Subscript] = []
        for node in ast.walk(fn_node):
            if isinstance(node, ast.Subscript) and getattr(node, "lineno", -1) == target_line:
                if not isinstance(node.slice, ast.Slice):
                    sub_nodes.append(node)
        if not sub_nodes:
            return candidates
        stmt, parent = _py_find_enclosing_stmt(fn_node, sub_nodes[0])
        if stmt is None:
            return candidates

        oob_parts: List[str] = []
        inbounds_parts: List[str] = []
        seen_pairs: Set[Tuple[str, str]] = set()
        for sub in sub_nodes:
            arr_src = _py_extract_source_span(code, sub.value)
            idx_src = _py_extract_source_span(code, sub.slice)
            if not arr_src or not idx_src:
                continue
            key = (arr_src, idx_src)
            if key in seen_pairs:
                continue
            seen_pairs.add(key)
            known_len: Optional[int] = None
            if isinstance(sub.value, ast.List):
                known_len = len(sub.value.elts)
            else:
                known_len = _find_known_array_length(ir_fn, target_line, arr_src)
            bound_expr = str(known_len) if known_len is not None else f"len({arr_src})"
            idx_p = _parenthesize(idx_src)
            oob_parts.append(f"{idx_p} < 0 or {idx_p} >= {bound_expr}")
            inbounds_parts.append(f"{idx_p} >= 0 and {idx_p} < {bound_expr}")

        if not oob_parts:
            return candidates
        oob_cond = " or ".join(oob_parts)
        safe_cond = " and ".join(inbounds_parts)

        p1 = _py_insert_guard_before_stmt(code, stmt, parent, oob_cond, "0")
        if p1 and p1 != code:
            candidates.append(
                (
                    "early_return_guard",
                    f"Chèn kiểm tra biên mảng trước khi truy cập tại dòng {target_line}",
                    p1,
                )
            )
        p2 = _py_wrap_stmt_safe_branch(code, stmt, parent, safe_cond, "0")
        if p2 and p2 != code:
            candidates.append(
                (
                    "safe_default_branch",
                    f"Bọc kiểm tra chỉ số mảng hợp lệ tại dòng {target_line}",
                    p2,
                )
            )

    elif kind == "TAINT_REACHABLE":
        sink_calls: List[ast.Call] = []
        for node in ast.walk(fn_node):
            if isinstance(node, ast.Call) and getattr(node, "lineno", -1) == target_line:
                cname = (
                    node.func.id
                    if isinstance(node.func, ast.Name)
                    else (node.func.attr if isinstance(node.func, ast.Attribute) else "")
                )
                if cname in PY_SINKS:
                    sink_calls.append(node)
        if not sink_calls:
            return candidates

        # Strategy 1: sanitize(...) inline wrapper on non-literal, non-sanitized args
        for sanitizer_fn, strat, title in (
            ("sanitize", "sanitize_sink_arg", f"Làm sạch đối số sink bằng sanitize() tại dòng {target_line}"),
            ("escape", "escape_sink_arg", f"Thoát dữ liệu đối số sink bằng escape() tại dòng {target_line}"),
        ):
            reps: List[Tuple[int, int, str]] = []
            for call in sink_calls:
                for arg in call.args:
                    if isinstance(arg, ast.Constant):
                        continue
                    if isinstance(arg, ast.Call):
                        acname = (
                            arg.func.id
                            if isinstance(arg.func, ast.Name)
                            else (arg.func.attr if isinstance(arg.func, ast.Attribute) else "")
                        )
                        if acname in PY_SANITIZERS:
                            continue
                    end_ln = getattr(arg, "end_lineno", None)
                    end_col = getattr(arg, "end_col_offset", None)
                    if end_ln is None or end_col is None:
                        continue
                    s_off = _line_offset_at(code, arg.lineno, arg.col_offset)
                    e_off = _line_offset_at(code, end_ln, end_col)
                    arg_txt = code[s_off:e_off]
                    reps.append((s_off, e_off, f"{sanitizer_fn}({arg_txt})"))
            if reps:
                patched = _apply_span_replacements(code, reps)
                if patched != code:
                    candidates.append((strat, title, patched))

        # Strategy 3: local variable sanitization assignment before sink statement
        stmt, parent = _py_find_enclosing_stmt(fn_node, sink_calls[0])
        if stmt is not None and not isinstance(parent, ast.If):
            var_names: List[str] = []
            for call in sink_calls:
                for arg in call.args:
                    if isinstance(arg, ast.Name) and arg.id not in var_names:
                        var_names.append(arg.id)
            if var_names:
                lines = code.splitlines()
                ln_idx = getattr(stmt, "lineno", 1) - 1
                if 0 <= ln_idx < len(lines):
                    indent = lines[ln_idx][: len(lines[ln_idx]) - len(lines[ln_idx].lstrip(" \t"))]
                    assign_lines = [f"{indent}{vn} = sanitize({vn})" for vn in var_names]
                    p3 = "\n".join(lines[:ln_idx] + assign_lines + lines[ln_idx:]) + (
                        "\n" if code.endswith("\n") else ""
                    )
                    if p3 != code:
                        candidates.append(
                            (
                                "sanitize_binding",
                                f"Gán sanitize() cho biến đầu vào trước sink tại dòng {target_line}",
                                p3,
                            )
                        )

    elif kind == "ASSERTION_VIOLATION":
        assert_stmt: Optional[ast.Assert] = None
        for node in ast.walk(fn_node):
            if isinstance(node, ast.Assert) and getattr(node, "lineno", -1) == target_line:
                assert_stmt = node
                break
        if assert_stmt is None:
            return candidates
        _, parent = _py_find_enclosing_stmt(fn_node, assert_stmt)
        cond_src = _py_extract_source_span(code, assert_stmt.test)
        if not cond_src:
            return candidates
        neg_cond = f"not {_parenthesize(cond_src)}" if not _SIMPLE_IDENT_RE.match(cond_src) else f"not {cond_src}"

        p1 = _py_insert_guard_before_stmt(code, assert_stmt, parent, neg_cond, "0")
        if p1 and p1 != code:
            candidates.append(
                (
                    "assert_precondition_guard",
                    f"Chèn điều kiện tiền đề trước assert tại dòng {target_line}",
                    p1,
                )
            )
        lines = code.splitlines()
        ln_idx = getattr(assert_stmt, "lineno", 1) - 1
        if 0 <= ln_idx < len(lines):
            indent = lines[ln_idx][: len(lines[ln_idx]) - len(lines[ln_idx].lstrip(" \t"))]
            step = _py_detect_indent_unit(lines, indent)
            p2 = _py_replace_stmt_lines(
                code,
                assert_stmt,
                [f"{indent}if {neg_cond}:", f"{indent}{step}return 0"],
            )
            if p2 and p2 != code:
                candidates.append(
                    (
                        "assert_replace_guard",
                        f"Thay thế assert bằng trả về an toàn tại dòng {target_line}",
                        p2,
                    )
                )

    return candidates


# ---------------------------------------------------------------------------
# TypeScript / JavaScript surgical scanner and patch candidate generators
# ---------------------------------------------------------------------------


def _ts_strip_comments_and_strings(line: str) -> List[Tuple[str, str, int, int]]:
    """Lightweight single-line scanner returning (kind, text, start_col, end_col) excluding comments."""
    toks: List[Tuple[str, str, int, int]] = []
    n = len(line)
    i = 0
    multi = ("===", "!==", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=", "=>", "++", "--")
    while i < n:
        ch = line[i]
        if ch in " \t\r":
            i += 1
            continue
        if ch == "/" and i + 1 < n and line[i + 1] == "/":
            break
        if ch == "/" and i + 1 < n and line[i + 1] == "*":
            end_c = line.find("*/", i + 2)
            if end_c == -1:
                break
            i = end_c + 2
            continue
        if ch in ('"', "'", "`"):
            q = ch
            st = i
            i += 1
            while i < n and line[i] != q:
                if line[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                i += 1
            i = min(n, i + 1)
            toks.append(("STRING", line[st:i], st, i))
            continue
        if ch.isdigit():
            st = i
            if line[i : i + 2].lower() == "0x":
                i += 2
                while i < n and (line[i].isdigit() or line[i].lower() in "abcdef_"):
                    i += 1
            else:
                while i < n and (line[i].isdigit() or line[i] in "._"):
                    i += 1
            toks.append(("NUMBER", line[st:i], st, i))
            continue
        if ch.isalpha() or ch in ("_", "$"):
            st = i
            while i < n and (line[i].isalnum() or line[i] in ("_", "$")):
                i += 1
            toks.append(("IDENT", line[st:i], st, i))
            continue
        matched = False
        for mop in multi:
            if line.startswith(mop, i):
                toks.append(("OP", mop, i, i + len(mop)))
                i += len(mop)
                matched = True
                break
        if matched:
            continue
        if ch in "+-*/%<>!&|^~=":
            toks.append(("OP", ch, i, i + 1))
            i += 1
            continue
        if ch in "(){}[];,.:?":
            toks.append(("PUNCT", ch, i, i + 1))
            i += 1
            continue
        i += 1
    return toks


def _ts_matching_close(toks: Sequence[Tuple[str, str, int, int]], open_idx: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    for idx in range(open_idx, len(toks)):
        v = toks[idx][1]
        if v == open_ch:
            depth += 1
        elif v == close_ch:
            depth -= 1
            if depth == 0:
                return idx
    return -1


def _ts_extract_divisors(line: str) -> List[str]:
    toks = _ts_strip_comments_and_strings(line)
    denoms: List[str] = []
    seen: Set[str] = set()
    for i, (kind, val, _, _) in enumerate(toks):
        if kind != "OP" or val not in ("/", "%", "/="):
            continue
        j = i + 1
        if j >= len(toks):
            continue
        start_col = toks[j][2]
        end_col = toks[j][3]
        if toks[j][1] == "(":
            cl = _ts_matching_close(toks, j, "(", ")")
            if cl != -1:
                end_col = toks[cl][3]
        else:
            if toks[j][1] in ("-", "!"):
                j += 1
                if j >= len(toks):
                    continue
                end_col = toks[j][3]
            while j + 1 < len(toks):
                nxt = toks[j + 1][1]
                if nxt == ".":
                    if j + 2 < len(toks):
                        j += 2
                        end_col = toks[j][3]
                        continue
                elif nxt == "[":
                    cl = _ts_matching_close(toks, j + 1, "[", "]")
                    if cl != -1:
                        j = cl
                        end_col = toks[j][3]
                        continue
                elif nxt == "(":
                    cl = _ts_matching_close(toks, j + 1, "(", ")")
                    if cl != -1:
                        j = cl
                        end_col = toks[j][3]
                        continue
                break
        expr = line[start_col:end_col].strip()
        if expr and expr not in seen:
            seen.add(expr)
            denoms.append(expr)
    return denoms


def _ts_extract_subscripts(line: str) -> List[Tuple[str, str]]:
    toks = _ts_strip_comments_and_strings(line)
    subs: List[Tuple[str, str]] = []
    seen: Set[Tuple[str, str]] = set()
    for i, (_, val, _, _) in enumerate(toks):
        if val != "[" or i == 0:
            continue
        prev_kind, prev_val, _, _ = toks[i - 1]
        if prev_val in _NON_SUBSCRIPT_PREV:
            continue
        if prev_kind not in ("IDENT", "PUNCT") or prev_val not in (")", "]") and prev_kind != "IDENT":
            continue
        cl = _ts_matching_close(toks, i, "[", "]")
        if cl == -1 or cl == i + 1:
            continue
        # Walk backwards to extract arr expression (e.g. obj.items or arr)
        a_start = i - 1
        while a_start >= 2 and toks[a_start - 1][1] == "." and toks[a_start - 2][0] == "IDENT":
            a_start -= 2
        arr_txt = line[toks[a_start][2] : toks[i - 1][3]].strip()
        idx_txt = line[toks[i + 1][2] : toks[cl - 1][3]].strip()
        if arr_txt and idx_txt and (arr_txt, idx_txt) not in seen:
            seen.add((arr_txt, idx_txt))
            subs.append((arr_txt, idx_txt))
    return subs


def _ts_extract_call_arg_spans(line: str, target_names: Set[str]) -> List[Tuple[str, List[Tuple[int, int, str]]]]:
    """Find calls whose short name is in target_names; return (callee, [(start, end, text), ...])."""
    toks = _ts_strip_comments_and_strings(line)
    found: List[Tuple[str, List[Tuple[int, int, str]]]] = []
    for i, (kind, val, _, _) in enumerate(toks):
        if val != "(" or i == 0:
            continue
        if toks[i - 1][0] != "IDENT":
            continue
        short_name = toks[i - 1][1]
        if short_name not in target_names:
            continue
        cl = _ts_matching_close(toks, i, "(", ")")
        if cl == -1:
            continue
        # Split top-level arguments inside ( ... )
        arg_spans: List[Tuple[int, int, str]] = []
        depth = 0
        arg_start_idx = i + 1
        for k in range(i + 1, cl):
            kv = toks[k][1]
            if kv in ("(", "[", "{"):
                depth += 1
            elif kv in (")", "]", "}"):
                depth -= 1
            elif kv == "," and depth == 0:
                if arg_start_idx < k:
                    sc = toks[arg_start_idx][2]
                    ec = toks[k - 1][3]
                    arg_spans.append((sc, ec, line[sc:ec].strip()))
                arg_start_idx = k + 1
        if arg_start_idx < cl:
            sc = toks[arg_start_idx][2]
            ec = toks[cl - 1][3]
            arg_spans.append((sc, ec, line[sc:ec].strip()))
        found.append((short_name, arg_spans))
    return found


def _ts_is_already_sanitized(arg_txt: str) -> bool:
    s = arg_txt.strip()
    m = re.match(r"^([A-Za-z_$][A-Za-z0-9_$.]*)\s*\(", s)
    if not m:
        return False
    short = m.group(1).split(".")[-1]
    return short in TS_SANITIZERS


def _ts_insert_guard_before_line(code: str, line_1: int, guard_stmt: str) -> Optional[str]:
    lines = code.splitlines()
    idx = line_1 - 1
    if idx < 0 or idx >= len(lines):
        return None
    raw = lines[idx]
    indent = raw[: len(raw) - len(raw.lstrip(" \t"))]

    # Single-line `if (cond) return ...;`
    m_single = _TS_SINGLE_LINE_IF_RE.match(raw)
    if m_single:
        ind = m_single.group(1)
        hdr = m_single.group(2)
        body = m_single.group(4).strip()
        new_block = [
            f"{ind}{hdr} {{",
            f"{ind}  {guard_stmt}",
            f"{ind}  {body}",
            f"{ind}}}",
        ]
        new_lines = lines[:idx] + new_block + lines[idx + 1 :]
        return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")

    # `} else if (cond) {`
    if _TS_ELSE_IF_RE.match(raw):
        return None

    new_lines = lines[:idx] + [f"{indent}{guard_stmt}"] + lines[idx:]
    return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")


def _ts_wrap_line_safe_branch(code: str, line_1: int, safe_cond: str, default_expr: str = "0") -> Optional[str]:
    lines = code.splitlines()
    idx = line_1 - 1
    if idx < 0 or idx >= len(lines):
        return None
    raw = lines[idx]
    indent = raw[: len(raw) - len(raw.lstrip(" \t"))]
    stripped = raw.strip()

    if stripped.startswith("return "):
        repl = [
            f"{indent}if ({safe_cond}) {{ {stripped} }}",
            f"{indent}return {default_expr};",
        ]
    else:
        m_decl = re.match(r"^(?:let|const|var)\s+([A-Za-z_$][A-Za-z0-9_$]*)(?:\s*:\s*[^=]+)?\s*=\s*(.+?);?\s*$", stripped)
        m_assign = re.match(r"^([A-Za-z_$][A-Za-z0-9_$]*)\s*=\s*(.+?);?\s*$", stripped)
        m_store = re.match(r"^([A-Za-z_$][A-Za-z0-9_$.]*\s*\[.+\])\s*=\s*(.+?);?\s*$", stripped)
        if m_decl:
            var_name = m_decl.group(1)
            rhs = m_decl.group(2)
            repl = [
                f"{indent}let {var_name} = {default_expr};",
                f"{indent}if ({safe_cond}) {{ {var_name} = {rhs}; }}",
            ]
        elif m_assign:
            var_name = m_assign.group(1)
            rhs = m_assign.group(2)
            repl = [
                f"{indent}{var_name} = {default_expr};",
                f"{indent}if ({safe_cond}) {{ {var_name} = {rhs}; }}",
            ]
        elif m_store:
            repl = [f"{indent}if ({safe_cond}) {{ {stripped} }}"]
        else:
            return None

    new_lines = lines[:idx] + repl + lines[idx + 1 :]
    return "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")


def _ts_generate_candidates(
    code: str,
    ir_fn: Optional[IRFunction],
    bug: Dict[str, Any],
) -> List[Tuple[str, str, str]]:
    candidates: List[Tuple[str, str, str]] = []
    lines = code.splitlines()
    target_line = int(bug["line"])
    if target_line < 1 or target_line > len(lines):
        return candidates
    raw = lines[target_line - 1]
    indent = raw[: len(raw) - len(raw.lstrip(" \t"))]
    kind = bug["kind"]

    if kind == "DIV_BY_ZERO":
        denoms = _ts_extract_divisors(raw)
        if not denoms:
            return candidates
        zero_cond = " || ".join(f"{_parenthesize(d)} === 0" for d in denoms)
        nonzero_cond = " && ".join(f"{_parenthesize(d)} !== 0" for d in denoms)
        p1 = _ts_insert_guard_before_line(code, target_line, f"if ({zero_cond}) {{ return 0; }}")
        if p1 and p1 != code:
            candidates.append(
                (
                    "early_return_guard",
                    f"Chèn kiểm tra sớm số chia khác 0 tại dòng {target_line}",
                    p1,
                )
            )
        p2 = _ts_wrap_line_safe_branch(code, target_line, nonzero_cond, "0")
        if p2 and p2 != code:
            candidates.append(
                (
                    "safe_default_branch",
                    f"Bọc nhánh an toàn giá trị mặc định 0 cho phép chia tại dòng {target_line}",
                    p2,
                )
            )

    elif kind == "BUFFER_OOB":
        subs = _ts_extract_subscripts(raw)
        if not subs:
            return candidates
        oob_parts: List[str] = []
        safe_parts: List[str] = []
        for arr_txt, idx_txt in subs:
            known_len = _find_known_array_length(ir_fn, target_line, arr_txt)
            bound_expr = str(known_len) if known_len is not None else f"{arr_txt}.length"
            idx_p = _parenthesize(idx_txt)
            oob_parts.append(f"{idx_p} < 0 || {idx_p} >= {bound_expr}")
            safe_parts.append(f"{idx_p} >= 0 && {idx_p} < {bound_expr}")
        oob_cond = " || ".join(oob_parts)
        safe_cond = " && ".join(safe_parts)
        p1 = _ts_insert_guard_before_line(code, target_line, f"if ({oob_cond}) {{ return 0; }}")
        if p1 and p1 != code:
            candidates.append(
                (
                    "early_return_guard",
                    f"Chèn kiểm tra biên mảng trước khi truy cập tại dòng {target_line}",
                    p1,
                )
            )
        p2 = _ts_wrap_line_safe_branch(code, target_line, safe_cond, "0")
        if p2 and p2 != code:
            candidates.append(
                (
                    "safe_default_branch",
                    f"Bọc kiểm tra chỉ số mảng hợp lệ tại dòng {target_line}",
                    p2,
                )
            )

    elif kind == "TAINT_REACHABLE":
        calls = _ts_extract_call_arg_spans(raw, set(TS_SECURITY_SINKS.keys()))
        if not calls:
            return candidates
        is_sql = any(cname in ("sqlExec", "sqlQuery") for cname, _ in calls)
        alt_san = "escapeSql" if is_sql else "cleanInput"
        for san_fn, strat, title in (
            ("sanitize", "sanitize_sink_arg", f"Làm sạch đối số sink bằng sanitize() tại dòng {target_line}"),
            (alt_san, "escape_sink_arg", f"Làm sạch đối số sink bằng {alt_san}() tại dòng {target_line}"),
        ):
            line_reps: List[Tuple[int, int, str]] = []
            for _, arg_spans in calls:
                for sc, ec, arg_txt in arg_spans:
                    if not arg_txt or _TS_LITERAL_RE.match(arg_txt) or _ts_is_already_sanitized(arg_txt):
                        continue
                    line_reps.append((sc, ec, f"{san_fn}({arg_txt})"))
            if line_reps:
                new_raw = _apply_span_replacements(raw, line_reps)
                if new_raw != raw:
                    new_lines = list(lines)
                    new_lines[target_line - 1] = new_raw
                    patched = "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")
                    candidates.append((strat, title, patched))

        # Variable sanitization statement before sink line
        var_names: List[str] = []
        for _, arg_spans in calls:
            for _, _, arg_txt in arg_spans:
                if _SIMPLE_IDENT_RE.match(arg_txt) and arg_txt not in var_names:
                    var_names.append(arg_txt)
        if var_names:
            assign_lines = [f"{indent}{vn} = sanitize({vn});" for vn in var_names]
            p3 = "\n".join(lines[: target_line - 1] + assign_lines + lines[target_line - 1 :]) + (
                "\n" if code.endswith("\n") else ""
            )
            if p3 != code:
                candidates.append(
                    (
                        "sanitize_binding",
                        f"Gán sanitize() cho biến đầu vào trước sink tại dòng {target_line}",
                        p3,
                    )
                )

    elif kind == "ASSERTION_VIOLATION":
        calls = _ts_extract_call_arg_spans(raw, {"assert"})
        if not calls or not calls[0][1]:
            return candidates
        cond_txt = calls[0][1][0][2].strip()
        if not cond_txt:
            return candidates
        neg_cond = f"!{_parenthesize(cond_txt)}" if not _SIMPLE_IDENT_RE.match(cond_txt) else f"!{cond_txt}"
        guard = f"if ({neg_cond}) {{ return 0; }}"
        p1 = _ts_insert_guard_before_line(code, target_line, guard)
        if p1 and p1 != code:
            candidates.append(
                (
                    "assert_precondition_guard",
                    f"Chèn điều kiện tiền đề trước assert tại dòng {target_line}",
                    p1,
                )
            )
        new_lines = list(lines)
        new_lines[target_line - 1] = f"{indent}{guard}"
        p2 = "\n".join(new_lines) + ("\n" if code.endswith("\n") else "")
        if p2 != code:
            candidates.append(
                (
                    "assert_replace_guard",
                    f"Thay thế assert bằng trả về an toàn tại dòng {target_line}",
                    p2,
                )
            )

    return candidates


def _generate_candidates(
    code: str,
    lang: str,
    fn_name: Optional[str],
    ir_fn: Optional[IRFunction],
    bug: Dict[str, Any],
) -> List[Tuple[str, str, str]]:
    if lang == "typescript":
        return _ts_generate_candidates(code, ir_fn, bug)
    return _py_generate_candidates(code, fn_name, ir_fn, bug)


def _count_new_bugs(
    orig_bugs: List[Dict[str, Any]], cur_bugs: List[Dict[str, Any]]
) -> Tuple[int, List[Dict[str, Any]]]:
    """Compare bug counts by kind to avoid false positives from line shifts after insertion."""
    orig_c = Counter(b["kind"] for b in orig_bugs)
    cur_c = Counter(b["kind"] for b in cur_bugs)
    new_introduced = sum(max(0, cur_c[k] - orig_c[k]) for k in cur_c)
    eliminated: List[Dict[str, Any]] = []
    remaining_to_elim: Dict[str, int] = {k: max(0, orig_c[k] - cur_c[k]) for k in orig_c}
    for b in orig_bugs:
        k = b["kind"]
        if remaining_to_elim.get(k, 0) > 0:
            eliminated.append(b)
            remaining_to_elim[k] -= 1
    return new_introduced, eliminated


def synthesize_verified_patch(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
    max_iterations: int = 8,
    max_paths: int = 64,
) -> Dict[str, Any]:
    """Synthesize and formally verify minimal patches using CEGIS over HYPERION's SSA pipeline."""
    lang = _normalize_language(language)
    max_iters = max(1, min(int(max_iterations), 32))
    path_cap = max(8, min(int(max_paths), 256))

    mod_orig, orig_fn, orig_bugs, total_smt_queries, sym_vectors = _analyze_function(
        code, lang, fn_name, path_cap
    )

    if mod_orig is not None and mod_orig.parse_errors and orig_fn is None:
        return {
            "ok": False,
            "function": fn_name or "",
            "language": lang,
            "status": "ERROR",
            "summary": f"Lỗi cú pháp khi phân tích mã nguồn ({'; '.join(mod_orig.parse_errors)}).",
            "original_bugs": [],
            "cegis_iterations": 0,
            "candidates_tested": 0,
            "verified_patches": [],
            "best_patch": None,
            "parse_errors": list(mod_orig.parse_errors),
        }

    if orig_fn is None:
        msg = (
            f"Không tìm thấy hàm '{fn_name}' trong mã nguồn {lang}."
            if fn_name
            else f"Không tìm thấy hàm hợp lệ nào trong mã nguồn {lang}."
        )
        return {
            "ok": False,
            "function": fn_name or "",
            "language": lang,
            "status": "ERROR",
            "summary": msg,
            "original_bugs": [],
            "cegis_iterations": 0,
            "candidates_tested": 0,
            "verified_patches": [],
            "best_patch": None,
            "parse_errors": list(mod_orig.parse_errors) if mod_orig else [],
        }

    target_name = orig_fn.name
    parse_errors = list(mod_orig.parse_errors) if mod_orig else []

    if not orig_bugs:
        return {
            "ok": True,
            "function": target_name,
            "language": lang,
            "status": "ALREADY_CLEAN",
            "summary": (
                f"Hàm '{target_name}' đã sạch — không phát hiện lỗi nghiêm trọng "
                f"(DIV_BY_ZERO, BUFFER_OOB, TAINT_REACHABLE, ASSERTION_VIOLATION)."
            ),
            "original_bugs": [],
            "cegis_iterations": 0,
            "candidates_tested": 0,
            "verified_patches": [],
            "best_patch": None,
            "parse_errors": parse_errors,
        }

    safe_cases = _collect_safe_baseline_cases(orig_fn, sym_vectors, orig_bugs)
    checked_safe = len(safe_cases)

    # CEGIS worklist entries: (remaining_count, churn, code, ir_fn, bugs, strategies, titles)
    frontier: List[Tuple[int, int, str, IRFunction, List[Dict[str, Any]], List[str], List[str]]] = [
        (len(orig_bugs), 0, code, orig_fn, orig_bugs, [], [])
    ]
    seen_codes: Set[str] = {code}
    verified_records: List[Dict[str, Any]] = []
    seen_verified_codes: Set[str] = set()
    candidates_tested = 0
    cegis_iterations = 0

    while frontier and cegis_iterations < max_iters:
        frontier.sort(key=lambda item: (item[0], item[1], len(item[5])))
        cur_rem_cnt, _, cur_code, cur_fn, cur_bugs, strats_used, titles_used = frontier.pop(0)
        if not cur_bugs:
            continue

        cegis_iterations += 1
        target_bug = cur_bugs[0]
        raw_cands = _generate_candidates(cur_code, lang, target_name, cur_fn, target_bug)
        if not raw_cands:
            # Try remaining bugs if first bug produced no syntax-level candidates
            for alt_bug in cur_bugs[1:]:
                raw_cands = _generate_candidates(cur_code, lang, target_name, cur_fn, alt_bug)
                if raw_cands:
                    target_bug = alt_bug
                    break
        if not raw_cands:
            continue

        for strat, title_vi, patched_code in raw_cands:
            if patched_code in seen_codes:
                continue
            seen_codes.add(patched_code)
            candidates_tested += 1

            p_mod, p_fn, p_bugs, p_smt, _ = _analyze_function(
                patched_code, lang, target_name, path_cap
            )
            total_smt_queries += p_smt

            if p_fn is None or (p_mod is not None and p_mod.parse_errors):
                continue

            new_introduced, eliminated = _count_new_bugs(orig_bugs, p_bugs)
            if new_introduced > 0:
                continue

            preserved_safe = _check_safe_cases(p_fn, safe_cases)
            udiff = _build_unified_diff(code, patched_code, lang)
            churn = _diff_churn(udiff)
            new_strats = strats_used + [strat]
            new_titles = titles_used + [title_vi]
            final_strategy = "combined_fix" if len(new_strats) > 1 else strat
            final_title = (
                f"Bản vá kết hợp ({len(new_strats)} bước): " + " + ".join(new_titles)
                if len(new_strats) > 1
                else title_vi
            )

            if len(p_bugs) == 0 and patched_code not in seen_verified_codes:
                seen_verified_codes.add(patched_code)
                verified_records.append(
                    {
                        "_churn": churn,
                        "_ratio": (preserved_safe / checked_safe) if checked_safe > 0 else 1.0,
                        "strategy": final_strategy,
                        "title": final_title,
                        "verified": True,
                        "eliminated_bugs": eliminated,
                        "remaining_bugs": [],
                        "new_bugs_introduced": 0,
                        "preserved_safe_cases": preserved_safe,
                        "checked_safe_cases": checked_safe,
                        "patched_code": patched_code,
                        "unified_diff": udiff,
                        "proof_certificate": {
                            "engine": "HYPERION-CEGIS/DPLL(T)+AbstractInterp+IRVM",
                            "target_bugs_before": len(orig_bugs),
                            "target_bugs_after": 0,
                            "safe_paths_checked": checked_safe,
                            "safe_paths_preserved": preserved_safe,
                            "smt_queries": total_smt_queries,
                        },
                    }
                )
            elif len(p_bugs) < cur_rem_cnt and len(new_strats) < max_iters:
                frontier.append(
                    (len(p_bugs), churn, patched_code, p_fn, p_bugs, new_strats, new_titles)
                )

    _strat_pref = {
        "combined_fix": 0,
        "early_return_guard": 1,
        "sanitize_sink_arg": 1,
        "sanitize_binding": 1,
        "assert_precondition_guard": 1,
        "safe_default_branch": 2,
        "assert_replace_guard": 2,
        "escape_sink_arg": 3,
    }
    verified_records.sort(
        key=lambda rec: (
            len(rec["remaining_bugs"]),
            rec["new_bugs_introduced"],
            -rec["_ratio"],
            rec["_churn"],
            _strat_pref.get(rec["strategy"], 9),
            len(rec["patched_code"]),
        )
    )

    verified_patches: List[Dict[str, Any]] = []
    for idx, rec in enumerate(verified_records, start=1):
        clean_rec = {k: v for k, v in rec.items() if not k.startswith("_")}
        clean_rec["patch_id"] = f"patch-{idx}"
        # Keep ordered field readability
        ordered = {
            "patch_id": clean_rec["patch_id"],
            "strategy": clean_rec["strategy"],
            "title": clean_rec["title"],
            "verified": clean_rec["verified"],
            "eliminated_bugs": clean_rec["eliminated_bugs"],
            "remaining_bugs": clean_rec["remaining_bugs"],
            "new_bugs_introduced": clean_rec["new_bugs_introduced"],
            "preserved_safe_cases": clean_rec["preserved_safe_cases"],
            "checked_safe_cases": clean_rec["checked_safe_cases"],
            "patched_code": clean_rec["patched_code"],
            "unified_diff": clean_rec["unified_diff"],
            "proof_certificate": clean_rec["proof_certificate"],
        }
        verified_patches.append(ordered)

    best_patch = verified_patches[0] if verified_patches else None
    if best_patch is not None:
        return {
            "ok": True,
            "function": target_name,
            "language": lang,
            "status": "PATCHED_VERIFIED",
            "summary": (
                f"Đã tổng hợp và kiểm chứng {len(verified_patches)} bản vá cho hàm '{target_name}' "
                f"({len(orig_bugs)} -> 0 lỗi, bảo toàn {best_patch['preserved_safe_cases']}/{checked_safe} "
                f"đầu vào an toàn, {cegis_iterations} vòng CEGIS, {total_smt_queries} truy vấn SMT)."
            ),
            "original_bugs": orig_bugs,
            "cegis_iterations": cegis_iterations,
            "candidates_tested": candidates_tested,
            "verified_patches": verified_patches,
            "best_patch": best_patch,
            "parse_errors": parse_errors,
        }

    return {
        "ok": False,
        "function": target_name,
        "language": lang,
        "status": "NO_VERIFIED_PATCH",
        "summary": (
            f"Đã thử {candidates_tested} ứng viên qua {cegis_iterations} vòng CEGIS cho hàm '{target_name}' "
            f"nhưng chưa tìm được bản vá loại bỏ hoàn toàn {len(orig_bugs)} lỗi."
        ),
        "original_bugs": orig_bugs,
        "cegis_iterations": cegis_iterations,
        "candidates_tested": candidates_tested,
        "verified_patches": [],
        "best_patch": None,
        "parse_errors": parse_errors,
    }
