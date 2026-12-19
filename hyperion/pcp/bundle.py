"""Runnable Regression Reproducer & SHA-256 Proof-Carrying Patch (PCP) Certificate engine.

Zero external dependencies (Python 3.10+ stdlib only). Reuses HYPERION's SSA lifters,
optimizer, CFG analysis, abstract interpreter, DPLL(T) symbolic execution, CEGIS autofix,
and mutation testing VM to emit executable PoC reproducers and independently verifiable
cryptographic PCP bundles.
"""

import ast
from collections import Counter
from datetime import datetime, timezone
import difflib
import hashlib
import json
import re
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.autofix.cegis import CRITICAL_BUG_KINDS, synthesize_verified_patch
from hyperion.frontends.python_lifter import (
    SANITIZERS as PY_SANITIZERS,
    SECURITY_SINKS as PY_SINKS,
    TAINT_SOURCES as PY_TAINT_SOURCES,
    lift_python_source,
)
from hyperion.frontends.ts_dsl_parser import (
    TS_SANITIZERS,
    TS_SECURITY_SINKS,
    TS_TAINT_SOURCES,
    parse_ts_dsl_source,
)
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import IRFunction, IRModule
from hyperion.mutation.engine import run_mutation_testing
from hyperion.symbolic.engine import run_symbolic_execution

SCHEMA_VERSION = "hyperion.pcp/1.0"
PCP_PROOF_ENGINE = "HYPERION-PCP/CEGIS+DPLL(T)+AbstractInterp+MutationVM"

_SEVERITY_RANK = {
    "CRITICAL": 0,
    "HIGH": 1,
    "MEDIUM": 2,
    "LOW": 3,
}

_TS_KEYWORDS_TYPE_DECL = re.compile(
    r"^\s*(?:export\s+)?(?:declare\s+)?(?:interface|type)\b"
)
_TS_FN_DECL_RE = re.compile(
    r"\b(?:export\s+)?(?:default\s+)?(?:async\s+)?function\s+([A-Za-z_$][A-Za-z0-9_$]*)\s*(?:<[^>]*>)?\s*\("
)
_TS_ARROW_DECL_RE = re.compile(
    r"\b(?:export\s+)?(?:const|let|var)\s+([A-Za-z_$][A-Za-z0-9_$]*)\s*(?::[^=]+)?=\s*(?:async\s+)?\("
)
_SAFE_SLUG_RE = re.compile(r"[^A-Za-z0-9_]+")
_IDENT_RE = re.compile(r"^[A-Za-z_$][A-Za-z0-9_$]*$")


def _normalize_language(language: str) -> str:
    low = (language or "python").strip().lower()
    if low in ("typescript", "ts", "js", "javascript", "tsx", "jsx"):
        return "typescript"
    return "python"


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def _sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(_canonical_json(obj).encode("utf-8")).hexdigest()


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def _slug(value: str, fallback: str = "item") -> str:
    cleaned = _SAFE_SLUG_RE.sub("_", (value or "").strip()).strip("_").lower()
    return cleaned or fallback


def _lift_source(code: str, lang: str, filename: str) -> IRModule:
    if lang == "typescript":
        return parse_ts_dsl_source(code, module_name="pcp_target", source_file=filename)
    return lift_python_source(code, module_name="pcp_target", source_file=filename)


def _select_function(mod: IRModule, fn_name: Optional[str]) -> Optional[IRFunction]:
    if not mod.functions:
        return None
    if fn_name:
        for fn in mod.functions:
            if fn.name == fn_name:
                return fn
        return None
    return mod.functions[0]


def _analyze_source(
    code: str,
    lang: str,
    fn_name: Optional[str],
    max_paths: int = 64,
) -> Tuple[Optional[IRModule], Optional[IRFunction], List[Dict[str, Any]], int, List[Dict[str, int]]]:
    """Lift, optimize, abstract-interpret, and symbolically execute a target function."""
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


def _count_new_bugs(orig_bugs: List[Dict[str, Any]], cur_bugs: List[Dict[str, Any]]) -> int:
    orig_c = Counter(b.get("kind", "") for b in orig_bugs)
    cur_c = Counter(b.get("kind", "") for b in cur_bugs)
    return sum(max(0, cur_c[k] - orig_c[k]) for k in cur_c)


# ---------------------------------------------------------------------------
# Lightweight TypeScript -> JavaScript type stripping for Node.js .mjs PoCs
# ---------------------------------------------------------------------------


def _find_matching_delim(text: str, start: int, open_ch: str, close_ch: str) -> int:
    """Find index of matching closing delimiter while skipping strings and comments."""
    n = len(text)
    depth = 0
    i = start
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            end_c = text.find("*/", i + 2)
            i = n if end_c == -1 else end_c + 2
            continue
        if ch in ('"', "'", "`"):
            q = ch
            i += 1
            while i < n and text[i] != q:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                i += 1
            i += 1
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _strip_param_list_types(params_str: str) -> Tuple[str, List[str]]:
    """Strip TypeScript annotations from a parameter list and return (js_params, param_names)."""
    parts: List[str] = []
    depth = 0
    start = 0
    n = len(params_str)
    i = 0
    while i < n:
        ch = params_str[i]
        if ch in ('"', "'", "`"):
            q = ch
            i += 1
            while i < n and params_str[i] != q:
                if params_str[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                i += 1
            i += 1
            continue
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(params_str[start:i])
            start = i + 1
        i += 1
    if start < n:
        parts.append(params_str[start:])

    js_parts: List[str] = []
    param_names: List[str] = []
    for raw in parts:
        p = raw.strip()
        if not p:
            continue
        # Remove leading access modifiers (public/private/protected/readonly)
        p = re.sub(r"^(?:public|private|protected|readonly)\s+", "", p)
        # Split default initializer at top level `=`
        default_part = ""
        d_depth = 0
        eq_idx = -1
        for k, c in enumerate(p):
            if c in "([{<":
                d_depth += 1
            elif c in ")]}>":
                d_depth = max(0, d_depth - 1)
            elif c == "=" and d_depth == 0:
                if k + 1 < len(p) and p[k + 1] == ">":
                    continue
                eq_idx = k
                break
        if eq_idx != -1:
            default_part = p[eq_idx:].strip()
            p = p[:eq_idx].strip()
        # Strip `: Type` annotation at top level
        c_depth = 0
        colon_idx = -1
        for k, c in enumerate(p):
            if c in "([{<":
                c_depth += 1
            elif c in ")]}>":
                c_depth = max(0, c_depth - 1)
            elif c == ":" and c_depth == 0:
                colon_idx = k
                break
        if colon_idx != -1:
            p = p[:colon_idx].strip()
        p = p.rstrip("?")
        if p:
            js_parts.append(f"{p} {default_part}".strip() if default_part else p)
            clean_name = p.lstrip(".")
            if _IDENT_RE.match(clean_name):
                param_names.append(clean_name)
    return ", ".join(js_parts), param_names


def _extract_ts_param_names(code: str, fn_name: str) -> List[str]:
    for rx in (_TS_FN_DECL_RE, _TS_ARROW_DECL_RE):
        for m in rx.finditer(code):
            if not fn_name or m.group(1) == fn_name:
                open_paren = m.end() - 1
                close_paren = _find_matching_delim(code, open_paren, "(", ")")
                if close_paren != -1:
                    _, pnames = _strip_param_list_types(code[open_paren + 1 : close_paren])
                    return pnames
    return []


def _strip_ts_types(code: str) -> str:
    """Strip common TypeScript annotations to produce runnable Node.js ESM code."""
    src = code
    # Strip standalone interface / type alias declarations
    out_lines: List[str] = []
    lines = src.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        if _TS_KEYWORDS_TYPE_DECL.match(ln):
            if "{" in ln and "}" not in ln:
                depth = ln.count("{") - ln.count("}")
                i += 1
                while i < len(lines) and depth > 0:
                    depth += lines[i].count("{") - lines[i].count("}")
                    i += 1
                continue
            if re.match(r"^\s*(?:export\s+)?(?:declare\s+)?type\b", ln):
                while i < len(lines) and ";" not in lines[i]:
                    i += 1
                i += 1
                continue
            i += 1
            continue
        out_lines.append(ln)
        i += 1
    src = "\n".join(out_lines) + ("\n" if code.endswith("\n") else "")

    # Strip `export ` and `export default ` so local script can invoke cleanly without module issues
    src = re.sub(r"\bexport\s+default\s+(?=(?:async\s+)?function\b)", "", src)
    src = re.sub(r"\bexport\s+(?=(?:async\s+)?function\b|(?:const|let|var|class)\b)", "", src)

    # Strip function declaration parameter & return type annotations
    res_chunks: List[str] = []
    pos = 0
    while True:
        m = _TS_FN_DECL_RE.search(src, pos)
        if not m:
            res_chunks.append(src[pos:])
            break
        open_p = m.end() - 1
        close_p = _find_matching_delim(src, open_p, "(", ")")
        if close_p == -1:
            res_chunks.append(src[pos : m.end()])
            pos = m.end()
            continue
        # Remove generic `<T>` if present on function name
        header = re.sub(r"<[^>]*>\s*\($", "(", src[m.start() : open_p + 1])
        js_params, _ = _strip_param_list_types(src[open_p + 1 : close_p])
        res_chunks.append(src[pos : m.start()])
        res_chunks.append(f"{header}{js_params})")
        after = close_p + 1
        brace_m = re.match(r"\s*:\s*[^{;]+?(?=\s*\{)", src[after:])
        if brace_m:
            after += brace_m.end()
        pos = after
    src = "".join(res_chunks)

    # Strip arrow function parameter & return type annotations
    res_chunks = []
    pos = 0
    while True:
        m = _TS_ARROW_DECL_RE.search(src, pos)
        if not m:
            res_chunks.append(src[pos:])
            break
        open_p = m.end() - 1
        close_p = _find_matching_delim(src, open_p, "(", ")")
        if close_p == -1:
            res_chunks.append(src[pos : m.end()])
            pos = m.end()
            continue
        js_params, _ = _strip_param_list_types(src[open_p + 1 : close_p])
        prefix = re.sub(
            r"((?:const|let|var)\s+[A-Za-z_$][A-Za-z0-9_$]*)\s*:\s*[^=]+=",
            r"\1 =",
            src[m.start() : open_p + 1],
        )
        res_chunks.append(src[pos : m.start()])
        res_chunks.append(f"{prefix}{js_params})")
        after = close_p + 1
        ret_m = re.match(r"\s*:\s*[^=]+?(?=\s*=>)", src[after:])
        if ret_m:
            after += ret_m.end()
        pos = after
    src = "".join(res_chunks)

    # Strip variable declaration type annotations: `let x: number = 1;` -> `let x = 1;`
    src = re.sub(
        r"\b((?:let|const|var)\s+[A-Za-z_$][A-Za-z0-9_$]*)\s*:\s*(?:[^=;,\n])+?(\s*=)",
        r"\1\2",
        src,
    )
    # Strip `as Type` assertions outside strings
    cleaned_lines: List[str] = []
    for ln in src.splitlines():
        if "//" in ln:
            code_part, comment_part = ln.split("//", 1)
            code_part = re.sub(
                r"\s+as\s+(?:readonly\s+)?[A-Za-z_$][A-Za-z0-9_$.<>[\]|&\s]*?(?=[;,)\]}\n]|$)",
                "",
                code_part,
            )
            cleaned_lines.append(f"{code_part}//{comment_part}")
        else:
            ln = re.sub(
                r"\s+as\s+(?:readonly\s+)?[A-Za-z_$][A-Za-z0-9_$.<>[\]|&\s]*?(?=[;,)\]}\n]|$)",
                "",
                ln,
            )
            cleaned_lines.append(ln)
    return "\n".join(cleaned_lines) + ("\n" if code.endswith("\n") else "")


def _py_extract_param_names(code: str, fn_name: str) -> List[str]:
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not fn_name or node.name == fn_name:
                return [a.arg for a in node.args.posonlyargs + node.args.args]
        elif isinstance(node, ast.ClassDef):
            for sub in node.body:
                if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    if not fn_name or sub.name == fn_name or f"{node.name}.{sub.name}" == fn_name:
                        return [a.arg for a in sub.args.posonlyargs + sub.args.args if a.arg != "self"]
    return []


def _py_collect_external_names(code: str, fn_name: str) -> Tuple[Set[str], Set[str], Set[str], Set[str]]:
    """Return (sinks, sanitizers, sources, attr_bases) referenced in the Python snippet."""
    sinks: Set[str] = set()
    sanitizers: Set[str] = set()
    sources: Set[str] = set()
    attr_bases: Set[str] = set()
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return set(PY_SINKS.keys()), set(PY_SANITIZERS), set(PY_TAINT_SOURCES), set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                cname = node.func.id
                if cname in PY_SINKS:
                    sinks.add(cname)
                elif cname in PY_SANITIZERS:
                    sanitizers.add(cname)
                elif cname in PY_TAINT_SOURCES:
                    sources.add(cname)
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in PY_SINKS:
                    sinks.add(node.func.attr)
                elif node.func.attr in PY_SANITIZERS:
                    sanitizers.add(node.func.attr)
                elif node.func.attr in PY_TAINT_SOURCES:
                    sources.add(node.func.attr)
                if isinstance(node.func.value, ast.Name):
                    attr_bases.add(node.func.value.id)
    # Remove locally defined function/class names from attr_bases
    local_defs = {
        n.name
        for n in tree.body
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    }
    attr_bases -= local_defs
    attr_bases -= set(_py_extract_param_names(code, fn_name))
    return sinks, sanitizers, sources, attr_bases


def _py_instrument_oob_subscripts(code: str, fn_name: str) -> str:
    """Wrap subscript reads inside target function so negative indices also trap C/IR-style."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return code

    class _OOBTransformer(ast.NodeTransformer):
        def visit_Subscript(self, node: ast.Subscript) -> ast.AST:
            self.generic_visit(node)
            if isinstance(node.ctx, ast.Load) and not isinstance(node.slice, ast.Slice):
                return ast.copy_location(
                    ast.Call(
                        func=ast.Name(id="_hyperion_oob_get", ctx=ast.Load()),
                        args=[node.value, node.slice],
                        keywords=[],
                    ),
                    node,
                )
            return node

    changed = False
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not fn_name or node.name == fn_name:
                _OOBTransformer().visit(node)
                changed = True
                break
    if not changed:
        return code
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def _py_instrument_buffer_params(code: str, fn_name: str) -> Set[str]:
    """Return parameter names used as subscript bases inside target function."""
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return set()
    params = set(_py_extract_param_names(code, fn_name))
    buf_params: Set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            if node.value.id in params:
                buf_params.add(node.value.id)
    return buf_params


def _generate_python_poc(
    code: str,
    fn_name: str,
    bug_kind: str,
    line: int,
    inputs: Dict[str, Any],
) -> Tuple[str, str, str]:
    param_names = _py_extract_param_names(code, fn_name)
    sinks, sanitizers, sources, attr_bases = _py_collect_external_names(code, fn_name)
    # Always stub common sinks/sanitizers referenced directly, plus default sql_query if taint PoC
    if bug_kind == "TAINT_REACHABLE" and not sinks:
        sinks.add("sql_query")

    embedded_code = code.rstrip()
    if bug_kind == "BUFFER_OOB":
        embedded_code = _py_instrument_oob_subscripts(embedded_code, fn_name)

    buf_params = sorted(_py_instrument_buffer_params(code, fn_name)) if bug_kind == "BUFFER_OOB" else []
    filename = f"poc_{_slug(fn_name, 'fn')}_{_slug(bug_kind, 'bug')}_L{line}.py"
    run_command = f"python {filename}"

    lines: List[str] = [
        f'"""HYPERION Auto-Generated Executable PoC Reproducer ({bug_kind} @ line {line})."""',
        "import sys",
        "",
        f'BUG_KIND = {bug_kind!r}',
        f'TARGET_FN = {fn_name!r}',
        f'INPUTS = {inputs!r}',
        f'PARAM_NAMES = {param_names!r}',
        f'BUF_PARAMS = {buf_params!r}',
        "",
        "",
        "class _HyperionSanitized(str):",
        "    pass",
        "",
        "",
        "class _HyperionSinkProxy:",
        '    def __init__(self, prefix: str) -> None:',
        "        self._prefix = prefix",
        "",
        "    def __getattr__(self, attr: str):",
        "        def _stub(*args, **kwargs):",
        '            if BUG_KIND != "TAINT_REACHABLE":',
        '                return "MOCK_OK"',
        '            if args and all(isinstance(a, _HyperionSanitized) for a in args):',
        '                return "SANITIZED_OK"',
        '            raise RuntimeError(f"HYPERION_TAINT_SINK_REACHED: {self._prefix}.{attr}")',
        "        return _stub",
        "",
        "",
        "def _hyperion_oob_get(seq, idx):",
        "    if isinstance(idx, int) and (idx < 0 or idx >= len(seq)):",
        '        raise IndexError(f"HYPERION_OOB_INDEX: {idx} (len={len(seq)})")',
        "    return seq[idx]",
        "",
    ]

    for san in sorted(sanitizers):
        if san == "int":
            continue
        lines.extend(
            [
                "",
                f"def {san}(val, *args, **kwargs):",
                "    return _HyperionSanitized(str(val))",
            ]
        )

    for src in sorted(sources):
        lines.extend(
            [
                "",
                f"def {src}(*args, **kwargs):",
                '    return "HYPERION_TAINTED_INPUT"',
            ]
        )

    for sink in sorted(sinks):
        lines.extend(
            [
                "",
                f"def {sink}(*args, **kwargs):",
                '    if BUG_KIND != "TAINT_REACHABLE":',
                '        return "MOCK_OK"',
                "    if args and all(isinstance(a, _HyperionSanitized) for a in args):",
                '        return "SANITIZED_OK"',
                f'    raise RuntimeError("HYPERION_TAINT_SINK_REACHED: {sink}")',
            ]
        )

    for base in sorted(attr_bases):
        if base in ("len", "range", "abs", "min", "max", "str", "int", "float", "bool", "list", "dict"):
            continue
        lines.extend(["", f"{base} = _HyperionSinkProxy({base!r})"])

    lines.extend(["", "", "# --- Target function under test ---", embedded_code, "", ""])
    lines.extend(
        [
            "def _build_kwargs(raw_inputs):",
            "    if PARAM_NAMES:",
            "        kw = {p: raw_inputs.get(p, 0) for p in PARAM_NAMES}",
            "    else:",
            "        kw = dict(raw_inputs)",
            "    for bp in BUF_PARAMS:",
            "        if bp in kw and isinstance(kw[bp], (int, float)):",
            "            kw[bp] = [0, 0, 0, 0]",
            "    return kw",
            "",
            "",
            "def main() -> int:",
            "    kwargs = _build_kwargs(INPUTS)",
            "    reproduced = False",
            "    detail = ''",
            "    try:",
            "        result = globals()[TARGET_FN](**kwargs)",
            '        detail = f"returned {result!r}"',
            "    except ZeroDivisionError as exc:",
            '        reproduced = BUG_KIND == "DIV_BY_ZERO"',
            '        detail = f"ZeroDivisionError: {exc}"',
            "    except IndexError as exc:",
            '        reproduced = BUG_KIND == "BUFFER_OOB"',
            '        detail = f"IndexError: {exc}"',
            "    except AssertionError as exc:",
            '        reproduced = BUG_KIND == "ASSERTION_VIOLATION"',
            '        detail = f"AssertionError: {exc}"',
            "    except RuntimeError as exc:",
            '        if "HYPERION_TAINT_SINK_REACHED" in str(exc) and BUG_KIND == "TAINT_REACHABLE":',
            "            reproduced = True",
            '        detail = f"RuntimeError: {exc}"',
            "    except TypeError as exc:",
            '        if BUG_KIND == "TAINT_REACHABLE":',
            "            str_kwargs = {k: (str(v) if isinstance(v, (int, float)) else v) for k, v in kwargs.items()}",
            "            try:",
            "                globals()[TARGET_FN](**str_kwargs)",
            '                detail = f"TypeError then no sink: {exc}"',
            "            except RuntimeError as inner_exc:",
            '                if "HYPERION_TAINT_SINK_REACHED" in str(inner_exc):',
            "                    reproduced = True",
            '                detail = f"RuntimeError: {inner_exc}"',
            "            except Exception as inner_exc:",
            '                detail = f"{type(inner_exc).__name__}: {inner_exc}"',
            "        else:",
            '            detail = f"TypeError: {exc}"',
            "    except Exception as exc:",
            '        detail = f"{type(exc).__name__}: {exc}"',
            "",
            "    if reproduced:",
            '        print(f"[HYPERION PoC] REPRODUCED {BUG_KIND} with inputs={INPUTS} ({detail})")',
            "        return 0",
            '    print(f"[HYPERION PoC] NOT_REPRODUCED {BUG_KIND} with inputs={INPUTS} ({detail})")',
            "    return 1",
            "",
            "",
            'if __name__ == "__main__":',
            "    sys.exit(main())",
            "",
        ]
    )
    return filename, "\n".join(lines), run_command


def _generate_ts_poc(
    code: str,
    fn_name: str,
    bug_kind: str,
    line: int,
    inputs: Dict[str, Any],
) -> Tuple[str, str, str]:
    param_names = _extract_ts_param_names(code, fn_name)
    js_body = _strip_ts_types(code).rstrip()
    filename = f"poc_{_slug(fn_name, 'fn')}_{_slug(bug_kind, 'bug')}_L{line}.mjs"
    run_command = f"node {filename}"

    sink_names = sorted(TS_SECURITY_SINKS.keys())
    san_names = sorted(TS_SANITIZERS)
    src_names = sorted(TS_TAINT_SOURCES)

    lines: List[str] = [
        f"// HYPERION Auto-Generated Executable PoC Reproducer ({bug_kind} @ line {line})",
        f"const BUG_KIND = {json.dumps(bug_kind)};",
        f"const INPUTS = {json.dumps(inputs, ensure_ascii=False)};",
        f"const PARAM_NAMES = {json.dumps(param_names, ensure_ascii=False)};",
        "",
        "const _HYPERION_SAN = Symbol('hyperion_sanitized');",
        "function _markSafe(v) {",
        "  const box = new String(String(v));",
        "  box[_HYPERION_SAN] = true;",
        "  return box;",
        "}",
        "function _allSafe(args) {",
        "  return args.length > 0 && args.every((a) => a && a[_HYPERION_SAN] === true);",
        "}",
        "function assert(cond, msg) {",
        "  if (!cond) {",
        '    throw new Error("HYPERION_ASSERTION_FAILED: " + (msg ?? ""));',
        "  }",
        "}",
        "",
    ]

    for san in san_names:
        lines.append(f"function {san}(v) {{ return _markSafe(v); }}")
    for src in src_names:
        lines.append(f'function {src}() {{ return "HYPERION_TAINTED_INPUT"; }}')
    for sink in sink_names:
        if sink in ("eval",):
            continue
        lines.append(
            f'function {sink}(...args) {{ if (BUG_KIND !== "TAINT_REACHABLE") return "MOCK_OK"; if (_allSafe(args)) return "SANITIZED_OK"; throw new Error("HYPERION_TAINT_SINK_REACHED: {sink}"); }}'
        )

    lines.extend(["", "// --- Target function under test (TS types stripped) ---", js_body, ""])
    lines.extend(
        [
            "const args = PARAM_NAMES.length > 0",
            "  ? PARAM_NAMES.map((p) => (Object.prototype.hasOwnProperty.call(INPUTS, p) ? INPUTS[p] : 0))",
            "  : Object.values(INPUTS);",
            "",
            "let reproduced = false;",
            'let detail = "";',
            "try {",
            f"  const result = {fn_name}(...args);",
            '  detail = `returned ${String(result)}`;',
            '  if (BUG_KIND === "DIV_BY_ZERO" && typeof result === "number" && !Number.isFinite(result)) {',
            "    reproduced = true;",
            '    detail = `non-finite numeric result: ${result}`;',
            "  }",
            '  if (BUG_KIND === "BUFFER_OOB" && result === undefined) {',
            "    reproduced = true;",
            '    detail = "out-of-bounds read returned undefined";',
            "  }",
            "} catch (err) {",
            "  const msg = String(err && err.message ? err.message : err);",
            "  detail = msg;",
            '  if (BUG_KIND === "TAINT_REACHABLE" && msg.includes("HYPERION_TAINT_SINK_REACHED")) {',
            "    reproduced = true;",
            '  } else if (BUG_KIND === "ASSERTION_VIOLATION" && msg.includes("HYPERION_ASSERTION_FAILED")) {',
            "    reproduced = true;",
            '  } else if (BUG_KIND === "BUFFER_OOB" && (err instanceof RangeError || msg.includes("OOB"))) {',
            "    reproduced = true;",
            '  } else if (BUG_KIND === "DIV_BY_ZERO" && msg.includes("division")) {',
            "    reproduced = true;",
            "  }",
            "}",
            "",
            "if (reproduced) {",
            "  console.log(`[HYPERION PoC] REPRODUCED ${BUG_KIND} with inputs=${JSON.stringify(INPUTS)} (${detail})`);",
            "  process.exit(0);",
            "}",
            "console.log(`[HYPERION PoC] NOT_REPRODUCED ${BUG_KIND} with inputs=${JSON.stringify(INPUTS)} (${detail})`);",
            "process.exit(1);",
            "",
        ]
    )
    return filename, "\n".join(lines), run_command


def generate_executable_poc(
    code: str,
    fn_name: str,
    bug: Dict[str, Any],
    language: str = "python",
) -> Dict[str, Any]:
    """Generate a standalone runnable regression reproducer script for a detected defect."""
    lang = _normalize_language(language)
    bug_kind = str(bug.get("kind", "UNKNOWN"))
    line = int(bug.get("line", 0))
    inputs = dict(bug.get("inputs") or {})
    target_fn = fn_name or str(bug.get("function") or "target")

    if lang == "typescript":
        filename, poc_code, run_command = _generate_ts_poc(
            code, target_fn, bug_kind, line, inputs
        )
    else:
        filename, poc_code, run_command = _generate_python_poc(
            code, target_fn, bug_kind, line, inputs
        )

    return {
        "bug_kind": bug_kind,
        "line": line,
        "inputs": inputs,
        "language": lang,
        "filename": filename,
        "poc_code": poc_code,
        "run_command": run_command,
    }


# ---------------------------------------------------------------------------
# Proof-Carrying Patch (PCP) Bundle Builder & Independent Verifier
# ---------------------------------------------------------------------------


def _compute_bundle_hashes(
    schema_version: str,
    created_at: str,
    function: str,
    language: str,
    status: str,
    original_code: str,
    patched_code: str,
    unified_diff: str,
    original_bugs: List[Dict[str, Any]],
    pocs: List[Dict[str, Any]],
    proof: Dict[str, Any],
    summary: str,
) -> Dict[str, str]:
    source_sha256 = _sha256_canonical(original_code)
    patched_sha256 = _sha256_canonical(patched_code)
    diff_sha256 = _sha256_canonical(unified_diff)
    proof_payload_sha256 = _sha256_canonical(proof)
    envelope = {
        "schema_version": schema_version,
        "created_at": created_at,
        "function": function,
        "language": language,
        "status": status,
        "original_code": original_code,
        "patched_code": patched_code,
        "unified_diff": unified_diff,
        "original_bugs": original_bugs,
        "pocs": pocs,
        "proof": proof,
        "summary": summary,
        "source_sha256": source_sha256,
        "patched_sha256": patched_sha256,
        "diff_sha256": diff_sha256,
        "proof_payload_sha256": proof_payload_sha256,
    }
    bundle_sha256 = _sha256_canonical(envelope)
    return {
        "source_sha256": source_sha256,
        "patched_sha256": patched_sha256,
        "diff_sha256": diff_sha256,
        "proof_payload_sha256": proof_payload_sha256,
        "bundle_sha256": bundle_sha256,
    }


def build_pcp_bundle(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
    max_iterations: int = 8,
) -> Dict[str, Any]:
    """Build a SHA-256 signed Proof-Carrying Patch (PCP) certificate bundle with PoCs."""
    lang = _normalize_language(language)
    created_at = _utc_now_iso()
    max_iters = max(1, min(int(max_iterations), 32))

    mod_orig, orig_fn, orig_bugs, smt_before, sym_vectors = _analyze_source(
        code, lang, fn_name, max_paths=64
    )

    if orig_fn is None:
        parse_errs = list(mod_orig.parse_errors) if mod_orig else []
        detail = "; ".join(parse_errs) if parse_errs else (
            f"không tìm thấy hàm '{fn_name}'" if fn_name else "không tìm thấy hàm hợp lệ"
        )
        proof = {
            "engine": PCP_PROOF_ENGINE,
            "bugs_before": 0,
            "bugs_after": 0,
            "new_bugs_introduced": 0,
            "safe_cases_preserved": 0,
            "safe_cases_checked": 0,
            "mutation_score_before": 0.0,
            "mutation_score_after": 0.0,
            "cegis_iterations": 0,
            "smt_queries": int(smt_before),
            "strategy": "none",
        }
        summary = f"Không thể tạo chứng chỉ PCP ({lang}): {detail}."
        hashes = _compute_bundle_hashes(
            SCHEMA_VERSION,
            created_at,
            fn_name or "",
            lang,
            "ERROR",
            code,
            code,
            "",
            [],
            [],
            proof,
            summary,
        )
        return {
            "ok": False,
            "schema_version": SCHEMA_VERSION,
            "created_at": created_at,
            "function": fn_name or "",
            "language": lang,
            "status": "ERROR",
            "original_code": code,
            "patched_code": code,
            "unified_diff": "",
            "original_bugs": [],
            "pocs": [],
            "proof": proof,
            "hashes": hashes,
            "summary": summary,
        }

    target_name = orig_fn.name
    mut_before = run_mutation_testing(
        orig_fn, sym_vectors, max_mutants=40, gas_limit=3000
    )
    mutation_score_before = float(mut_before.mutation_score_pct)

    pocs = [
        generate_executable_poc(code, target_name, bug, language=lang)
        for bug in orig_bugs
    ]

    cegis_res = synthesize_verified_patch(
        code,
        language=lang,
        fn_name=target_name,
        max_iterations=max_iters,
    )

    cegis_iters = int(cegis_res.get("cegis_iterations", 0))
    patched_code = code
    unified_diff = ""
    bugs_after = len(orig_bugs)
    new_bugs_introduced = 0
    safe_cases_preserved = 0
    safe_cases_checked = 0
    mutation_score_after = mutation_score_before
    total_smt_queries = int(smt_before)
    strategy = "none"

    if not orig_bugs or cegis_res.get("status") == "ALREADY_CLEAN":
        status = "ALREADY_CLEAN"
        ok = True
        bugs_after = 0
        summary = (
            f"Hàm '{target_name}' ({lang}) đã sạch — không phát hiện lỗi nghiêm trọng. "
            f"Điểm đột biến nền: {mutation_score_before:.1f}%. Đã ký chứng chỉ PCP."
        )
    elif cegis_res.get("status") == "PATCHED_VERIFIED" and cegis_res.get("best_patch"):
        best = cegis_res["best_patch"]
        patched_code = str(best.get("patched_code", code))
        unified_diff = _build_unified_diff(code, patched_code, lang)
        strategy = str(best.get("strategy", "cegis"))
        safe_cases_preserved = int(best.get("preserved_safe_cases", 0))
        safe_cases_checked = int(best.get("checked_safe_cases", 0))
        cegis_cert = best.get("proof_certificate") or {}
        total_smt_queries += int(cegis_cert.get("smt_queries", 0))

        # Independent re-verification on patched code
        p_mod, p_fn, p_bugs, p_smt, p_vectors = _analyze_source(
            patched_code, lang, target_name, max_paths=64
        )
        total_smt_queries += int(p_smt)
        if p_fn is not None and not (p_mod and p_mod.parse_errors):
            bugs_after = len(p_bugs)
            new_bugs_introduced = _count_new_bugs(orig_bugs, p_bugs)
            mut_after = run_mutation_testing(
                p_fn, p_vectors, max_mutants=40, gas_limit=3000
            )
            mutation_score_after = float(mut_after.mutation_score_pct)
            if bugs_after == 0 and new_bugs_introduced == 0:
                status = "VERIFIED_PCP"
                ok = True
                summary = (
                    f"Đã cấp chứng chỉ PCP cho hàm '{target_name}' ({lang}): "
                    f"{len(orig_bugs)} -> 0 lỗi (chiến lược '{strategy}'), "
                    f"tạo {len(pocs)} PoC, bảo toàn {safe_cases_preserved}/{safe_cases_checked} ca an toàn, "
                    f"mutation {mutation_score_before:.1f}% -> {mutation_score_after:.1f}%."
                )
            else:
                status = "UNPATCHED"
                ok = False
                summary = (
                    f"Bản vá ứng viên cho hàm '{target_name}' chưa vượt qua tái kiểm chứng độc lập "
                    f"(còn {bugs_after} lỗi, phát sinh {new_bugs_introduced} lỗi mới)."
                )
        else:
            status = "UNPATCHED"
            ok = False
            patched_code = code
            unified_diff = ""
            bugs_after = len(orig_bugs)
            summary = (
                f"Không thể phân tích lại bản vá cho hàm '{target_name}'; giữ nguyên trạng thái UNPATCHED."
            )
    else:
        status = "UNPATCHED"
        ok = False
        summary = (
            f"Chưa tổng hợp được bản vá đã kiểm chứng cho hàm '{target_name}' ({lang}) "
            f"sau {cegis_iters} vòng CEGIS (còn {len(orig_bugs)} lỗi, đã tạo {len(pocs)} PoC)."
        )

    proof = {
        "engine": PCP_PROOF_ENGINE,
        "bugs_before": len(orig_bugs),
        "bugs_after": bugs_after,
        "new_bugs_introduced": new_bugs_introduced,
        "safe_cases_preserved": safe_cases_preserved,
        "safe_cases_checked": safe_cases_checked,
        "mutation_score_before": mutation_score_before,
        "mutation_score_after": mutation_score_after,
        "cegis_iterations": cegis_iters,
        "smt_queries": total_smt_queries,
        "strategy": strategy,
    }

    hashes = _compute_bundle_hashes(
        SCHEMA_VERSION,
        created_at,
        target_name,
        lang,
        status,
        code,
        patched_code,
        unified_diff,
        orig_bugs,
        pocs,
        proof,
        summary,
    )

    return {
        "ok": ok,
        "schema_version": SCHEMA_VERSION,
        "created_at": created_at,
        "function": target_name,
        "language": lang,
        "status": status,
        "original_code": code,
        "patched_code": patched_code,
        "unified_diff": unified_diff,
        "original_bugs": orig_bugs,
        "pocs": pocs,
        "proof": proof,
        "hashes": hashes,
        "summary": summary,
    }


def verify_pcp_bundle(bundle: Dict[str, Any]) -> Dict[str, Any]:
    """Verify SHA-256 hashes, diff consistency, and symbolic proof of a PCP bundle."""
    checks: List[Dict[str, Any]] = []
    tampered: List[str] = []

    def _flag(field_name: str) -> None:
        if field_name not in tampered:
            tampered.append(field_name)

    if not isinstance(bundle, dict):
        return {
            "ok": True,
            "valid": False,
            "tampered_fields": ["bundle"],
            "reverify_bugs_after": -1,
            "checks": [
                {
                    "name": "bundle_structure",
                    "passed": False,
                    "detail": "Gói PCP phải là JSON object (dict).",
                }
            ],
            "summary": "Gói PCP không hợp lệ: định dạng dữ liệu đầu vào không phải object.",
        }

    schema_version = str(bundle.get("schema_version", ""))
    schema_ok = schema_version == SCHEMA_VERSION
    checks.append(
        {
            "name": "schema_version",
            "passed": schema_ok,
            "detail": f"expected={SCHEMA_VERSION}, got={schema_version}",
        }
    )
    if not schema_ok:
        _flag("schema_version")

    created_at = str(bundle.get("created_at", ""))
    fn_name = str(bundle.get("function", ""))
    lang = _normalize_language(str(bundle.get("language", "python")))
    status = str(bundle.get("status", ""))
    original_code = bundle.get("original_code", "")
    patched_code = bundle.get("patched_code", "")
    unified_diff = bundle.get("unified_diff", "")
    original_bugs = bundle.get("original_bugs", [])
    pocs = bundle.get("pocs", [])
    proof = bundle.get("proof", {})
    summary_in = str(bundle.get("summary", ""))
    stored_hashes = bundle.get("hashes") if isinstance(bundle.get("hashes"), dict) else {}

    if not isinstance(original_code, str) or not isinstance(patched_code, str) or not isinstance(unified_diff, str):
        _flag("original_code" if not isinstance(original_code, str) else "patched_code")
        return {
            "ok": True,
            "valid": False,
            "tampered_fields": tampered,
            "reverify_bugs_after": -1,
            "checks": checks
            + [
                {
                    "name": "code_fields_type",
                    "passed": False,
                    "detail": "original_code, patched_code, unified_diff phải là chuỗi.",
                }
            ],
            "summary": "Gói PCP không hợp lệ: trường mã nguồn hoặc diff sai kiểu dữ liệu.",
        }

    if not isinstance(proof, dict):
        proof = {}
        _flag("proof")

    # 1. Recompute component & envelope SHA-256 hashes
    calc_source = _sha256_canonical(original_code)
    calc_patched = _sha256_canonical(patched_code)
    calc_diff = _sha256_canonical(unified_diff)
    calc_proof = _sha256_canonical(proof)

    for hash_key, expected in (
        ("source_sha256", calc_source),
        ("patched_sha256", calc_patched),
        ("diff_sha256", calc_diff),
        ("proof_payload_sha256", calc_proof),
    ):
        actual = str(stored_hashes.get(hash_key, ""))
        passed = actual == expected
        checks.append(
            {
                "name": hash_key,
                "passed": passed,
                "detail": "khớp" if passed else f"expected={expected[:16]}..., got={actual[:16]}...",
            }
        )
        if not passed:
            _flag(f"hashes.{hash_key}")

    # Envelope hash binds all fields + the stored component hashes
    envelope_for_check = {
        "schema_version": schema_version,
        "created_at": created_at,
        "function": fn_name,
        "language": str(bundle.get("language", "")),
        "status": status,
        "original_code": original_code,
        "patched_code": patched_code,
        "unified_diff": unified_diff,
        "original_bugs": original_bugs,
        "pocs": pocs,
        "proof": proof,
        "summary": summary_in,
        "source_sha256": str(stored_hashes.get("source_sha256", "")),
        "patched_sha256": str(stored_hashes.get("patched_sha256", "")),
        "diff_sha256": str(stored_hashes.get("diff_sha256", "")),
        "proof_payload_sha256": str(stored_hashes.get("proof_payload_sha256", "")),
    }
    calc_bundle = _sha256_canonical(envelope_for_check)
    actual_bundle = str(stored_hashes.get("bundle_sha256", ""))
    bundle_ok = actual_bundle == calc_bundle
    checks.append(
        {
            "name": "bundle_sha256",
            "passed": bundle_ok,
            "detail": "khớp" if bundle_ok else f"expected={calc_bundle[:16]}..., got={actual_bundle[:16]}...",
        }
    )
    if not bundle_ok:
        _flag("hashes.bundle_sha256")

    # 2. Unified diff consistency check
    expected_diff = _build_unified_diff(original_code, patched_code, lang)
    diff_consistent = expected_diff == unified_diff
    checks.append(
        {
            "name": "unified_diff_consistency",
            "passed": diff_consistent,
            "detail": (
                "unified_diff khớp chính xác giữa original_code và patched_code"
                if diff_consistent
                else "unified_diff không khớp với thay đổi thực tế giữa original_code và patched_code"
            ),
        }
    )
    if not diff_consistent:
        _flag("unified_diff")

    # 3. Independent IR + DPLL(T) symbolic re-verification on patched_code
    reverify_bugs_after = -1
    if status == "ERROR":
        reverify_ok = True
        reverify_bugs_after = 0
        reverify_detail = "Gói trạng thái ERROR — bỏ qua kiểm chứng hậu vá."
    else:
        p_mod, p_fn, p_bugs, _, _ = _analyze_source(
            patched_code, lang, fn_name or None, max_paths=64
        )
        if p_fn is None or (p_mod is not None and p_mod.parse_errors):
            reverify_ok = False
            reverify_bugs_after = -1
            reverify_detail = "Không thể lift/parse lại patched_code để kiểm chứng độc lập."
            _flag("patched_code")
        else:
            reverify_bugs_after = len(p_bugs)
            claimed_after = proof.get("bugs_after")
            if status in ("VERIFIED_PCP", "ALREADY_CLEAN"):
                if reverify_bugs_after == 0 and claimed_after == 0:
                    reverify_ok = True
                    reverify_detail = f"Tái kiểm chứng IR + SMT đạt 0 lỗi cho hàm '{p_fn.name}'."
                else:
                    reverify_ok = False
                    reverify_detail = (
                        f"Kỳ vọng 0 lỗi nhưng tái kiểm chứng phát hiện {reverify_bugs_after} lỗi "
                        f"(proof.bugs_after={claimed_after})."
                    )
                    if reverify_bugs_after != 0:
                        _flag("patched_code")
                    if claimed_after != reverify_bugs_after:
                        _flag("proof.bugs_after")
            else:
                if claimed_after == reverify_bugs_after:
                    reverify_ok = True
                    reverify_detail = (
                        f"Tái kiểm chứng UNPATCHED khớp số lỗi khai báo ({reverify_bugs_after})."
                    )
                else:
                    reverify_ok = False
                    reverify_detail = (
                        f"Số lỗi tái kiểm chứng ({reverify_bugs_after}) không khớp "
                        f"proof.bugs_after ({claimed_after})."
                    )
                    _flag("proof.bugs_after")

    checks.append(
        {
            "name": "symbolic_reverification",
            "passed": reverify_ok,
            "detail": reverify_detail,
        }
    )

    valid = len(tampered) == 0 and all(c["passed"] for c in checks)
    if valid:
        summary = (
            f"Chứng chỉ PCP hợp lệ cho hàm '{fn_name}' ({lang}): "
            f"toàn bộ 5 mã băm SHA-256 khớp, diff nhất quán, tái kiểm chứng còn {reverify_bugs_after} lỗi."
        )
    else:
        summary = (
            f"Chứng chỉ PCP KHÔNG HỢP LỆ cho hàm '{fn_name}' ({lang}): "
            f"phát hiện sai lệch tại {', '.join(tampered)} (tái kiểm chứng lỗi={reverify_bugs_after})."
        )

    return {
        "ok": True,
        "valid": valid,
        "tampered_fields": tampered,
        "reverify_bugs_after": reverify_bugs_after,
        "checks": checks,
        "summary": summary,
    }
