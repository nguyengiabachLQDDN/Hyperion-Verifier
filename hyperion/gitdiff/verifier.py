"""Kiểm chứng ngữ nghĩa cho Git Diff (Hàm Cũ vs Hàm Mới) và cài đặt Pre-Commit Hook Smart Gate."""

from pathlib import Path
import stat
import subprocess
import sys
import textwrap
from typing import Any, Dict, List, Optional, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.config import ROOT_DIR
from hyperion.equivalence.prover import prove_equivalence
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import IRFunction, IRModule
from hyperion.symbolic.engine import run_symbolic_execution

SUPPORTED_EXTS = {".py", ".ts", ".tsx", ".js", ".jsx"}
CRITICAL_BUG_KINDS = {"DIV_BY_ZERO", "BUFFER_OOB", "TAINT_REACHABLE", "ASSERTION_VIOLATION"}
MAX_FILE_BYTES = 512 * 1024


def _run_git(repo_dir: Path, args: List[str], timeout: int = 15) -> Tuple[int, str, str]:
    cmd = [
        "git",
        "-c",
        "core.quotepath=false",
        "-c",
        "safe.directory=*",
        "-C",
        str(repo_dir),
    ] + args
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except FileNotFoundError:
        return 127, "", "Không tìm thấy lệnh 'git' trong PATH."
    except subprocess.TimeoutExpired:
        return 124, "", "Lệnh git bị quá thời gian chờ."
    except Exception as exc:
        return 1, "", str(exc)


def _detect_lang(rel_path: str) -> Optional[str]:
    ext = Path(rel_path).suffix.lower()
    if ext == ".py":
        return "python"
    if ext in (".ts", ".tsx", ".js", ".jsx"):
        return "typescript"
    return None


def _lift_source(code: str, lang: str, rel_path: str) -> IRModule:
    stem = Path(rel_path).stem or "module"
    if lang == "typescript":
        return parse_ts_dsl_source(code, module_name=stem, source_file=rel_path)
    return lift_python_source(code, module_name=stem, source_file=rel_path)


def _git_show_file(repo_dir: Path, spec: str) -> Optional[str]:
    rc, out, _ = _run_git(repo_dir, ["show", spec])
    if rc != 0:
        return None
    if len(out.encode("utf-8", errors="ignore")) > MAX_FILE_BYTES:
        return None
    return out


def _read_working_file(repo_dir: Path, rel_path: str) -> Optional[str]:
    target = (repo_dir / rel_path).resolve()
    try:
        target.relative_to(repo_dir.resolve())
    except ValueError:
        return None
    if not target.exists() or not target.is_file():
        return None
    if target.stat().st_size > MAX_FILE_BYTES:
        return None
    try:
        return target.read_text(encoding="utf-8", errors="replace")
    except Exception:
        return None


def _parse_name_status(raw: str) -> List[Tuple[str, str, str]]:
    """Phân tích đầu ra `git diff --name-status` -> [(status, old_path, new_path)]."""
    entries: List[Tuple[str, str, str]] = []
    for line in raw.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split("\t")
        code = parts[0]
        if code.startswith(("R", "C")) and len(parts) >= 3:
            entries.append((code[0], parts[1], parts[2]))
        elif len(parts) >= 2:
            entries.append((code[0], parts[1], parts[1]))
    return entries


def _is_test_file(rel_path: str) -> bool:
    p = Path(rel_path)
    parts = {part.lower() for part in p.parts}
    name = p.name.lower()
    if "tests" in parts or "__tests__" in parts:
        return True
    return (
        name.startswith("test_")
        or name.endswith(("_test.py", ".test.ts", ".spec.ts", ".test.js", ".spec.js"))
    )


def _analyze_new_function(fn: IRFunction, is_test_file: bool = False) -> Dict[str, Any]:
    """Chạy tối ưu SSA + Abstract Interpretation + DPLL(T) Symbolic Execution cho một hàm mới/đã sửa."""
    cloned = fn.clone()
    optimize_function_ssa(cloned)
    cfg = compute_cfg_analysis(cloned)
    ai = run_abstract_interpretation(cloned, cfg)
    sym = run_symbolic_execution(cloned, max_paths=64)
    allowed_kinds = CRITICAL_BUG_KINDS - ({"ASSERTION_VIOLATION"} if is_test_file else set())
    critical = [
        c.to_dict() for c in sym.counterexamples if c.kind in allowed_kinds
    ]
    return {
        "critical_bugs": critical,
        "dead_branches": list(sym.dead_branches),
        "ai_findings": [f.to_dict() for f in ai.findings],
        "paths_explored": sym.paths_explored,
        "smt_queries": sym.smt_queries,
    }


def _build_markdown_report(result: Dict[str, Any]) -> str:
    verdict_icon = "PASS" if result["passed"] else "BLOCKED"
    gate_label = "Strict Gate (chặn lỗi nghiêm trọng + đổi hành vi)" if result["strict"] else "Smart Gate (chặn lỗi nghiêm trọng, cảnh báo đổi hành vi)"
    lines = [
        f"## Báo cáo Kiểm chứng Semantic Git Diff — HYPERION [{verdict_icon}]",
        "",
        f"- **Kho mã nguồn**: `{result['repo_path']}`",
        f"- **Chế độ so sánh**: `{result['diff_spec']}` | **Chính sách**: {gate_label}",
        f"- **Tổng quan**: `{result['totals']['files_scanned']}` tệp | `{result['totals']['functions_checked']}` hàm | "
        f"`{result['totals']['equivalent']}` tương đương | `{result['totals']['non_equivalent']}` đổi hành vi | "
        f"`{result['totals']['critical_bugs']}` lỗi nghiêm trọng | `{result['totals']['dead_branches']}` nhánh chết UNSAT",
        "",
    ]

    if not result["functions"]:
        lines.append("_Không có hàm Python/TypeScript nào thay đổi trong phạm vi git diff hiện tại._")
        return "\n".join(lines)

    lines.append("| Tệp | Hàm | Ngữ nghĩa | Lỗi nghiêm trọng | Nhánh chết UNSAT | Ghi chú / Phản ví dụ |")
    lines.append("| :--- | :--- | :--- | :---: | :---: | :--- |")
    for item in result["functions"]:
        notes: List[str] = []
        if item.get("counterexample"):
            cx = item["counterexample"]
            notes.append(f"Lệch tại `{cx.get('inputs', {})}` (cũ={cx.get('old_value')}, mới={cx.get('new_value')})")
        for bug in item.get("critical_bugs", [])[:2]:
            notes.append(f"`{bug['kind']}` D{bug['line']} với `{bug.get('inputs', {})}`")
        if item.get("dead_branches"):
            notes.append(f"{len(item['dead_branches'])} nhánh UNSAT")
        note_str = "; ".join(notes) if notes else item.get("summary", "An toàn")
        lines.append(
            f"| `{item['file']}` | `{item['function']}` | `{item['semantic_status']}` | "
            f"{len(item.get('critical_bugs', []))} | {len(item.get('dead_branches', []))} | {note_str} |"
        )
    return "\n".join(lines)


def verify_git_diff(
    repo_path: str = ".",
    mode: str = "working",
    base_ref: str = "HEAD",
    head_ref: str = "",
    strict: bool = False,
    max_files: int = 25,
) -> Dict[str, Any]:
    """Phân tích ngữ nghĩa các hàm Python/TypeScript bị thay đổi trong git diff.

    mode:
      - "working": so sánh HEAD với working tree hiện tại (gồm cả tệp đã stage và chưa stage).
      - "staged": so sánh HEAD với staging area (dùng cho git pre-commit hook).
      - "range": so sánh `base_ref..head_ref`.
    """
    repo_dir = Path(repo_path or ".").resolve()
    if not repo_dir.exists() or not repo_dir.is_dir():
        return {
            "ok": False,
            "passed": False,
            "strict": bool(strict),
            "repo_path": str(repo_dir),
            "diff_spec": mode,
            "error": f"Không tìm thấy thư mục kho mã nguồn: {repo_dir}",
            "summary": f"Không tìm thấy thư mục kho mã nguồn: {repo_dir}",
            "totals": {
                "files_scanned": 0,
                "functions_checked": 0,
                "equivalent": 0,
                "non_equivalent": 0,
                "added": 0,
                "deleted": 0,
                "critical_bugs": 0,
                "dead_branches": 0,
            },
            "functions": [],
            "markdown_report": "",
        }

    rc_top, top_out, top_err = _run_git(repo_dir, ["rev-parse", "--show-toplevel"])
    if rc_top != 0:
        err_msg = f"Thư mục '{repo_dir}' không phải là một kho Git hợp lệ ({top_err.strip()})."
        return {
            "ok": False,
            "passed": False,
            "strict": bool(strict),
            "repo_path": str(repo_dir),
            "diff_spec": mode,
            "error": err_msg,
            "summary": err_msg,
            "totals": {
                "files_scanned": 0,
                "functions_checked": 0,
                "equivalent": 0,
                "non_equivalent": 0,
                "added": 0,
                "deleted": 0,
                "critical_bugs": 0,
                "dead_branches": 0,
            },
            "functions": [],
            "markdown_report": "",
        }
    git_root = Path(top_out.strip()).resolve()

    # Kiểm tra repo đã có commit HEAD chưa (trường hợp commit đầu tiên khi pre-commit chạy)
    rc_head, _, _ = _run_git(git_root, ["rev-parse", "--verify", "HEAD"])
    has_head = rc_head == 0

    norm_mode = mode if mode in ("working", "staged", "range") else "working"
    if norm_mode == "range":
        b_ref = base_ref.strip() or "HEAD~1"
        h_ref = head_ref.strip() or "HEAD"
        diff_spec = f"{b_ref}..{h_ref}"
        rc_diff, diff_out, diff_err = _run_git(git_root, ["diff", "--name-status", diff_spec])
    elif norm_mode == "staged":
        diff_spec = "HEAD -> staged" if has_head else "(empty) -> staged"
        if has_head:
            rc_diff, diff_out, diff_err = _run_git(git_root, ["diff", "--cached", "--name-status", "HEAD"])
        else:
            rc_diff, diff_out, diff_err = _run_git(git_root, ["diff", "--cached", "--name-status"])
    else:
        diff_spec = "HEAD -> working" if has_head else "(untracked/staged)"
        if has_head:
            rc_diff, diff_out, diff_err = _run_git(git_root, ["diff", "--name-status", "HEAD"])
        else:
            rc_diff, diff_out, diff_err = _run_git(git_root, ["diff", "--cached", "--name-status"])

    if rc_diff != 0:
        err_msg = f"Không thể đọc git diff ({diff_spec}): {diff_err.strip()}"
        return {
            "ok": False,
            "passed": False,
            "strict": bool(strict),
            "repo_path": str(git_root),
            "diff_spec": diff_spec,
            "error": err_msg,
            "summary": err_msg,
            "totals": {
                "files_scanned": 0,
                "functions_checked": 0,
                "equivalent": 0,
                "non_equivalent": 0,
                "added": 0,
                "deleted": 0,
                "critical_bugs": 0,
                "dead_branches": 0,
            },
            "functions": [],
            "markdown_report": "",
        }

    changed_entries = _parse_name_status(diff_out)
    filtered = [
        (st, old_p, new_p)
        for st, old_p, new_p in changed_entries
        if _detect_lang(new_p) is not None or _detect_lang(old_p) is not None
    ][:max(1, min(int(max_files), 100))]

    totals = {
        "files_scanned": 0,
        "functions_checked": 0,
        "equivalent": 0,
        "non_equivalent": 0,
        "added": 0,
        "deleted": 0,
        "critical_bugs": 0,
        "dead_branches": 0,
    }
    fn_reports: List[Dict[str, Any]] = []
    warnings: List[str] = []

    for status_code, old_path, new_path in filtered:
        lang = _detect_lang(new_path) or _detect_lang(old_path)
        if lang is None:
            continue
        totals["files_scanned"] += 1

        old_src: Optional[str] = None
        new_src: Optional[str] = None

        if norm_mode == "range":
            b_ref = base_ref.strip() or "HEAD~1"
            h_ref = head_ref.strip() or "HEAD"
            if status_code != "A":
                old_src = _git_show_file(git_root, f"{b_ref}:{old_path}")
            if status_code != "D":
                new_src = _git_show_file(git_root, f"{h_ref}:{new_path}")
        elif norm_mode == "staged":
            if has_head and status_code != "A":
                old_src = _git_show_file(git_root, f"HEAD:{old_path}")
            if status_code != "D":
                new_src = _git_show_file(git_root, f":0:{new_path}")
        else:
            if has_head and status_code != "A":
                old_src = _git_show_file(git_root, f"HEAD:{old_path}")
            if status_code != "D":
                new_src = _read_working_file(git_root, new_path)

        old_mod = _lift_source(old_src, lang, old_path) if old_src else None
        new_mod = _lift_source(new_src, lang, new_path) if new_src else None
        old_fns = {f.name: f for f in (old_mod.functions if old_mod else [])}
        new_fns = {f.name: f for f in (new_mod.functions if new_mod else [])}

        # Kiểm tra các hàm có ở phiên bản mới
        is_test = _is_test_file(new_path)
        for fname, nfn in new_fns.items():
            ofn = old_fns.get(fname)
            # Bỏ qua hàm không đổi mã nguồn nguyên văn
            if ofn is not None and ofn.source_code.strip() == nfn.source_code.strip():
                continue

            totals["functions_checked"] += 1
            new_analysis = _analyze_new_function(nfn, is_test_file=is_test)
            crit_bugs = new_analysis["critical_bugs"]
            dead_brs = new_analysis["dead_branches"]
            totals["critical_bugs"] += len(crit_bugs)
            totals["dead_branches"] += len(dead_brs)

            if ofn is None:
                totals["added"] += 1
                fn_reports.append(
                    {
                        "file": new_path,
                        "language": lang,
                        "function": fname,
                        "semantic_status": "ADDED",
                        "equivalent": None,
                        "summary": f"Hàm mới được thêm ({len(crit_bugs)} lỗi nghiêm trọng, {len(dead_brs)} nhánh chết UNSAT).",
                        "counterexample": None,
                        "critical_bugs": crit_bugs,
                        "dead_branches": dead_brs,
                        "smt_queries": new_analysis["smt_queries"],
                    }
                )
            else:
                short_name = fname.split(".")[-1]
                old_snippet = textwrap.dedent(ofn.source_code)
                new_snippet = textwrap.dedent(nfn.source_code)
                if lang == "typescript" and "." in fname and not old_snippet.lstrip().startswith(("function ", "export ", "async function ")):
                    old_snippet = f"class _C {{\n{old_snippet}\n}}\n"
                    new_snippet = f"class _C {{\n{new_snippet}\n}}\n"
                    eq_fn = f"_C.{short_name}"
                else:
                    eq_fn = short_name
                eq = prove_equivalence(
                    old_snippet,
                    new_snippet,
                    language=lang,
                    old_fn=eq_fn,
                    new_fn=eq_fn,
                )
                sem_status = eq.get("status", "UNKNOWN")
                if sem_status == "EQUIVALENT":
                    totals["equivalent"] += 1
                elif sem_status == "NON_EQUIVALENT":
                    totals["non_equivalent"] += 1
                fn_reports.append(
                    {
                        "file": new_path,
                        "language": lang,
                        "function": fname,
                        "semantic_status": sem_status,
                        "equivalent": eq.get("equivalent"),
                        "summary": eq.get("summary", ""),
                        "counterexample": eq.get("counterexample"),
                        "critical_bugs": crit_bugs,
                        "dead_branches": dead_brs,
                        "smt_queries": int(eq.get("smt_queries", 0)) + int(new_analysis["smt_queries"]),
                    }
                )

        # Ghi nhận các hàm bị xóa
        for fname in old_fns:
            if fname not in new_fns:
                totals["deleted"] += 1
                fn_reports.append(
                    {
                        "file": old_path,
                        "language": lang,
                        "function": fname,
                        "semantic_status": "DELETED",
                        "equivalent": None,
                        "summary": "Hàm đã bị xóa trong phiên bản mới.",
                        "counterexample": None,
                        "critical_bugs": [],
                        "dead_branches": [],
                        "smt_queries": 0,
                    }
                )

    blocked_reasons: List[str] = []
    if totals["critical_bugs"] > 0:
        blocked_reasons.append(f"Phát hiện {totals['critical_bugs']} lỗi nghiêm trọng có phản ví dụ thực thi")
    if strict and totals["non_equivalent"] > 0:
        blocked_reasons.append(f"Chế độ khắt khe: phát hiện {totals['non_equivalent']} hàm thay đổi hành vi (NON_EQUIVALENT)")
    elif totals["non_equivalent"] > 0:
        warnings.append(f"Cảnh báo: {totals['non_equivalent']} hàm thay đổi hành vi so với bản gốc (NON_EQUIVALENT).")
    if totals["dead_branches"] > 0:
        warnings.append(f"Cảnh báo: phát hiện {totals['dead_branches']} nhánh code chết (UNSAT).")

    passed = len(blocked_reasons) == 0
    if passed:
        summary = (
            f"ĐẠT CHUẨN ({'Strict Gate' if strict else 'Smart Gate'}): kiểm tra {totals['functions_checked']} hàm trên "
            f"{totals['files_scanned']} tệp — {totals['equivalent']} tương đương, {totals['non_equivalent']} đổi hành vi, "
            f"0 lỗi nghiêm trọng."
        )
    else:
        summary = "BỊ CHẶN: " + "; ".join(blocked_reasons) + "."

    result: Dict[str, Any] = {
        "ok": True,
        "passed": passed,
        "strict": bool(strict),
        "repo_path": str(git_root),
        "diff_spec": diff_spec,
        "summary": summary,
        "blocked_reasons": blocked_reasons,
        "warnings": warnings,
        "totals": totals,
        "functions": fn_reports,
    }
    result["markdown_report"] = _build_markdown_report(result)
    return result


def install_pre_commit_hook(
    repo_path: str, strict: bool = False, force: bool = False
) -> Dict[str, Any]:
    """Cài đặt portable `.git/hooks/pre-commit` gọi HYPERION kiểm chứng Semantic Git Diff."""
    repo_dir = Path(repo_path).resolve()
    rc, top_out, top_err = _run_git(repo_dir, ["rev-parse", "--show-toplevel"])
    if rc != 0:
        return {
            "ok": False,
            "error": f"Không phải kho Git hợp lệ: {top_err.strip() or repo_dir}",
        }
    git_root = Path(top_out.strip()).resolve()
    hooks_dir = git_root / ".git" / "hooks"
    hooks_dir.mkdir(parents=True, exist_ok=True)
    hook_file = hooks_dir / "pre-commit"

    if hook_file.exists() and not force:
        existing = hook_file.read_text(encoding="utf-8", errors="ignore")
        if "HYPERION_PRE_COMMIT_HOOK" not in existing:
            return {
                "ok": False,
                "hook_path": str(hook_file),
                "error": "Đã tồn tại pre-commit hook khác. Dùng thêm cờ --force để ghi đè an toàn.",
            }

    main_py = (ROOT_DIR / "main.py").resolve().as_posix()
    py_exe = Path(sys.executable).resolve().as_posix()
    strict_arg = " --strict" if strict else ""

    script = (
        "#!/bin/sh\n"
        "# HYPERION_PRE_COMMIT_HOOK — Cổng kiểm chứng toán học Smart Gate\n"
        f'PY_BIN="{py_exe}"\n'
        'if [ ! -x "$PY_BIN" ]; then PY_BIN="python"; fi\n'
        f'exec "$PY_BIN" "{main_py}" --verify-git-diff --repo "." --staged{strict_arg}\n'
    )
    hook_file.write_text(script, encoding="utf-8", newline="\n")
    try:
        mode = hook_file.stat().st_mode
        hook_file.chmod(mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    except Exception:
        pass

    return {
        "ok": True,
        "hook_path": str(hook_file),
        "strict": bool(strict),
        "message": (
            f"Đã cài đặt HYPERION pre-commit hook ({'Strict Gate' if strict else 'Smart Gate'}) tại: {hook_file}"
        ),
    }
