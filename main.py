"""Điểm khởi chạy chính của HYPERION: Web Studio, Benchmark đa nhân & Công cụ kiểm chứng CLI."""

import argparse
import json
import multiprocessing
from pathlib import Path
import sys
import threading
from typing import Any, Dict, List, Optional
import webbrowser

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.analysis.octagon import analyze_octagon_source
from hyperion.autofix import synthesize_verified_patch
from hyperion.config import RunConfig, SafetyConfig
from hyperion.equivalence.cross_lang import prove_cross_language_equivalence
from hyperion.equivalence.prover import prove_equivalence
from hyperion.frontends.c_lifter import lift_c_source
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.frontends.wasm_lifter import (
    build_demo_wasm_modules,
    inspect_wasm_bytes,
    lift_wasm_bytes,
)
from hyperion.fuzzer import run_concolic_fuzz
from hyperion.gitdiff.verifier import install_pre_commit_hook, verify_git_diff
from hyperion.hardware.telemetry import set_worker_low_priority
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import IRModule
from hyperion.mcp.server import generate_mcp_config, run_stdio_server
from hyperion.mutation.engine import IRInterpreter, kill_surviving_mutants
from hyperion.orchestrator.coordinator import HyperionOrchestrator
from hyperion.pcp import build_pcp_bundle, verify_pcp_bundle
from hyperion.security import build_sarif_report, scan_project_security
from hyperion.server.app import _append_killer_witness_tests, create_server
from hyperion.symbolic.engine import replay_function_trace, run_symbolic_execution
from hyperion.testgen.generator import generate_all_frameworks


def _configure_utf8_io() -> None:
    for stream in (sys.stdout, sys.stderr):
        try:
            if hasattr(stream, "reconfigure"):
                stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


def _detect_lang(file_path: Path, explicit_lang: str) -> str:
    if explicit_lang:
        return explicit_lang
    ext = file_path.suffix.lower()
    if ext in (".ts", ".tsx", ".js", ".jsx"):
        return "typescript"
    if ext in (".c", ".h"):
        return "c"
    if ext == ".wasm":
        return "wasm"
    return "python"


def _read_source_or_exit(raw_path: str) -> tuple[Path, str]:
    p = Path(raw_path)
    if not p.exists() or not p.is_file():
        print(f"[HYPERION LỖI] Không tìm thấy tệp mã nguồn: {raw_path}", file=sys.stderr)
        raise SystemExit(1)
    try:
        return p, p.read_text(encoding="utf-8")
    except Exception as exc:
        print(f"[HYPERION LỖI] Không thể đọc tệp mã nguồn '{raw_path}': {exc}", file=sys.stderr)
        raise SystemExit(1)


def _lift_file(path: Path, code: str, lang: str) -> IRModule:
    if lang == "typescript":
        return parse_ts_dsl_source(code, module_name=path.stem, source_file=str(path))
    if lang == "c":
        return lift_c_source(code, module_name=path.stem, source_file=str(path))
    if lang == "wasm":
        return lift_wasm_bytes(path.read_bytes(), module_name=path.stem, source_file=str(path))
    return lift_python_source(code, module_name=path.stem, source_file=str(path))


def run_gen_tests_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.gen_tests)
    lang = _detect_lang(path, args.lang)
    mod = _lift_file(path, code, lang)

    suites: List[Dict[str, Any]] = []
    for fn in mod.functions:
        optimize_function_ssa(fn)
        sym = run_symbolic_execution(fn, max_paths=64)
        km = kill_surviving_mutants(fn, sym.synthesized_test_vectors, max_mutants=60, gas_limit=4000)
        base = generate_all_frameworks(fn, symbolic_res=sym, extra_vectors=km.witness_vectors)
        suite = _append_killer_witness_tests(base, fn, km.kill_witnesses)
        suites.append(suite)

    if args.json_out:
        print(json.dumps({"parse_errors": mod.parse_errors, "functions": suites}, indent=2, ensure_ascii=False))
        return 0

    print(f"[HYPERION] Đã sinh bộ unit test ({args.framework}) cho {len(suites)} hàm trong '{path.name}':")
    for s in suites:
        print(f"\n--- Hàm: {s['function']} ({len(s['cases'])} trường hợp kiểm thử) ---")
        print(s.get(args.framework, s["pytest"]))
    return 0


def run_prove_equiv_cli(args: argparse.Namespace) -> int:
    p_old, code_old = _read_source_or_exit(args.prove_equiv[0])
    p_new, code_new = _read_source_or_exit(args.prove_equiv[1])
    lang = _detect_lang(p_old, args.lang)
    res = prove_equivalence(code_old, code_new, language=lang)

    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0

    print("=== KẾT QUẢ KIỂM CHỨNG TƯƠNG ĐƯƠNG NGỮ NGHĨA (HYPERION) ===")
    print(f"Hàm cũ / Hàm mới : {res['old_function']} <-> {res['new_function']}")
    print(f"Trạng thái       : {res['status']} (Tương đương: {'CÓ' if res['equivalent'] else 'KHÔNG'})")
    print(f"Tóm tắt          : {res['summary']}")
    print(f"Đường chạy / SMT : {res['paths_checked']} cặp đường chạy | {res['smt_queries']} truy vấn DPLL(T)")
    if res.get("counterexample"):
        print(f"Phản ví dụ       : {json.dumps(res['counterexample'], ensure_ascii=False)}")
    return 0


def run_kill_mutants_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.kill_mutants)
    lang = _detect_lang(path, args.lang)
    mod = _lift_file(path, code, lang)
    if not mod.functions:
        print(f"[HYPERION LỖI] Không tìm thấy hàm hợp lệ trong '{path}'.", file=sys.stderr)
        return 1

    fn = mod.functions[0]
    optimize_function_ssa(fn)
    sym = run_symbolic_execution(fn, max_paths=64)
    mut = kill_surviving_mutants(fn, sym.synthesized_test_vectors, max_mutants=60, gas_limit=4000)
    base_tests = generate_all_frameworks(fn, symbolic_res=sym, extra_vectors=sym.synthesized_test_vectors)
    appended = _append_killer_witness_tests(base_tests, fn, mut.kill_witnesses)

    payload = {
        "function": fn.name,
        "language": fn.source_lang,
        "initial_survived": mut.initial_survived,
        "newly_killed": mut.newly_killed,
        "remaining_survived": mut.survived,
        "new_score_pct": mut.mutation_score_pct,
        "kill_witnesses": mut.kill_witnesses,
        "mutation": {
            "total": mut.total_mutants,
            "killed": mut.killed,
            "survived": mut.survived,
            "initial_survived": mut.initial_survived,
            "newly_killed": mut.newly_killed,
            "score_pct": mut.mutation_score_pct,
            "vm_steps": mut.total_vm_steps,
            "records": [r.to_dict() for r in mut.records],
        },
        "appended_tests": appended,
    }
    if args.json_out:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    print("=== KẾT QUẢ DIỆT MUTANT SỐNG SÓT BẰNG SMT DPLL(T) ===")
    print(f"Hàm phân tích     : {fn.name}")
    print(f"Tổng đột biến     : {mut.total_mutants} | Sống sót ban đầu: {mut.initial_survived}")
    print(f"Đã tiêu diệt thêm : {mut.newly_killed} | Còn sống: {mut.survived} | Điểm mới: {mut.mutation_score_pct}%")
    for w in mut.kill_witnesses:
        print(f"  - Đột biến #{w['mutant_id']} ({w['operator']} dòng {w['line']}): đầu vào {w['witness_inputs']}")
    return 0


def run_dead_branches_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.dead_branches)
    lang = _detect_lang(path, args.lang)
    mod = _lift_file(path, code, lang)

    fn_results: List[Dict[str, Any]] = []
    for fn in mod.functions:
        optimize_function_ssa(fn)
        sym = run_symbolic_execution(fn, max_paths=80)
        fn_results.append(
            {
                "function": fn.name,
                "language": fn.source_lang,
                "dead_branches": sym.dead_branches,
            }
        )

    if args.json_out:
        print(json.dumps({"parse_errors": mod.parse_errors, "functions": fn_results}, indent=2, ensure_ascii=False))
        return 0

    print(f"=== KẾT QUẢ PHÁT HIỆN NHÁNH CODE CHẾT (UNSAT) CHO '{path.name}' ===")
    for item in fn_results:
        dbs = item["dead_branches"]
        print(f"Hàm {item['function']}: phát hiện {len(dbs)} nhánh chết (UNSAT).")
        for db in dbs:
            print(f"  - Khối B{db['block_id']} -> B{db['target_block_id']} (dòng {db['line']}): {db['reason']}")
    return 0


def run_trace_replay_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.trace_replay)
    try:
        inputs = json.loads(args.inputs)
    except Exception:
        print("[HYPERION LỖI] Chuỗi JSON đầu vào (--inputs) không hợp lệ.", file=sys.stderr)
        return 1
    if not isinstance(inputs, dict):
        print("[HYPERION LỖI] Tham số --inputs phải là một đối tượng JSON (ví dụ: '{\"x\": 0}').", file=sys.stderr)
        return 1

    lang = _detect_lang(path, args.lang)
    mod = _lift_file(path, code, lang)
    if not mod.functions:
        print(f"[HYPERION LỖI] Không tìm thấy hàm hợp lệ trong '{path}'.", file=sys.stderr)
        return 1

    fn = mod.functions[0]
    optimize_function_ssa(fn)
    cfg = compute_cfg_analysis(fn)
    ai = run_abstract_interpretation(fn, cfg)
    vm_out = IRInterpreter(gas_limit=2000).execute(fn, inputs)
    steps = replay_function_trace(fn, inputs, intervals=ai.intervals, gas_limit=2000)

    payload = {
        "function": fn.name,
        "language": fn.source_lang,
        "inputs": inputs,
        "outcome": {
            "status": vm_out.status,
            "return_value": vm_out.return_value,
            "steps": vm_out.steps,
            "error": vm_out.error,
        },
        "trace_steps": steps,
    }
    if args.json_out:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    print(f"=== TUA TỪNG BƯỚC ĐƯỜNG CHẠY THỰC THI CHO HÀM '{fn.name}' ===")
    print(f"Đầu vào  : {json.dumps(inputs, ensure_ascii=False)}")
    print(f"Kết quả  : {vm_out.status} | Giá trị trả về: {vm_out.return_value} | Lỗi: {vm_out.error or 'không'}")
    for st in steps:
        print(f"  Bước {st['step']} [B{st['block_id']} {st['block_label']} | D{st['line']}]: {st['instruction']} | Biến={st['vars']} ({st['event']})")
    return 0


def run_verify_git_diff_cli(args: argparse.Namespace) -> int:
    mode = "staged" if args.staged else ("range" if args.head else "working")
    res = verify_git_diff(
        repo_path=args.repo,
        mode=mode,
        base_ref=args.base,
        head_ref=args.head,
        strict=args.strict,
    )
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    elif args.markdown:
        print(res.get("markdown_report") or res.get("summary", ""))
    else:
        print("=== KIỂM CHỨNG SEMANTIC GIT DIFF (HYPERION) ===")
        print(f"Kho mã nguồn : {res.get('repo_path')}")
        print(f"Phạm vi diff : {res.get('diff_spec')}")
        print(f"Kết luận     : {res.get('summary')}")
        for w in res.get("warnings", []):
            print(f"  [CẢNH BÁO] {w}")
        for item in res.get("functions", []):
            print(
                f"  - {item['file']} :: {item['function']} -> {item['semantic_status']} "
                f"(lỗi={len(item.get('critical_bugs', []))}, nhánh chết={len(item.get('dead_branches', []))})"
            )
            if item.get("counterexample"):
                print(f"      Phản ví dụ lệch: {json.dumps(item['counterexample'], ensure_ascii=False)}")
            for bug in item.get("critical_bugs", [])[:3]:
                print(f"      [{bug['kind']}] Dòng {bug['line']}: {bug['description']} | Đầu vào: {bug.get('inputs', {})}")
    if not res.get("ok"):
        return 1
    return 0 if res.get("passed") else 2


def run_install_hook_cli(args: argparse.Namespace) -> int:
    res = install_pre_commit_hook(args.install_hook, strict=args.strict, force=args.force)
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    elif res.get("ok"):
        print(f"[HYPERION] {res['message']}")
    else:
        print(f"[HYPERION LỖI] {res.get('error', 'Không thể cài hook.')}", file=sys.stderr)
    return 0 if res.get("ok") else 1


def run_print_mcp_config_cli(args: argparse.Namespace) -> int:
    cfg = generate_mcp_config(args.print_mcp_config, port=args.port)
    if args.json_out:
        print(json.dumps(cfg, indent=2, ensure_ascii=False))
    else:
        print(f"# Cấu hình HYPERION MCP cho {cfg['title']}")
        print(cfg["snippet"])
    return 0


def run_auto_patch_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.auto_patch)
    lang = _detect_lang(path, args.lang)
    res = synthesize_verified_patch(
        code,
        language=lang,
        fn_name=args.fn or None,
    )
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    print("=== KẾT QUẢ TỰ VÁ LỖI ĐÃ KIỂM CHỨNG CEGIS (HYPERION) ===")
    print(f"Tệp / Hàm         : {path.name} :: {res.get('function') or '<none>'}")
    print(f"Ngôn ngữ          : {res.get('language', lang)}")
    print(f"Trạng thái        : {res.get('status')}")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    print(
        f"Lỗi ban đầu       : {len(res.get('original_bugs', []))} | "
        f"Vòng CEGIS: {res.get('cegis_iterations', 0)} | "
        f"Ứng viên đã thử: {res.get('candidates_tested', 0)}"
    )
    best = res.get("best_patch")
    if isinstance(best, dict):
        cert = best.get("proof_certificate", {})
        print(f"\n--- Chứng chỉ kiểm chứng ({best.get('patch_id')}: {best.get('title')}) ---")
        print(
            f"Chiến lược        : {best.get('strategy')} | "
            f"Đã xác minh: {'CÓ' if best.get('verified') else 'KHÔNG'}"
        )
        print(
            f"Lỗi trước -> sau  : {cert.get('target_bugs_before', len(res.get('original_bugs', [])))} -> "
            f"{cert.get('target_bugs_after', len(best.get('remaining_bugs', [])))} | "
            f"Lỗi mới: {best.get('new_bugs_introduced', 0)}"
        )
        print(
            f"Bảo toàn ca sạch  : {best.get('preserved_safe_cases', 0)}/{best.get('checked_safe_cases', 0)} | "
            f"Truy vấn SMT: {cert.get('smt_queries', 0)}"
        )
        if best.get("unified_diff"):
            print("\n--- Diff hợp nhất ---")
            print(best["unified_diff"])
        if best.get("patched_code"):
            print("\n--- Mã nguồn đã vá ---")
            print(best["patched_code"])
    return 0 if res.get("ok") else 1


def run_scan_security_cli(args: argparse.Namespace) -> int:
    max_files = max(1, min(int(args.max_files), 500))
    res = scan_project_security(
        target_path=args.scan_security,
        max_files=max_files,
        include_tests=bool(args.include_tests),
    )
    if args.sarif_out:
        sarif_doc = build_sarif_report(res)
        out_path = Path(args.sarif_out)
        try:
            if out_path.parent and str(out_path.parent) not in ("", "."):
                out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False), encoding="utf-8")
        except Exception as exc:
            print(f"[HYPERION LỖI] Không thể ghi tệp SARIF '{args.sarif_out}': {exc}", file=sys.stderr)
            return 1

    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1

    stats = res.get("stats", {})
    print("=== KẾT QUẢ QUÉT BẢO MẬT & CHUỖI TAINT LIÊN HÀM (HYPERION) ===")
    print(f"Mục tiêu quét     : {res.get('target_path', args.scan_security)}")
    print(f"Tệp / Hàm         : {res.get('files_scanned', 0)} tệp | {res.get('functions_indexed', 0)} hàm")
    print(f"Kết luận          : {res.get('summary', '')}")
    print(
        f"Đồ thị gọi        : {stats.get('nodes', 0)} nút | {stats.get('edges', 0)} cạnh | "
        f"{stats.get('tainted_edges', 0)} cạnh taint | {stats.get('multi_hop_flows', 0)} luồng nhiều bước"
    )
    print(
        f"Cảnh báo          : {stats.get('critical_findings', 0)} nghiêm trọng | "
        f"{stats.get('warning_findings', 0)} cảnh báo | tổng {stats.get('total_findings', 0)}"
    )
    if args.sarif_out:
        print(f"Báo cáo SARIF     : đã ghi tại '{args.sarif_out}'")
    findings = res.get("findings", [])
    for item in findings[:15]:
        chain = " -> ".join(item.get("call_chain", []))
        print(
            f"  - [{item.get('severity', '?')}] {item.get('rule_id', '')} ({item.get('cwe', '')}) "
            f"{item.get('file', '')}:{item.get('line', 0)} — {item.get('message', '')}"
        )
        if chain:
            print(f"      Chuỗi gọi: {chain}")
    if len(findings) > 15:
        print(f"  ... còn {len(findings) - 15} phát hiện khác (dùng --json hoặc --sarif-out để xem đầy đủ).")
    return 0 if res.get("ok") else 1


def run_concolic_fuzz_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.concolic_fuzz)
    lang = _detect_lang(path, args.lang)
    res = run_concolic_fuzz(
        code,
        language=lang,
        fn_name=args.fn or None,
        max_iterations=max(1, int(args.iterations)),
        smt_budget=max(0, int(args.smt_budget)),
    )
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    print("=== KẾT QUẢ CONCOLIC HYBRID FUZZING (HYPERION ULTRA) ===")
    print(f"Tệp / Hàm         : {path.name} :: {res.get('function') or '<none>'}")
    print(f"Độ phủ cạnh CFG   : {res.get('covered_edges', 0)}/{res.get('total_edges', 0)} ({res.get('coverage_pct', 0)}%)")
    print(f"Truy vấn SMT      : {res.get('smt_queries', 0)} (giải thành công: {res.get('smt_solved', 0)})")
    print(f"Lỗi phát hiện     : {len(res.get('crashes', []))}")
    for c in res.get("crashes", [])[:10]:
        print(f"  - [{c.get('kind')}] Dòng {c.get('line', 0)}: đầu vào {c.get('inputs', {})} ({c.get('error', '')})")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    return 0 if res.get("ok") else 1


def run_octagon_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.octagon)
    lang = _detect_lang(path, args.lang)
    res = analyze_octagon_source(code, language=lang, fn_name=args.fn or None)
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    cmp_info = res.get("interval_vs_octagon", {})
    print("=== KẾT QUẢ PHÂN TÍCH QUAN HỆ OCTAGON DBM (HYPERION ULTRA) ===")
    print(f"Tệp / Hàm         : {path.name} :: {res.get('function') or '<none>'}")
    print(f"Bất biến tìm được : {len(res.get('invariants', []))}")
    print(
        f"So với miền khoảng: cảnh báo gốc={cmp_info.get('interval_oob_alerts', 0)} | "
        f"chứng minh an toàn={cmp_info.get('octagon_proven_safe', 0)} | "
        f"loại bỏ báo giả={cmp_info.get('false_positives_eliminated', 0)}"
    )
    for inv in res.get("invariants", [])[:20]:
        print(f"  - {inv}")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    return 0 if res.get("ok") else 1


def run_inspect_wasm_cli(args: argparse.Namespace) -> int:
    import base64

    target = str(args.inspect_wasm).strip()
    if target.startswith("demo:"):
        demo_name = target.split(":", 1)[1].strip()
        demos = build_demo_wasm_modules()
        if demo_name not in demos:
            print(f"[HYPERION LỖI] Không tìm thấy mẫu WASM demo '{demo_name}'.", file=sys.stderr)
            return 1
        raw_bytes = base64.b64decode(str(demos[demo_name]["wasm_base64"]))
        mod_name = demo_name
    else:
        p = Path(target)
        if not p.exists() or not p.is_file():
            print(f"[HYPERION LỖI] Không tìm thấy tệp .wasm: {target}", file=sys.stderr)
            return 1
        raw_bytes = p.read_bytes()
        mod_name = p.stem

    res = inspect_wasm_bytes(raw_bytes, module_name=mod_name)
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    print("=== KẾT QUẢ PHÂN TÍCH NHỊ PHÂN WEBASSEMBLY (.WASM) ===")
    print(f"Mô-đun            : {res.get('module_name')} ({res.get('byte_size', 0)} bytes, phiên bản {res.get('wasm_version', 1)})")
    print(f"Exports / Memory  : {res.get('exports', [])} | memory_pages={res.get('memory_pages', 0)}")
    print(f"Tổng lỗi tìm thấy : {res.get('total_bugs', 0)}")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    return 0 if res.get("ok") else 1


def run_cross_equiv_cli(args: argparse.Namespace) -> int:
    old_spec = str(args.cross_equiv[0]).strip()
    new_spec = str(args.cross_equiv[1]).strip()

    def load_spec(spec: str, explicit_lang: str) -> tuple[str, str]:
        if spec.startswith("demo:"):
            return spec, explicit_lang or "wasm"
        p = Path(spec)
        if not p.exists() or not p.is_file():
            print(f"[HYPERION LỖI] Không tìm thấy tệp đối chiếu: {spec}", file=sys.stderr)
            raise SystemExit(1)
        lang = _detect_lang(p, explicit_lang)
        if lang == "wasm":
            import base64

            return base64.b64encode(p.read_bytes()).decode("ascii"), "wasm"
        return p.read_text(encoding="utf-8"), lang

    old_code, old_lang = load_spec(old_spec, args.old_lang or args.lang)
    new_code, new_lang = load_spec(new_spec, args.new_lang or "")
    res = prove_cross_language_equivalence(
        old_code,
        new_code,
        old_lang=old_lang,
        new_lang=new_lang,
    )
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    print("=== KIỂM CHỨNG TƯƠNG ĐƯƠNG XUYÊN NGÔN NGỮ (HYPERION ULTRA) ===")
    print(f"Cặp ngôn ngữ      : {res.get('old_language')} ({res.get('old_function')}) <-> {res.get('new_language')} ({res.get('new_function')})")
    print(f"Trạng thái        : {res.get('status')} (Loại sai lệch: {res.get('divergence_kind') or 'không'})")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    if res.get("counterexample"):
        print(f"Phản ví dụ        : {json.dumps(res['counterexample'], ensure_ascii=False)}")
    return 0 if res.get("ok") else 1


def run_build_pcp_cli(args: argparse.Namespace) -> int:
    path, code = _read_source_or_exit(args.build_pcp)
    lang = _detect_lang(path, args.lang)
    res = build_pcp_bundle(code, language=lang, fn_name=args.fn or None)
    if args.pcp_out:
        out_path = Path(args.pcp_out)
        if out_path.parent and str(out_path.parent) not in ("", "."):
            out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("ok") else 1
    hashes = res.get("hashes", {})
    print("=== KẾT QUẢ TẠO GÓI CHỨNG CHỈ VÁ LỖI PCP SHA-256 ===")
    print(f"Tệp / Hàm         : {path.name} :: {res.get('function') or '<none>'}")
    print(f"Trạng thái        : {res.get('status')}")
    print(f"Bundle SHA-256    : {hashes.get('bundle_sha256', '')}")
    if args.pcp_out:
        print(f"Đã lưu tệp PCP    : {args.pcp_out}")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    return 0 if res.get("ok") else 1


def run_verify_pcp_cli(args: argparse.Namespace) -> int:
    bundle_path = Path(args.verify_pcp)
    if not bundle_path.exists() or not bundle_path.is_file():
        print(f"[HYPERION LỖI] Không tìm thấy tệp PCP JSON: {args.verify_pcp}", file=sys.stderr)
        return 1
    try:
        bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"[HYPERION LỖI] Không thể đọc tệp PCP JSON: {exc}", file=sys.stderr)
        return 1
    res = verify_pcp_bundle(bundle)
    if args.json_out:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("valid") else 2
    print("=== KẾT QUẢ XÁC THỰC CHỨNG CHỈ PCP SHA-256 ===")
    print(f"Hợp lệ            : {'CÓ' if res.get('valid') else 'KHÔNG'}")
    print(f"Trường giả mạo    : {res.get('tampered_fields', [])}")
    print(f"Lỗi sau tái kiểm  : {res.get('reverify_bugs_after', 0)}")
    print(f"Tóm tắt           : {res.get('summary', '')}")
    return 0 if res.get("valid") else 2


def run_cli_mode(args: argparse.Namespace) -> int:
    safety = SafetyConfig(
        max_workers=args.workers,
        max_process_ram_mb=args.max_ram_mb,
        min_free_system_ram_pct=args.min_free_ram_pct,
        max_duration_sec=args.timeout,
        ram_arena_mb=args.ram_arena_mb,
    )
    mode = "stress" if args.stress_cli else "benchmark"
    cfg = RunConfig(
        mode=mode,
        corpus_source=args.corpus,
        custom_path=args.path or "",
        intensity="benchmark" if mode == "benchmark" else args.intensity,
        scale_factor=args.scale,
        safety=safety,
    )
    cfg.clamp_and_validate()

    orch = HyperionOrchestrator()
    print(f"[HYPERION] Phần cứng máy chủ: {orch.machine['cpu_model']} ({orch.machine['logical_cores']} luồng CPU, {orch.machine['total_ram_gb']} GB RAM)")
    print(f"[HYPERION] Khởi chạy chế độ {mode.upper()} | nguồn dữ liệu={cfg.corpus_source} | tỷ lệ={cfg.scale_factor} | số luồng xử lý={cfg.safety.max_workers}")
    print(f"[HYPERION] Bảo vệ phần cứng: trần RAM={cfg.safety.max_process_ram_mb} MB | ngưỡng RAM trống={cfg.safety.min_free_system_ram_pct}% | ưu tiên thấp={cfg.safety.below_normal_priority}")

    orch.start_run(cfg, blocking=True)
    snap = orch.get_status_snapshot()
    print("\n=== TỔNG KẾT PHIÊN CHẠY HYPERION ===")
    print(f"Trạng thái        : {snap['state']}" + (f" ({snap['stop_reason']})" if snap["stop_reason"] else ""))
    print(f"Thời gian chạy    : {snap['duration_sec']} giây")
    print(f"Số hàm / Dòng code: {snap['totals']['functions']} hàm / {snap['totals']['loc']} LOC")
    print(f"Lệnh SSA IR       : {snap['totals']['ssa_instructions']} (gấp hằng={snap['totals']['opt_folded']}, xóa mã chết={snap['totals']['opt_dce']})")
    print(f"DPLL(T) & Ký hiệu : {snap['totals']['paths_explored']} đường chạy | {snap['totals']['smt_queries']} truy vấn SMT | {snap['totals']['counterexamples']} phản ví dụ")
    print(f"Đột biến trên RAM : {snap['totals']['mutants_evaluated']} bản đột biến (đã diệt={snap['totals']['mutants_killed']}, {snap['totals']['vm_steps']} bước VM)")
    scores = snap["scores"]
    print(
        f"Điểm hiệu năng    : TỔNG={scores.get('composite_score', 0)} | "
        f"SSA/CFG={scores.get('ssa_cfg_score', 0)} | "
        f"SMT={scores.get('smt_symbolic_score', 0)} | "
        f"ĐỘT BIẾN={scores.get('mutation_score', 0)} | "
        f"THÔNG LƯỢNG={scores.get('parallel_throughput', 0)}"
    )
    if args.json_out:
        print(json.dumps({"scores": scores, "totals": snap["totals"], "status": snap["state"]}, indent=2, ensure_ascii=False))
    return 0


def run_server_mode(args: argparse.Namespace) -> int:
    set_worker_low_priority()
    srv, port = create_server(host=args.host, preferred_port=args.port)
    url = f"http://{args.host}:{port}/"
    print(f"[HYPERION] Giao diện Web Studio tiếng Việt đang chạy tại {url}")
    print("[HYPERION] Chế độ 100% Portable trên Win10_SSD, không ghi tệp tạm ra đĩa. Nhấn Ctrl+C để thoát.")

    if not args.no_browser:
        threading.Timer(0.6, lambda: webbrowser.open(url)).start()

    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n[HYPERION] Đang tắt máy chủ an toàn...")
        srv.orchestrator.emergency_stop("Tắt máy chủ theo lệnh người vận hành")
        srv.shutdown()
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="HYPERION — Hệ thống phân tích tĩnh, thực thi ký hiệu DPLL(T), sinh unit test và kiểm thử đột biến chạy hoàn toàn trên RAM"
    )
    p.add_argument("--host", default="127.0.0.1", help="Địa chỉ lắng nghe HTTP (mặc định: 127.0.0.1)")
    p.add_argument("--port", type=int, default=8765, help="Cổng HTTP ưu tiên (mặc định: 8765)")
    p.add_argument("--no-browser", action="store_true", help="Không tự động mở trình duyệt khi khởi động máy chủ")
    p.add_argument("--benchmark-cli", action="store_true", help="Chạy chấm điểm chuẩn đa nhân qua CLI và lưu kết quả")
    p.add_argument("--stress-cli", action="store_true", help="Chạy kiểm tra tải liên tục qua CLI")
    p.add_argument("--corpus", default="procedural", choices=["procedural", "self_host", "custom_path"], help="Nguồn mã mục tiêu")
    p.add_argument("--path", default="", help="Đường dẫn thư mục cho nguồn custom_path")
    p.add_argument("--intensity", default="heavy", choices=["balanced", "heavy", "extreme", "benchmark"], help="Mức cường độ tải")
    p.add_argument("--scale", type=int, default=4, help="Hệ số quy mô bộ sinh mã nguồn (1-50)")
    p.add_argument("--workers", type=int, default=SafetyConfig().max_workers, help="Số tiến trình xử lý tối đa")
    p.add_argument("--max-ram-mb", type=int, default=1536, help="Trần RAM tối đa cho tiến trình (MB)")
    p.add_argument("--ram-arena-mb", type=int, default=0, help="Dung lượng vùng nhớ RAM giữ lại để ép tải (MB)")
    p.add_argument("--min-free-ram-pct", type=float, default=SafetyConfig().min_free_system_ram_pct, help="Ngưỡng RAM trống hệ thống tối thiểu (%%)")
    p.add_argument("--timeout", type=int, default=120, help="Thời gian chạy tối đa mỗi phiên (giây)")
    p.add_argument("--json-out", "--json", dest="json_out", action="store_true", help="Xuất kết quả dạng JSON chuẩn trên CLI")

    # Nhóm lệnh phân tích & kiểm chứng thực chiến
    p.add_argument("--gen-tests", default="", metavar="FILE", help="Sinh bộ unit test pytest/vitest/jest cho tệp mã nguồn")
    p.add_argument("--framework", default="pytest", choices=["pytest", "vitest", "jest"], help="Framework xuất test")
    p.add_argument("--prove-equiv", nargs=2, metavar=("OLD_FILE", "NEW_FILE"), help="Kiểm chứng tương đương ngữ nghĩa giữa Hàm Cũ và Hàm Mới")
    p.add_argument("--kill-mutants", default="", metavar="FILE", help="Dùng SMT DPLL(T) tiêu diệt các đột biến SURVIVED")
    p.add_argument("--dead-branches", default="", metavar="FILE", help="Phát hiện các nhánh code chết (UNSAT) trong tệp mã nguồn")
    p.add_argument("--trace-replay", default="", metavar="FILE", help="Tua từng bước đường chạy thực thi trên SSA IR")
    p.add_argument("--inputs", default="{}", help="Chuỗi JSON tham số đầu vào cho --trace-replay")
    p.add_argument("--lang", default="", choices=["", "python", "typescript", "c", "wasm"], help="Ngôn ngữ mã nguồn (tự nhận diện nếu bỏ trống)")
    p.add_argument("--fn", default="", help="Tên hàm mục tiêu (tùy chọn, dùng cho --auto-patch, --octagon, --concolic-fuzz, --build-pcp)")
    p.add_argument("--auto-patch", default="", metavar="FILE", help="Tự động sinh bản vá lỗi đã kiểm chứng bằng CEGIS cho tệp mã nguồn")
    p.add_argument("--scan-security", default="", metavar="PATH", help="Quét chuỗi Taint liên hàm và phân tích bảo mật cho tệp hoặc thư mục")
    p.add_argument("--max-files", type=int, default=60, help="Số tệp tối đa khi quét --scan-security (mặc định: 60)")
    p.add_argument("--include-tests", action="store_true", help="Bao gồm cả tệp kiểm thử khi quét --scan-security")
    p.add_argument("--sarif-out", default="", metavar="FILE", help="Xuất báo cáo SARIF 2.1.0 JSON ra tệp chỉ định từ --scan-security")

    # Nhóm lệnh HYPERION ULTRA
    p.add_argument("--concolic-fuzz", default="", metavar="FILE", help="Chạy Concolic Hybrid Fuzzer dẫn đường bằng SMT DPLL(T)")
    p.add_argument("--iterations", type=int, default=120, help="Số vòng lặp fuzz cho --concolic-fuzz (mặc định: 120)")
    p.add_argument("--smt-budget", type=int, default=32, help="Ngân sách truy vấn SMT cho --concolic-fuzz (mặc định: 32)")
    p.add_argument("--octagon", default="", metavar="FILE", help="Chạy phân tích bất biến quan hệ Octagon DBM")
    p.add_argument("--inspect-wasm", default="", metavar="FILE", help="Phân tích nhị phân WebAssembly (.wasm hoặc demo:<name>)")
    p.add_argument("--cross-equiv", nargs=2, metavar=("OLD_FILE", "NEW_FILE"), help="Kiểm chứng tương đương xuyên ngôn ngữ Python/TS/C/WASM")
    p.add_argument("--old-lang", default="", choices=["", "python", "typescript", "c", "wasm"], help="Ngôn ngữ nguồn của tệp cũ cho --cross-equiv")
    p.add_argument("--new-lang", default="", choices=["", "python", "typescript", "c", "wasm"], help="Ngôn ngữ nguồn của tệp mới cho --cross-equiv")
    p.add_argument("--build-pcp", default="", metavar="FILE", help="Tạo gói chứng chỉ vá lỗi PCP SHA-256 kèm PoC chạy ngay")
    p.add_argument("--pcp-out", default="", metavar="FILE", help="Đường dẫn lưu tệp JSON chứng chỉ PCP từ --build-pcp")
    p.add_argument("--verify-pcp", default="", metavar="BUNDLE_JSON", help="Xác thực chữ ký SHA-256 và tái kiểm chứng gói PCP")

    # Nhóm lệnh MCP Server & Semantic Git Diff Guardrail
    p.add_argument("--mcp", action="store_true", help="Chạy máy chủ MCP chuẩn JSON-RPC 2.0 qua stdio (cho Antigravity, Claude Code, Codex, Cursor)")
    p.add_argument("--verify-git-diff", action="store_true", help="Kiểm chứng ngữ nghĩa các hàm bị sửa trong git diff")
    p.add_argument("--repo", default=".", help="Đường dẫn kho Git cho --verify-git-diff (mặc định: .)")
    p.add_argument("--staged", action="store_true", help="Chỉ quét các tệp đã stage (dùng cho git pre-commit hook)")
    p.add_argument("--base", default="HEAD", help="Commit/nhánh gốc khi so sánh khoảng commit")
    p.add_argument("--head", default="", help="Commit/nhánh đích khi so sánh khoảng commit (bỏ trống để so với working tree)")
    p.add_argument("--strict", action="store_true", help="Chế độ khắt khe: chặn luôn các hàm đổi hành vi (NON_EQUIVALENT)")
    p.add_argument("--markdown", action="store_true", help="Xuất báo cáo Semantic Git Diff dạng Markdown PR")
    p.add_argument("--install-hook", default="", metavar="REPO", help="Cài đặt portable .git/hooks/pre-commit vào kho Git chỉ định")
    p.add_argument("--force", action="store_true", help="Ghi đè pre-commit hook sẵn có khi dùng --install-hook")
    p.add_argument(
        "--print-mcp-config",
        default="",
        choices=["", "antigravity", "claude", "codex", "cursor", "http"],
        help="In đoạn cấu hình MCP sẵn sàng dán cho Antigravity, Claude, Codex, Cursor hoặc HTTP",
    )
    return p


if __name__ == "__main__":
    multiprocessing.freeze_support()
    parser = build_arg_parser()
    parsed_args = parser.parse_args()
    if parsed_args.mcp:
        raise SystemExit(run_stdio_server())
    _configure_utf8_io()
    if parsed_args.print_mcp_config:
        raise SystemExit(run_print_mcp_config_cli(parsed_args))
    if parsed_args.install_hook:
        raise SystemExit(run_install_hook_cli(parsed_args))
    if parsed_args.verify_git_diff:
        raise SystemExit(run_verify_git_diff_cli(parsed_args))
    if parsed_args.gen_tests:
        raise SystemExit(run_gen_tests_cli(parsed_args))
    if parsed_args.prove_equiv:
        raise SystemExit(run_prove_equiv_cli(parsed_args))
    if parsed_args.kill_mutants:
        raise SystemExit(run_kill_mutants_cli(parsed_args))
    if parsed_args.dead_branches:
        raise SystemExit(run_dead_branches_cli(parsed_args))
    if parsed_args.auto_patch:
        raise SystemExit(run_auto_patch_cli(parsed_args))
    if parsed_args.scan_security:
        raise SystemExit(run_scan_security_cli(parsed_args))
    if parsed_args.concolic_fuzz:
        raise SystemExit(run_concolic_fuzz_cli(parsed_args))
    if parsed_args.octagon:
        raise SystemExit(run_octagon_cli(parsed_args))
    if parsed_args.inspect_wasm:
        raise SystemExit(run_inspect_wasm_cli(parsed_args))
    if parsed_args.cross_equiv:
        raise SystemExit(run_cross_equiv_cli(parsed_args))
    if parsed_args.build_pcp:
        raise SystemExit(run_build_pcp_cli(parsed_args))
    if parsed_args.verify_pcp:
        raise SystemExit(run_verify_pcp_cli(parsed_args))
    if parsed_args.trace_replay:
        raise SystemExit(run_trace_replay_cli(parsed_args))
    if parsed_args.benchmark_cli or parsed_args.stress_cli:
        raise SystemExit(run_cli_mode(parsed_args))
    raise SystemExit(run_server_mode(parsed_args))
