"""Bộ kiểm thử tự động toàn diện cho tất cả phân hệ và cơ chế bảo vệ phần cứng của HYPERION."""

import ast
import base64
import copy
import ctypes
from ctypes import wintypes
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.analysis.octagon import analyze_octagon_source
from hyperion.arena import ArenaEngine
from hyperion.autofix import synthesize_verified_patch
from hyperion.config import RunConfig, SafetyConfig
from hyperion.corpus.generator import generate_procedural_corpus, load_self_host_corpus
from hyperion.equivalence.cross_lang import prove_cross_language_equivalence
from hyperion.equivalence.prover import prove_equivalence
from hyperion.frontends.c_lifter import lift_c_source
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.frontends.wasm_lifter import build_demo_wasm_modules, inspect_wasm_bytes
from hyperion.fuzzer import run_concolic_fuzz
from hyperion.gitdiff.verifier import install_pre_commit_hook, verify_git_diff
from hyperion.hardware.telemetry import (
    HardwareMonitor,
    SafetyGovernor,
    get_win32_bindings,
    set_worker_low_priority,
)
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.mutation.engine import kill_surviving_mutants, run_mutation_testing
from hyperion.orchestrator.coordinator import HyperionOrchestrator
from hyperion.pcp import build_pcp_bundle, verify_pcp_bundle
from hyperion.security import build_sarif_report, scan_project_security
from hyperion.server.app import create_server
from hyperion.solver.dpll_smt import DPLLTSolver, SymBinOp, SymConst, SymVar
from hyperion.solver.tracer import trace_solver_and_ir
from hyperion.storage.db import LeaderboardDB
from hyperion.symbolic.engine import replay_function_trace, run_symbolic_execution
from hyperion.testgen.generator import generate_unit_tests


def test_hardware_and_safety_governor() -> None:
    print("[1/14] Kiểm tra Telemetry phần cứng, chữ ký HANDLE 64-bit & SafetyGovernor...")
    assert set_worker_low_priority() is True
    bindings = get_win32_bindings()
    if os.name == "nt":
        k32 = bindings["kernel32"]
        psapi = bindings["psapi"]
        assert k32.GetCurrentProcess.restype in (wintypes.HANDLE, ctypes.c_void_p)
        assert list(k32.SetPriorityClass.argtypes) == [wintypes.HANDLE, wintypes.DWORD]
        assert psapi.GetProcessMemoryInfo.argtypes[0] in (wintypes.HANDLE, ctypes.c_void_p)

    mon = HardwareMonitor()
    snap = mon.snapshot()
    assert snap.total_ram_mb > 512
    assert 0.0 <= snap.free_ram_pct <= 100.0

    gov_ok = SafetyGovernor(
        SafetyConfig(max_process_ram_mb=8192, min_free_system_ram_pct=5.0, max_duration_sec=60),
        mon,
    )
    ok, reason, _ = gov_ok.check_health()
    assert ok and reason == "OK", f"Expected safe check, got {(ok, reason)}"

    gov_trip = SafetyGovernor(SafetyConfig(min_free_system_ram_pct=99.9), mon)
    ok2, reason2, _ = gov_trip.check_health()
    assert not ok2 and ("ram" in reason2.lower() or "ngưỡng" in reason2.lower()), (
        f"Expected Vietnamese RAM floor trip, got {ok2}, {reason2}"
    )
    print("   PASS: Đã xác minh telemetry 64-bit HANDLE và cầu chì RAM tiếng Việt.")


def test_polyglot_frontends_cfg_and_optimizer() -> None:
    print("[2/14] Kiểm tra Frontend đa ngôn ngữ (Python + TS/DSL), Unified SSA IR, CFG & Optimizer...")
    py_src = """
def sample_py(x, user_input):
    arr = [1, 2, 3]
    c = 2 + 3
    if x > 5:
        y = x + c
    else:
        y = x - 1
    if x == 10:
        z = arr[x]
    tok = read_packet(user_input)
    if x < 0:
        sql_query(tok)
    return y
"""
    py_mod = lift_python_source(py_src, "test_py", "<mem>.py")
    assert len(py_mod.functions) == 1
    fn_py = py_mod.functions[0]
    opt_py = optimize_function_ssa(fn_py)
    assert opt_py.constants_folded >= 1
    cfg_py = compute_cfg_analysis(fn_py)
    assert len(cfg_py.rpo_order) >= 4
    assert cfg_py.cyclomatic_complexity >= 3

    ts_src = """
export function sampleTs(a: number, b: number, untrustedPayload: number): number {
    let buf = [10, 20, 30];
    let acc = 4 + 6;
    for (let i = 0; i < 3; i++) {
        acc = acc + i;
    }
    if (a == 7 && b >= 3) {
        let bad = buf[b];
        acc = acc + bad;
    }
    if (a < 0) {
        sqlExec(untrustedPayload, acc);
    }
    assert(acc > -50, "acc_ok");
    return acc;
}
"""
    ts_mod = parse_ts_dsl_source(ts_src, "test_ts", "<mem>.ts")
    assert len(ts_mod.functions) == 1
    fn_ts = ts_mod.functions[0]
    optimize_function_ssa(fn_ts)
    cfg_ts = compute_cfg_analysis(fn_ts)
    assert len(cfg_ts.natural_loops) >= 1
    assert cfg_ts.to_graph_json(fn_ts)["nodes"]
    print("   PASS: Python và TS/DSL đã nâng về Unified SSA IR + Dominators + Vòng lặp.")


def test_smt_symbolic_dead_branches_and_trace() -> None:
    print("[3/14] Kiểm tra DPLL(T) SMT, Nhánh Code Chết UNSAT & Trace Replay...")
    solver = DPLLTSolver(default_lo=-100, default_hi=100)
    x, y = SymVar("x"), SymVar("y")
    sat_res = solver.solve([
        SymBinOp(">", x, SymConst(10)),
        SymBinOp("<", x, y),
        SymBinOp("<=", y, SymConst(15)),
    ])
    assert sat_res.status == "SAT"
    assert sat_res.model["x"] > 10 and sat_res.model["x"] < sat_res.model["y"] <= 15

    unsat_res = solver.solve([
        SymBinOp(">", x, SymConst(20)),
        SymBinOp("<", x, SymConst(10)),
    ])
    assert unsat_res.status == "UNSAT"

    src = """
def vuln_div_and_oob(k, user_input):
    buf = [1, 2, 3, 4]
    if k > 25:
        if k < 5:
            return -999
    if k == 9:
        v = buf[k]
    denom = k - 5
    res = 100 // denom
    if k < 0:
        eval(user_input)
    assert k != 4, "k_cannot_be_4"
    return res
"""
    mod = lift_python_source(src)
    fn = mod.functions[0]
    cfg = compute_cfg_analysis(fn)
    ai = run_abstract_interpretation(fn, cfg)
    assert any(f.kind in ("DIV_BY_ZERO_RISK", "BUFFER_INDEX_OOB", "TAINT_SINK_FLOW") for f in ai.findings)

    sym = run_symbolic_execution(fn, max_paths=80)
    kinds = {c.kind for c in sym.counterexamples}
    assert {"DIV_BY_ZERO", "BUFFER_OOB", "ASSERTION_VIOLATION", "TAINT_REACHABLE"}.issubset(kinds)
    assert len(sym.dead_branches) >= 1, "Expected UNSAT dead branch"
    assert len(sym.dead_block_ids) >= 1

    steps = replay_function_trace(fn, {"k": 5, "user_input": 0}, intervals=ai.intervals)
    assert len(steps) >= 2
    assert [s["step"] for s in steps] == list(range(len(steps)))
    assert steps[0]["block_id"] == 0
    print(f"   PASS: Tổng hợp {len(sym.counterexamples)} phản ví dụ, {len(sym.dead_branches)} nhánh chết UNSAT, {len(steps)} bước tua vết.")


def test_testgen_equivalence_and_mutant_killer() -> None:
    print("[4/14] Kiểm tra Sinh Unit Test (pytest/vitest/jest), Kiểm chứng Tương đương & Diệt Mutant...")
    src_gate = "def gate(x):\n    if x > 10:\n        return 100\n    return 0\n"
    fn_gate = lift_python_source(src_gate).functions[0]
    optimize_function_ssa(fn_gate)

    km = kill_surviving_mutants(fn_gate, [{"x": 0}, {"x": 11}], max_mutants=40)
    assert km.initial_survived >= 1
    assert km.newly_killed >= 1
    assert any(w["witness_inputs"].get("x") == 10 for w in km.kill_witnesses)

    tests_bundle = generate_unit_tests(fn_gate, extra_vectors=km.witness_vectors)
    ast.parse(tests_bundle["pytest"])
    assert "describe(" in tests_bundle["vitest"] and "vitest" in tests_bundle["vitest"]
    assert "describe(" in tests_bundle["jest"]

    eq_ok = prove_equivalence(
        "def old_fn(x):\n    if x > 0:\n        return x * 2\n    return 0\n",
        "def new_fn(x):\n    if x <= 0:\n        return 0\n    return x + x\n",
        language="python",
    )
    assert eq_ok["equivalent"] is True and eq_ok["status"] == "EQUIVALENT"

    eq_bad = prove_equivalence(
        "def old_fn(x):\n    if x >= 10:\n        return 1\n    return 0\n",
        "def new_fn(x):\n    if x > 10:\n        return 1\n    return 0\n",
        language="python",
    )
    assert eq_bad["equivalent"] is False and eq_bad["status"] == "NON_EQUIVALENT"
    assert eq_bad["counterexample"]["inputs"]["x"] == 10
    print("   PASS: Sinh Unit Test, Kiểm chứng Tương đương & Diệt Mutant bằng SMT hoạt động chính xác.")


def test_in_memory_mutation_engine() -> None:
    print("[5/14] Kiểm tra Động cơ Đột biến trên RAM & IRInterpreter...")
    src = """
def arith_kernel(a, b):
    if a > b:
        return (a - b) * 3 + 1
    return (b - a) + 2
"""
    fn = lift_python_source(src).functions[0]
    sym = run_symbolic_execution(fn, max_paths=40)
    mut = run_mutation_testing(fn, sym.synthesized_test_vectors, max_mutants=30, gas_limit=2000)
    assert mut.total_mutants >= 5
    assert mut.killed >= 3
    assert mut.total_vm_steps > 0
    print(f"   PASS: Đã đánh giá {mut.total_mutants} đột biến trên RAM (diệt {mut.killed}, điểm {mut.mutation_score_pct}%).")


def test_corpus_and_multiprocessing_orchestrator() -> None:
    print("[6/14] Kiểm tra 3 Nguồn Corpus, Điều phối Đa nhân & Bảng xếp hạng SQLite...")
    assert len(load_self_host_corpus(max_files=10)) >= 3
    assert len(generate_procedural_corpus(scale_factor=2, seed=42)) >= 6

    with tempfile.TemporaryDirectory() as tmp:
        db = LeaderboardDB(Path(tmp) / "test_bench.sqlite3")
        orch = HyperionOrchestrator(db=db)
        cfg = RunConfig(
            mode="benchmark",
            corpus_source="procedural",
            intensity="balanced",
            scale_factor=2,
            safety=SafetyConfig(max_workers=2, max_duration_sec=45, min_free_system_ram_pct=5.0),
        )
        ok, state = orch.start_run(cfg, blocking=True)
        assert ok and state == "COMPLETED", f"Unexpected state: {state} ({orch.stop_reason})"
        snap = orch.get_status_snapshot()
        assert snap["totals"]["functions"] >= 10
        assert snap["totals"]["smt_queries"] > 0
        assert snap["totals"]["mutants_evaluated"] > 0
        assert snap["scores"]["composite_score"] > 0
        assert len(db.list_runs()) == 1
    print("   PASS: Đa nhân multiprocessing và SQLite portable hoạt động ổn định.")


def test_http_server_and_all_new_apis() -> None:
    print("[7/14] Kiểm tra Máy chủ HTTP REST API & Streamable HTTP /mcp...")
    srv, port = create_server(host="127.0.0.1", preferred_port=18765)
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    try:
        base = f"http://127.0.0.1:{port}"
        with urllib.request.urlopen(f"{base}/api/telemetry", timeout=5) as resp:
            assert resp.status == 200
            tel = json.loads(resp.read().decode("utf-8"))
            assert "hardware" in tel and "machine" in tel

        def post_json(path: str, payload: dict) -> dict:
            req = urllib.request.Request(
                f"{base}{path}",
                data=json.dumps(payload).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=10) as r:
                assert r.status == 200
                return json.loads(r.read().decode("utf-8"))

        an = post_json("/api/analyze-snippet", {
            "language": "typescript",
            "code": "export function check(x: number): number { let a = [1,2]; if (x > 20 && x < 5) { return -1; } if (x == 5) { return a[x]; } return x + 1; }",
            "kill_mutants": True,
        })
        fn_an = an["functions"][0]
        assert len(fn_an["dead_branches"]) >= 1
        assert len(fn_an["counterexamples"]) >= 1
        assert "pytest" in fn_an["generated_tests"]

        gt = post_json("/api/generate-tests", {
            "language": "python",
            "framework": "pytest",
            "code": "def f(x):\n    return x * 2 if x > 0 else 0\n",
        })
        assert "pytest" in gt["functions"][0]

        eq = post_json("/api/equivalence", {
            "language": "python",
            "old_code": "def f(x): return x + x\n",
            "new_code": "def g(x): return x * 2\n",
        })
        assert eq["equivalent"] is True

        km = post_json("/api/kill-mutants", {
            "language": "python",
            "code": "def gate(x):\n    if x > 10:\n        return 100\n    return 0\n",
            "existing_vectors": [{"x": 0}, {"x": 11}],
        })
        assert km["newly_killed"] >= 1

        tr = post_json("/api/trace-replay", {
            "language": "python",
            "code": "def div0(x):\n    return 10 // x\n",
            "inputs": {"x": 0},
        })
        assert tr["outcome"]["status"] == "TRAP"
        assert len(tr["trace_steps"]) >= 1

        # Kiểm tra Streamable HTTP /mcp và /api/mcp-info
        mcp_init = post_json("/mcp", {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {"protocolVersion": "2025-03-26", "capabilities": {}, "clientInfo": {"name": "test", "version": "1.0"}},
        })
        assert mcp_init["result"]["serverInfo"]["name"] == "hyperion-verifier"

        mcp_tools = post_json("/mcp", {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
        tool_names = {t["name"] for t in mcp_tools["result"]["tools"]}
        assert len(tool_names) == 14 and {"hyperion_verify_git_diff", "hyperion_auto_patch", "hyperion_scan_sarif", "hyperion_arena_action"}.issubset(tool_names)

        mcp_call = post_json("/mcp", {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "hyperion_verify_refactor",
                "arguments": {"old_code": "def f(x):\n    return x + x\n", "new_code": "def f(x):\n    return x * 2\n", "language": "python"},
            },
        })
        assert mcp_call["result"]["isError"] is False
        assert mcp_call["result"]["structuredContent"]["equivalent"] is True

        with urllib.request.urlopen(f"{base}/api/mcp-info", timeout=5) as resp:
            assert resp.status == 200
            info = json.loads(resp.read().decode("utf-8"))
            assert info["total_calls"] >= 1
            assert "antigravity" in info["configs"] and "codex" in info["configs"]
    finally:
        srv.shutdown()
        srv.server_close()
    print("   PASS: Tất cả endpoint phân tích & Streamable HTTP /mcp phản hồi chính xác.")


def test_mcp_stdio_and_semantic_git_diff() -> None:
    print("[8/14] Kiểm tra Semantic Git Diff (Smart/Strict Gate), Pre-Commit Hook & MCP Stdio...")
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp)

        def git(*args: str) -> None:
            p = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True)
            assert p.returncode == 0

        git("init")
        git("config", "user.email", "test@hyperion.local")
        git("config", "user.name", "HyperionTest")

        mod_file = repo / "calc.py"
        mod_file.write_text(
            "def double_val(x):\n"
            "    return x + x\n\n"
            "def clamp_val(x):\n"
            "    if x > 10:\n"
            "        return 10\n"
            "    return x\n",
            encoding="utf-8",
        )
        git("add", "calc.py")
        git("commit", "-m", "init")

        # Sửa: double_val tương đương, clamp_val đổi hành vi (NON_EQUIVALENT), thêm safe_only
        mod_file.write_text(
            "def double_val(x):\n"
            "    return x * 2\n\n"
            "def clamp_val(x):\n"
            "    if x >= 10:\n"
            "        return 9\n"
            "    return x\n",
            encoding="utf-8",
        )
        res_smart = verify_git_diff(str(repo), mode="working", strict=False)
        assert res_smart["ok"] is True
        assert res_smart["totals"]["equivalent"] == 1
        assert res_smart["totals"]["non_equivalent"] == 1
        assert res_smart["totals"]["critical_bugs"] == 0
        assert res_smart["passed"] is True  # Smart Gate cảnh báo đổi hành vi nhưng không chặn

        res_strict = verify_git_diff(str(repo), mode="working", strict=True)
        assert res_strict["passed"] is False  # Strict Gate chặn đổi hành vi

        # Thêm lỗi chia 0 nghiêm trọng -> Smart Gate phải chặn
        mod_file.write_text(
            "def double_val(x):\n"
            "    return 100 // (x - 5)\n",
            encoding="utf-8",
        )
        res_bug = verify_git_diff(str(repo), mode="working", strict=False)
        assert res_bug["totals"]["critical_bugs"] >= 1
        assert res_bug["passed"] is False

        # Cài đặt pre-commit hook
        hook_res = install_pre_commit_hook(str(repo), strict=False)
        assert hook_res["ok"] is True
        hook_path = Path(hook_res["hook_path"])
        assert hook_path.exists() and "HYPERION_PRE_COMMIT_HOOK" in hook_path.read_text(encoding="utf-8")

        # Kiểm tra MCP Stdio subprocess thật (`python main.py --mcp`)
        proc = subprocess.Popen(
            [sys.executable, str(ROOT / "main.py"), "--mcp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            assert proc.stdin is not None and proc.stdout is not None
            reqs = [
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-03-26", "capabilities": {}}},
                {"jsonrpc": "2.0", "method": "notifications/initialized"},
                {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
                {
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": {"name": "hyperion_verify_git_diff", "arguments": {"repo_path": str(repo), "mode": "working"}},
                },
                {"jsonrpc": "2.0", "id": 4, "method": "resources/read", "params": {"uri": "hyperion://status"}},
            ]
            for r in reqs:
                proc.stdin.write((json.dumps(r) + "\n").encode("utf-8"))
            proc.stdin.flush()
            proc.stdin.close()

            raw_out = proc.stdout.read().decode("utf-8")
            proc.wait(timeout=15)
            assert proc.returncode == 0, f"MCP stdio exited {proc.returncode}: {proc.stderr.read().decode('utf-8', 'ignore')}"
            lines = [json.loads(ln) for ln in raw_out.splitlines() if ln.strip()]
            assert len(lines) == 4, f"Expected 4 JSON-RPC replies (excluding notification), got {len(lines)}"
            assert lines[0]["result"]["serverInfo"]["name"] == "hyperion-verifier"
            assert len(lines[1]["result"]["tools"]) == 14
            assert lines[2]["result"]["structuredContent"]["passed"] is False
            assert lines[2]["result"]["structuredContent"]["totals"]["critical_bugs"] >= 1
            assert "hyperion-verifier" in lines[3]["result"]["contents"][0]["text"]
        finally:
            if proc.poll() is None:
                proc.kill()
    print("   PASS: Semantic Git Diff (Smart/Strict Gate), Pre-Commit Hook & MCP Stdio đạt chuẩn.")


def test_cegis_verified_auto_patch() -> None:
    print("[9/14] Kiểm tra CEGIS Verified Auto-Patch (Python & TypeScript) + CLI --auto-patch...")
    cases = [
        (
            "py_div",
            "python",
            "def safe_ratio(a, b):\n    return a // b\n",
            "DIV_BY_ZERO",
        ),
        (
            "py_oob",
            "python",
            "def fetch_item(idx):\n    arr = [10, 20, 30, 40]\n    return arr[idx]\n",
            "BUFFER_OOB",
        ),
        (
            "py_taint",
            "python",
            "def run_user_cmd(user_input):\n    tok = read_packet(user_input)\n    sql_query(tok)\n    return 1\n",
            "TAINT_REACHABLE",
        ),
        (
            "py_assert",
            "python",
            "def check_val(x):\n    assert x != 7, 'bad_7'\n    return x + 1\n",
            "ASSERTION_VIOLATION",
        ),
        (
            "py_multi",
            "python",
            "def multi_bug(k, idx):\n    buf = [1, 2, 3]\n    v = buf[idx]\n    return v + (100 // (k - 2))\n",
            "COMBINED",
        ),
        (
            "ts_div",
            "typescript",
            "export function divTs(a: number, b: number): number {\n    return a / b;\n}\n",
            "DIV_BY_ZERO",
        ),
        (
            "ts_oob",
            "typescript",
            "export function oobTs(idx: number): number {\n    let buf = [10, 20, 30];\n    return buf[idx];\n}\n",
            "BUFFER_OOB",
        ),
    ]

    for label, lang, src, expected_tag in cases:
        res = synthesize_verified_patch(src, language=lang)
        assert res["ok"] is True, f"{label}: expected ok=True, got {res}"
        assert res["status"] == "PATCHED_VERIFIED", f"{label}: expected PATCHED_VERIFIED, got {res['status']} ({res['summary']})"
        bp = res["best_patch"]
        assert bp is not None, f"{label}: missing best_patch"
        assert bp["verified"] is True, f"{label}: patch not verified"
        assert bp["remaining_bugs"] == [], f"{label}: remaining bugs {bp['remaining_bugs']}"
        assert bp["new_bugs_introduced"] == 0, f"{label}: new bugs {bp['new_bugs_introduced']}"
        assert bp["preserved_safe_cases"] >= 1, f"{label}: expected preserved_safe_cases >= 1, got {bp['preserved_safe_cases']}"
        assert bp["unified_diff"].strip() != "", f"{label}: empty unified_diff"
        assert "proof_certificate" in bp and bp["proof_certificate"]["target_bugs_after"] == 0
        if expected_tag == "COMBINED":
            orig_kinds = {b["kind"] for b in res["original_bugs"]}
            assert {"DIV_BY_ZERO", "BUFFER_OOB"}.issubset(orig_kinds), f"{label}: expected both bugs, got {orig_kinds}"
        else:
            orig_kinds = {b["kind"] for b in res["original_bugs"]}
            assert expected_tag in orig_kinds, f"{label}: expected {expected_tag} in {orig_kinds}"

    clean_res = synthesize_verified_patch("def add_one(x):\n    return x + 1\n", language="python")
    assert clean_res["ok"] is True
    assert clean_res["status"] == "ALREADY_CLEAN"
    assert clean_res["verified_patches"] == []
    assert clean_res["best_patch"] is None

    # CLI --auto-patch
    with tempfile.TemporaryDirectory() as tmp:
        bug_file = Path(tmp) / "div_bug.py"
        bug_file.write_text("def compute(a, b):\n    return a // b\n", encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(ROOT / "main.py"), "--auto-patch", str(bug_file), "--lang", "python", "--json"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=20,
        )
        assert proc.returncode == 0, f"CLI --auto-patch failed: {proc.stderr}"
        cli_data = json.loads(proc.stdout)
        assert cli_data["status"] == "PATCHED_VERIFIED"
        assert cli_data["best_patch"]["verified"] is True
        assert cli_data["best_patch"]["unified_diff"].strip() != ""
    print(f"   PASS: {len(cases)} ca vá lỗi (Python & TS, cả combined_fix), ALREADY_CLEAN & CLI --auto-patch đạt chuẩn.")


def test_interprocedural_security_sarif_rest_mcp() -> None:
    print("[10/14] Kiểm tra Inter-Procedural Taint, SARIF 2.1.0, REST API, MCP 14 tools & Prompt...")
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp)
        (repo / "db.py").write_text(
            "def run_sql(query):\n"
            "    sql_query(query)\n"
            "    return 1\n",
            encoding="utf-8",
        )
        (repo / "service.py").write_text(
            "from db import run_sql\n\n"
            "def build_query(raw):\n"
            "    return run_sql(raw)\n\n"
            "def build_safe_query(raw):\n"
            "    cleaned = sanitize(raw)\n"
            "    return run_sql(cleaned)\n",
            encoding="utf-8",
        )
        (repo / "api.py").write_text(
            "from service import build_query, build_safe_query\n\n"
            "def handle_req(user_input):\n"
            "    data = read_packet(user_input)\n"
            "    return build_query(data)\n\n"
            "def handle_safe_req(user_input):\n"
            "    data = read_packet(user_input)\n"
            "    return build_safe_query(data)\n\n"
            "def cycle_a(n):\n"
            "    if n <= 0:\n"
            "        return 0\n"
            "    return cycle_b(n - 1)\n\n"
            "def cycle_b(n):\n"
            "    return cycle_a(n - 1)\n",
            encoding="utf-8",
        )
        (repo / "store.ts").write_text(
            "export function execStore(q: number): number {\n"
            "    sqlExec(q, 1);\n"
            "    return 1;\n"
            "}\n",
            encoding="utf-8",
        )
        (repo / "logic.ts").write_text(
            "export function prepareStore(p: number): number {\n"
            "    return execStore(p);\n"
            "}\n",
            encoding="utf-8",
        )
        (repo / "controller.ts").write_text(
            "export function handleApi(untrustedPayload: number): number {\n"
            "    return prepareStore(untrustedPayload);\n"
            "}\n",
            encoding="utf-8",
        )

        scan = scan_project_security(str(repo), max_files=30, include_tests=False)
        assert scan["ok"] is True
        assert scan["files_scanned"] >= 6
        assert scan["stats"]["multi_hop_flows"] >= 1
        findings = scan["findings"]
        py_multihop = [
            f for f in findings
            if any("api.py:handle_req" in step for step in f.get("call_chain", []))
            and any("service.py:build_query" in step for step in f.get("call_chain", []))
            and any("db.py:run_sql" in step for step in f.get("call_chain", []))
        ]
        assert py_multihop, f"Expected 3-hop chain api.py:handle_req -> service.py:build_query -> db.py:run_sql, got {findings}"
        assert py_multihop[0]["hops"] >= 3

        safe_flagged = [
            f for f in findings
            if "handle_safe_req" in str(f.get("call_chain", []))
            or "build_safe_query" in str(f.get("call_chain", []))
            or f.get("function") in ("handle_safe_req", "build_safe_query")
        ]
        assert not safe_flagged, f"Sanitized safe flow must NOT be flagged, got {safe_flagged}"

        sarif = build_sarif_report(scan)
        assert sarif["version"] == "2.1.0"
        assert len(sarif["runs"]) == 1
        run0 = sarif["runs"][0]
        assert len(run0["results"]) >= 1
        assert any(r.get("codeFlows") for r in run0["results"]), "Expected codeFlows in SARIF results"
        all_tags = [
            tag
            for rule in run0["tool"]["driver"]["rules"]
            for tag in rule.get("properties", {}).get("tags", [])
        ]
        assert any(t.startswith("CWE-") or "cwe-" in t.lower() for t in all_tags), f"Expected CWE tags, got {all_tags}"

        # Live ThreadingHTTPServer checks for new endpoints + MCP 9 tools + prompt
        srv, port = create_server(host="127.0.0.1", preferred_port=18766)
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        try:
            base = f"http://127.0.0.1:{port}"

            def post_raw(path: str, payload: dict) -> tuple[bytes, dict]:
                req = urllib.request.Request(
                    f"{base}{path}",
                    data=json.dumps(payload).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=20) as r:
                    assert r.status == 200
                    return r.read(), {k.lower(): v for k, v in r.headers.items()}

            def post_json(path: str, payload: dict) -> dict:
                raw, _ = post_raw(path, payload)
                return json.loads(raw.decode("utf-8"))

            ap_res = post_json("/api/auto-patch", {
                "language": "python",
                "code": "def f(a, b):\n    return a // b\n",
            })
            assert ap_res["status"] == "PATCHED_VERIFIED"
            assert ap_res["best_patch"]["verified"] is True

            sec_res = post_json("/api/security-scan", {
                "target_path": str(repo),
                "max_files": 30,
                "include_tests": False,
                "include_sarif": True,
            })
            assert sec_res["ok"] is True
            assert sec_res["sarif"]["version"] == "2.1.0"

            sarif_raw, sarif_hdrs = post_raw("/api/security-scan/sarif", {
                "target_path": str(repo),
                "max_files": 30,
                "include_tests": False,
            })
            assert "application/sarif+json" in sarif_hdrs.get("content-type", "")
            assert "hyperion-report.sarif.json" in sarif_hdrs.get("content-disposition", "")
            sarif_http = json.loads(sarif_raw.decode("utf-8"))
            assert sarif_http["version"] == "2.1.0" and len(sarif_http["runs"][0]["results"]) >= 1

            mcp_tools = post_json("/mcp", {"jsonrpc": "2.0", "id": 10, "method": "tools/list", "params": {}})
            tool_names = {tool["name"] for tool in mcp_tools["result"]["tools"]}
            assert len(tool_names) == 14, f"Expected 14 MCP tools, got {len(tool_names)}: {tool_names}"
            assert {"hyperion_auto_patch", "hyperion_scan_sarif"}.issubset(tool_names)

            mcp_prompts = post_json("/mcp", {"jsonrpc": "2.0", "id": 11, "method": "prompts/list", "params": {}})
            prompt_names = {p["name"] for p in mcp_prompts["result"]["prompts"]}
            assert "auto_fix_verified" in prompt_names, f"Expected auto_fix_verified prompt, got {prompt_names}"

            mcp_patch = post_json("/mcp", {
                "jsonrpc": "2.0",
                "id": 12,
                "method": "tools/call",
                "params": {
                    "name": "hyperion_auto_patch",
                    "arguments": {"code": "def div0(x):\n    return 10 // x\n", "language": "python"},
                },
            })
            assert mcp_patch["result"]["isError"] is False
            assert mcp_patch["result"]["structuredContent"]["status"] == "PATCHED_VERIFIED"

            mcp_scan = post_json("/mcp", {
                "jsonrpc": "2.0",
                "id": 13,
                "method": "tools/call",
                "params": {
                    "name": "hyperion_scan_sarif",
                    "arguments": {"target_path": str(repo), "max_files": 30, "include_sarif": True},
                },
            })
            assert mcp_scan["result"]["isError"] is False
            assert mcp_scan["result"]["structuredContent"]["sarif"]["version"] == "2.1.0"
        finally:
            srv.shutdown()
            srv.server_close()

        # CLI --scan-security --sarif-out
        sarif_out = repo / "out.sarif.json"
        proc = subprocess.run(
            [sys.executable, str(ROOT / "main.py"), "--scan-security", str(repo), "--sarif-out", str(sarif_out)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=30,
        )
        assert proc.returncode == 0, f"CLI --scan-security failed: {proc.stderr}"
        assert sarif_out.exists(), "Expected SARIF output file"
        sarif_cli = json.loads(sarif_out.read_text(encoding="utf-8"))
        assert sarif_cli["version"] == "2.1.0"
        assert len(sarif_cli["runs"][0]["results"]) >= 1
    print("   PASS: Taint liên hàm 3 bước, chu trình, lọc sanitizer, SARIF 2.1.0, REST, MCP 14 tools & CLI đạt chuẩn.")


def test_octagon_concolic_and_solver_tracer() -> None:
    print("[11/14] Kiểm tra Octagon DBM, Concolic Hybrid Fuzzer & Time-Travel DPLL(T) Tracer...")
    oct_src = """
def sum_four(arr_seed):
    arr = [10, 20, 30, 40]
    total = 0
    for i in range(4):
        total = total + arr[i]
    return total + arr_seed
"""
    oct_res = analyze_octagon_source(oct_src, language="python")
    assert oct_res["ok"] is True, f"Octagon failed: {oct_res}"
    assert len(oct_res["proven_safe_accesses"]) >= 1, f"Expected proven_safe_accesses: {oct_res}"
    cmp_info = oct_res["interval_vs_octagon"]
    assert cmp_info["octagon_proven_safe"] >= 1, f"Expected octagon_proven_safe >= 1: {cmp_info}"
    assert cmp_info["false_positives_eliminated"] >= 1, f"Expected false_positives_eliminated >= 1: {cmp_info}"

    fuzz_src = """
def magic_crash(x, y):
    if x > 0 and y > 0 and x * 7 + y == 91:
        return 100 // (x - 12)
    return x + y
"""
    fuzz_res = run_concolic_fuzz(fuzz_src, language="python", max_iterations=120, smt_budget=32, seed=42)
    assert fuzz_res["ok"] is True, f"Concolic fuzz failed: {fuzz_res}"
    assert fuzz_res["smt_solved"] >= 1, f"Expected DPLL(T) to solve magic guard: {fuzz_res}"
    assert fuzz_res["coverage_pct"] >= 80.0, f"Expected high coverage, got {fuzz_res['coverage_pct']}"
    assert len(fuzz_res["crashes"]) >= 1, f"Expected at least 1 discovered defect: {fuzz_res}"
    assert any(
        c["inputs"].get("x", 0) * 7 + c["inputs"].get("y", 0) == 91
        for c in fuzz_res["crashes"]
        if isinstance(c.get("inputs"), dict)
    ), f"Expected crash vector satisfying x*7+y==91, got {fuzz_res['crashes']}"
    assert fuzz_res["coverage_curve"]

    trace_src = """
def check_bj(a, b):
    if a > 10:
        if b < 5 and a < 3:
            return -1
        return a + b
    return a - b
"""
    tr_res = trace_solver_and_ir(trace_src, language="python", max_paths=32)
    assert tr_res["ok"] is True, f"Tracer failed: {tr_res}"
    assert len(tr_res["solver_steps"]) >= 5, f"Expected rich solver_steps, got {len(tr_res['solver_steps'])}"
    assert len(tr_res["ir_timeline"]) >= 2, f"Expected non-empty ir_timeline, got {len(tr_res['ir_timeline'])}"
    phases = {s.get("phase") for s in tr_res["solver_steps"]}
    assert "DECISION" in phases or "QUERY_START" in phases, f"Unexpected solver phases: {phases}"
    print(
        f"   PASS: Octagon loại {cmp_info['false_positives_eliminated']} báo giả, "
        f"Concolic đạt {fuzz_res['coverage_pct']}% & bắt {len(fuzz_res['crashes'])} lỗi, "
        f"Tracer ghi {len(tr_res['solver_steps'])} bước DPLL(T)."
    )


def test_wasm_c_lifters_and_cross_lang_equiv() -> None:
    print("[12/14] Kiểm tra WASM Binary Lifter, C-Subset Lifter & Tương đương đa ngôn ngữ...")
    demos = build_demo_wasm_modules()
    assert {"safe_clamp_add", "mem_oob_and_div", "i32_wrap_calc"}.issubset(demos.keys())

    oob_bytes = base64.b64decode(demos["mem_oob_and_div"]["wasm_base64"])
    assert oob_bytes[:4] == b"\x00asm"
    insp = inspect_wasm_bytes(oob_bytes, module_name="mem_oob_and_div")
    assert insp["ok"] is True, f"WASM inspect failed: {insp}"
    assert insp["wasm_version"] == 1
    assert insp["sections"], "Expected decoded WASM sections"
    export_names = {e["name"] if isinstance(e, dict) else e for e in insp["exports"]}
    assert "mem_oob_and_div" in export_names, f"Expected export mem_oob_and_div, got {insp['exports']}"
    assert insp["memory_pages"] >= 1
    assert insp["total_bugs"] >= 1, f"Expected defects in mem_oob_and_div: {insp}"
    wasm_bug_kinds = {
        ce.get("kind")
        for fn_info in insp["functions"]
        for ce in fn_info.get("counterexamples", [])
    }
    assert {"BUFFER_OOB", "DIV_BY_ZERO"}.issubset(wasm_bug_kinds), f"Expected OOB & DIV_BY_ZERO, got {wasm_bug_kinds}"

    c_src = """
int audit_c(int idx, int user_input) {
    int buf[4] = {10, 20, 30, 40};
    int acc = 0;
    if (idx < 0) {
        sql_exec(user_input);
    }
    for (int i = 0; i < 4; i += 1) {
        acc += buf[i];
    }
    return acc + idx;
}
"""
    c_mod = lift_c_source(c_src, "test_c", "<mem>.c")
    assert not c_mod.parse_errors, f"C lifter parse errors: {c_mod.parse_errors}"
    assert len(c_mod.functions) == 1
    c_fn = c_mod.functions[0]
    assert c_fn.source_lang == "c"
    c_cfg = compute_cfg_analysis(c_fn)
    assert len(c_cfg.natural_loops) >= 1, "Expected natural loop in C function"
    c_sym = run_symbolic_execution(c_fn, max_paths=48)
    assert any(ce.kind == "TAINT_REACHABLE" for ce in c_sym.counterexamples), "Expected taint sink in C lifter"

    # Python == C bounded safe -> EQUIVALENT
    eq_py_c = prove_cross_language_equivalence(
        "def clamp_add(a, b):\n"
        "    if a < 0:\n        a = 0\n"
        "    if a > 100:\n        a = 100\n"
        "    if b < 0:\n        b = 0\n"
        "    if b > 100:\n        b = 100\n"
        "    return a + b\n",
        "int clamp_add(int a, int b) {\n"
        "    if (a < 0) { a = 0; }\n"
        "    if (a > 100) { a = 100; }\n"
        "    if (b < 0) { b = 0; }\n"
        "    if (b > 100) { b = 100; }\n"
        "    return a + b;\n"
        "}\n",
        old_lang="python",
        new_lang="c",
    )
    assert eq_py_c["equivalent"] is True and eq_py_c["status"] == "EQUIVALENT", f"Py==C failed: {eq_py_c}"

    # Python vs C -> I32_OVERFLOW
    eq_ovf = prove_cross_language_equivalence(
        "def add_fn(a, b):\n    return a + b\n",
        "int add_fn(int a, int b) { return a + b; }\n",
        old_lang="python",
        new_lang="c",
    )
    assert eq_ovf["equivalent"] is False and eq_ovf["status"] == "NON_EQUIVALENT"
    assert eq_ovf["divergence_kind"] == "I32_OVERFLOW", f"Expected I32_OVERFLOW: {eq_ovf}"
    assert eq_ovf["counterexample"] is not None

    # Python vs C -> NEG_DIV_SEMANTICS
    eq_div = prove_cross_language_equivalence(
        "def div_fn(a, b):\n    if b == 0:\n        return 0\n    return a // b\n",
        "int div_fn(int a, int b) { if (b == 0) { return 0; } return a / b; }\n",
        old_lang="python",
        new_lang="c",
    )
    assert eq_div["equivalent"] is False and eq_div["status"] == "NON_EQUIVALENT"
    assert eq_div["divergence_kind"] == "NEG_DIV_SEMANTICS", f"Expected NEG_DIV_SEMANTICS: {eq_div}"
    assert eq_div["counterexample"] is not None

    # Python == WASM safe_clamp_add
    eq_py_wasm = prove_cross_language_equivalence(
        demos["safe_clamp_add"]["reference_python"],
        "demo:safe_clamp_add",
        old_lang="python",
        new_lang="wasm",
    )
    assert eq_py_wasm["equivalent"] is True and eq_py_wasm["status"] == "EQUIVALENT", f"Py==WASM failed: {eq_py_wasm}"

    # Python vs WASM i32_wrap_calc -> NON_EQUIVALENT
    eq_wasm_div = prove_cross_language_equivalence(
        demos["i32_wrap_calc"]["reference_python"],
        "demo:i32_wrap_calc",
        old_lang="python",
        new_lang="wasm",
    )
    assert eq_wasm_div["equivalent"] is False and eq_wasm_div["divergence_kind"] in ("I32_OVERFLOW", "NEG_DIV_SEMANTICS"), (
        f"Expected WASM divergence: {eq_wasm_div}"
    )
    print(
        f"   PASS: WASM (bắt {wasm_bug_kinds}), C-subset (loop+array+sink), "
        f"và Cross-Equiv (EQUIVALENT / I32_OVERFLOW / NEG_DIV_SEMANTICS / Py<->WASM) đạt chuẩn."
    )


def test_pcp_bundle_poc_and_tamper_detection() -> None:
    print("[13/14] Kiểm tra Gói chứng chỉ PCP SHA-256, PoC thực thi & Chống giả mạo...")
    src = "def safe_ratio(a, b):\n    return a // b\n"
    bundle = build_pcp_bundle(src, language="python")
    assert bundle["ok"] is True, f"build_pcp_bundle failed: {bundle}"
    assert bundle["status"] == "VERIFIED_PCP", f"Expected VERIFIED_PCP, got {bundle['status']}"
    assert bundle["schema_version"] == "hyperion.pcp/1.0"

    expected_hashes = (
        "source_sha256",
        "patched_sha256",
        "diff_sha256",
        "proof_payload_sha256",
        "bundle_sha256",
    )
    hashes = bundle["hashes"]
    assert set(expected_hashes).issubset(hashes.keys())
    for k in expected_hashes:
        val = hashes[k]
        assert isinstance(val, str) and len(val) == 64 and all(ch in "0123456789abcdef" for ch in val), (
            f"Invalid SHA-256 hash for {k}: {val!r}"
        )

    assert len(bundle["pocs"]) >= 1, "Expected at least 1 executable PoC"
    with tempfile.TemporaryDirectory() as tmp:
        poc_path = Path(tmp) / bundle["pocs"][0]["filename"]
        poc_path.write_text(bundle["pocs"][0]["poc_code"], encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, str(poc_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=15,
        )
        assert proc.returncode == 0, f"PoC exited {proc.returncode}: {proc.stderr} | {proc.stdout}"
        assert "[HYPERION PoC] REPRODUCED" in proc.stdout, f"Unexpected PoC stdout: {proc.stdout}"

    v_ok = verify_pcp_bundle(bundle)
    assert v_ok["ok"] is True and v_ok["valid"] is True, f"Expected valid PCP bundle: {v_ok}"
    assert v_ok["tampered_fields"] == []
    assert v_ok["reverify_bugs_after"] == 0

    tampered_code = copy.deepcopy(bundle)
    tampered_code["patched_code"] = tampered_code["patched_code"] + "\n# tampered\n"
    v_bad_code = verify_pcp_bundle(tampered_code)
    assert v_bad_code["valid"] is False and len(v_bad_code["tampered_fields"]) >= 1, (
        f"Expected tampered patched_code failure: {v_bad_code}"
    )

    tampered_proof = copy.deepcopy(bundle)
    tampered_proof["proof"]["smt_queries"] = int(tampered_proof["proof"].get("smt_queries", 0)) + 99
    v_bad_proof = verify_pcp_bundle(tampered_proof)
    assert v_bad_proof["valid"] is False and len(v_bad_proof["tampered_fields"]) >= 1, (
        f"Expected tampered proof failure: {v_bad_proof}"
    )
    print("   PASS: PCP SHA-256 (5 mã băm), subprocess PoC exit 0 & chống giả mạo đạt chuẩn.")


def test_arena_ultra_rest_mcp14_and_cli() -> None:
    print("[14/14] Kiểm tra Đấu trường Arena SQLite, REST Ultra, MCP 14 tools & 6 cờ CLI mới...")
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        arena = ArenaEngine(db_path=tmp_dir / "arena_test.sqlite3")
        buggy_py = "def div_check(a, b):\n    return a // b\n"
        created = arena.create_match("Test Red vs Blue", buggy_py, language="python")
        assert created["ok"] is True, f"create_match failed: {created}"
        mid = int(created["match"]["id"])

        atk = arena.submit_red_attack(mid, agent="Red-Test")
        assert atk["ok"] is True, f"submit_red_attack failed: {atk}"
        defn = arena.submit_blue_defense(mid, agent="Blue-Test")
        assert defn["ok"] is True, f"submit_blue_defense failed: {defn}"
        rnd = arena.run_auto_round(mid)
        assert rnd["ok"] is True, f"run_auto_round failed: {rnd}"
        lb = arena.get_leaderboard()
        assert len(lb) >= 2, f"Expected Arena leaderboard entries, got {lb}"

        srv, port = create_server(host="127.0.0.1", preferred_port=18767)
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        try:
            base = f"http://127.0.0.1:{port}"

            def get_json(path: str) -> dict:
                with urllib.request.urlopen(f"{base}{path}", timeout=20) as r:
                    assert r.status == 200
                    return json.loads(r.read().decode("utf-8"))

            def post_json(path: str, payload: dict) -> dict:
                req = urllib.request.Request(
                    f"{base}{path}",
                    data=json.dumps(payload).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=25) as r:
                    assert r.status == 200
                    return json.loads(r.read().decode("utf-8"))

            demos = get_json("/api/wasm-demos")
            assert "mem_oob_and_div" in demos

            oct_http = post_json("/api/octagon", {
                "language": "python",
                "code": "def f(x):\n    arr = [1, 2, 3, 4]\n    s = 0\n    for i in range(4):\n        s = s + arr[i]\n    return s + x\n",
            })
            assert oct_http["ok"] is True and oct_http["interval_vs_octagon"]["false_positives_eliminated"] >= 1

            fuzz_http = post_json("/api/concolic-fuzz", {
                "language": "python",
                "code": "def g(x, y):\n    if x * 7 + y == 91:\n        return 10 // (x - 13)\n    return x\n",
                "max_iterations": 80,
                "smt_budget": 24,
            })
            assert fuzz_http["ok"] is True and fuzz_http["smt_solved"] >= 1

            tr_http = post_json("/api/solver-trace", {
                "language": "python",
                "code": "def h(a):\n    if a > 5 and a < 1:\n        return -1\n    return a\n",
            })
            assert tr_http["ok"] is True and tr_http["solver_steps"] and tr_http["ir_timeline"]

            wasm_http = post_json("/api/wasm-inspect", {"demo_name": "mem_oob_and_div"})
            assert wasm_http["ok"] is True and wasm_http["total_bugs"] >= 1

            ceq_http = post_json("/api/cross-equiv", {
                "old_lang": "python",
                "new_lang": "c",
                "old_code": "def f(a, b):\n    return a + b\n",
                "new_code": "int f(int a, int b) { return a + b; }\n",
            })
            assert ceq_http["ok"] is True and ceq_http["divergence_kind"] == "I32_OVERFLOW"

            pcp_http = post_json("/api/pcp/build", {"language": "python", "code": buggy_py})
            assert pcp_http["status"] == "VERIFIED_PCP"
            vpcp_http = post_json("/api/pcp/verify", {"bundle": pcp_http})
            assert vpcp_http["valid"] is True

            ac = post_json("/api/arena/create", {"title": "HTTP Match", "code": buggy_py, "language": "python"})
            assert ac["ok"] is True
            http_mid = int(ac["match"]["id"])
            ar = post_json("/api/arena/auto-round", {"match_id": http_mid})
            assert ar["ok"] is True
            assert get_json("/api/arena/matches")["matches"]
            assert get_json("/api/arena/leaderboard")["leaderboard"]

            mcp_tools = post_json("/mcp", {"jsonrpc": "2.0", "id": 100, "method": "tools/list", "params": {}})
            tool_names = {tool["name"] for tool in mcp_tools["result"]["tools"]}
            assert len(tool_names) == 14, f"Expected 14 MCP tools, got {len(tool_names)}: {tool_names}"
            assert {
                "hyperion_concolic_fuzz",
                "hyperion_octagon_analyze",
                "hyperion_cross_lang_equiv",
                "hyperion_build_pcp",
                "hyperion_arena_action",
            }.issubset(tool_names)

            mcp_prompts = post_json("/mcp", {"jsonrpc": "2.0", "id": 101, "method": "prompts/list", "params": {}})
            prompt_names = {p["name"] for p in mcp_prompts["result"]["prompts"]}
            assert "ultra_red_blue_audit" in prompt_names, f"Missing ultra_red_blue_audit prompt: {prompt_names}"

            call_oct = post_json("/mcp", {
                "jsonrpc": "2.0",
                "id": 102,
                "method": "tools/call",
                "params": {
                    "name": "hyperion_octagon_analyze",
                    "arguments": {
                        "language": "python",
                        "code": "def f(x):\n    arr = [1, 2, 3, 4]\n    s = 0\n    for i in range(4):\n        s = s + arr[i]\n    return s + x\n",
                    },
                },
            })
            assert call_oct["result"]["isError"] is False
            assert call_oct["result"]["structuredContent"]["interval_vs_octagon"]["octagon_proven_safe"] >= 1

            call_pcp = post_json("/mcp", {
                "jsonrpc": "2.0",
                "id": 103,
                "method": "tools/call",
                "params": {
                    "name": "hyperion_build_pcp",
                    "arguments": {"action": "build", "language": "python", "code": buggy_py},
                },
            })
            assert call_pcp["result"]["isError"] is False
            assert call_pcp["result"]["structuredContent"]["status"] == "VERIFIED_PCP"
        finally:
            srv.shutdown()
            srv.server_close()

        # CLI checks for all 6 new flags
        oct_file = tmp_dir / "oct.py"
        oct_file.write_text(
            "def sum_four(x):\n    arr = [1, 2, 3, 4]\n    s = 0\n    for i in range(4):\n        s = s + arr[i]\n    return s + x\n",
            encoding="utf-8",
        )
        fuzz_file = tmp_dir / "fuzz.py"
        fuzz_file.write_text(
            "def magic(x, y):\n    if x * 7 + y == 91:\n        return 100 // (x - 13)\n    return x\n",
            encoding="utf-8",
        )
        py_ovf = tmp_dir / "ovf.py"
        py_ovf.write_text("def add_fn(a, b):\n    return a + b\n", encoding="utf-8")
        c_ovf = tmp_dir / "ovf.c"
        c_ovf.write_text("int add_fn(int a, int b) { return a + b; }\n", encoding="utf-8")
        bug_file = tmp_dir / "bug.py"
        bug_file.write_text(buggy_py, encoding="utf-8")
        pcp_out = tmp_dir / "bundle.pcp.json"

        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        def run_cli(*cli_args: str) -> subprocess.CompletedProcess:
            return subprocess.run(
                [sys.executable, str(ROOT / "main.py"), *cli_args],
                capture_output=True,
                text=True,
                encoding="utf-8",
                env=env,
                timeout=30,
            )

        r_oct = run_cli("--octagon", str(oct_file), "--json")
        assert r_oct.returncode == 0 and json.loads(r_oct.stdout)["ok"] is True, r_oct.stderr

        r_fuzz = run_cli("--concolic-fuzz", str(fuzz_file), "--iterations", "80", "--smt-budget", "24", "--json")
        assert r_fuzz.returncode == 0 and json.loads(r_fuzz.stdout)["smt_solved"] >= 1, r_fuzz.stderr

        r_wasm = run_cli("--inspect-wasm", "demo:mem_oob_and_div", "--json")
        assert r_wasm.returncode == 0 and json.loads(r_wasm.stdout)["total_bugs"] >= 1, r_wasm.stderr

        r_ceq = run_cli("--cross-equiv", str(py_ovf), str(c_ovf), "--json")
        assert r_ceq.returncode == 0 and json.loads(r_ceq.stdout)["divergence_kind"] == "I32_OVERFLOW", r_ceq.stderr

        r_bpcp = run_cli("--build-pcp", str(bug_file), "--pcp-out", str(pcp_out), "--json")
        assert r_bpcp.returncode == 0 and pcp_out.exists(), r_bpcp.stderr
        assert json.loads(r_bpcp.stdout)["status"] == "VERIFIED_PCP"

        r_vpcp = run_cli("--verify-pcp", str(pcp_out), "--json")
        assert r_vpcp.returncode == 0 and json.loads(r_vpcp.stdout)["valid"] is True, r_vpcp.stderr
    print("   PASS: Arena SQLite, toàn bộ endpoint ULTRA, MCP 14 tools + prompt & 6 cờ CLI đạt chuẩn.")


def main() -> int:
    t0 = time.perf_counter()
    test_hardware_and_safety_governor()
    test_polyglot_frontends_cfg_and_optimizer()
    test_smt_symbolic_dead_branches_and_trace()
    test_testgen_equivalence_and_mutant_killer()
    test_in_memory_mutation_engine()
    test_corpus_and_multiprocessing_orchestrator()
    test_http_server_and_all_new_apis()
    test_mcp_stdio_and_semantic_git_diff()
    test_cegis_verified_auto_patch()
    test_interprocedural_security_sarif_rest_mcp()
    test_octagon_concolic_and_solver_tracer()
    test_wasm_c_lifters_and_cross_lang_equiv()
    test_pcp_bundle_poc_and_tamper_detection()
    test_arena_ultra_rest_mcp14_and_cli()
    dt = time.perf_counter() - t0
    print(f"\nHOÀN TẤT: TOÀN BỘ 14 BỘ KIỂM THỬ HYPERION ĐẠT CHUẨN trong {dt:.2f} giây.")
    return 0


if __name__ == "__main__":
    import multiprocessing
    multiprocessing.freeze_support()
    raise SystemExit(main())
