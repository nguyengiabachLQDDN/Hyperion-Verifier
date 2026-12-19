# HYPERION ULTRA — Nền tảng Kiểm chứng Hình thức Đa ngôn ngữ, Fuzzer Concolic, WASM/C & Đấu trường MCP Red vs Blue

**HYPERION ULTRA** là nền tảng phân tích mã nguồn đa ngôn ngữ (Python, TypeScript/JS, C-subset & nhị phân WebAssembly `.wasm`) và kiểm chứng phần mềm **100% Portable**, vận hành hoàn toàn bằng thư viện chuẩn Python 3.10+ và mô-đun trình duyệt thuần (không phụ thuộc CDN ngoài, không cần `node_modules`). Hệ thống có thể chạy trực tiếp từ ổ cứng rời `Win10_SSD` trên bất kỳ máy Windows nào mà không cần cài đặt gói vào ổ hệ thống.

![Hyperion Verifier Studio Preview](docs/studio-preview.png)

## Overview (English Summary)

**HYPERION ULTRA** is a zero-dependency formal verification, concolic fuzzing, binary analysis, and adversarial MCP benchmarking workbench built solely on the Python 3.10+ standard library and zero-bundler TypeScript/JavaScript assets.

- **Polyglot SSA IR & `DPLL(T)` SMT Core**: Lifts Python, TypeScript/DSL, C-subset, and `.wasm` binaries into a Unified SSA IR with CFG/dominator/DFG analysis, interval + taint abstract interpretation, and an in-house `DPLL(T)` solver.
- **Octagon DBM Relational Domain (`hyperion/analysis/octagon.py`)**: Tracks `±x ± y ≤ c` relational bounds over a `2n × 2n` Difference-Bound Matrix with Floyd-Warshall strong closure to prove bounded accesses (`0 ≤ i < len`) safe and eliminate Interval false positives.
- **Concolic Hybrid Fuzzer (`hyperion/fuzzer/concolic.py`) & Time-Travel `DPLL(T)` Tracer (`hyperion/solver/tracer.py`)**: Combines edge-coverage fuzzing with `DPLL(T)` path-prefix branch negation (cracking linear arithmetic guards such as `x * 7 + y == 91`) and step-by-step tracing of `DECISION`, `UNIT_PROP`, `THEORY_CHECK`, `CONFLICT`, `BACKJUMP`, `SAT`, and `UNSAT` phases.
- **`.wasm` Binary Lifter, C-Subset Lifter & Cross-Language Equivalence (`hyperion/frontends/wasm_lifter.py`, `hyperion/frontends/c_lifter.py`, `hyperion/equivalence/cross_lang.py`)**: Decodes real WebAssembly binaries (`\x00asm`), parses C loops/arrays/taint sinks, and checks semantic equivalence across `Python / TS / C / WASM`, catching `I32_OVERFLOW`, `NEG_DIV_SEMANTICS`, and `TRAP_MISMATCH`.
- **CEGIS Verified Auto-Patch & Proof-Carrying Patch (PCP) SHA-256 (`hyperion/autofix/`, `hyperion/pcp/`)**: Synthesizes minimal verified patches across Python and TypeScript/JS, generates standalone executable PoC reproducers (`.py` / `.mjs`), and wraps every patch in a tamper-evident `hyperion.pcp/1.0` bundle signed by 5 canonical SHA-256 hashes.
- **Inter-Procedural Call-Graph Taint & SARIF 2.1.0 (`hyperion/security/`)**: Tracks multi-hop taint flows and cycles across files, maps findings to CWE rules (`CWE-369`, `CWE-125`, `CWE-89`, `CWE-617`), and exports SARIF 2.1.0 reports with `codeFlows`.
- **Stateful Red vs Blue MCP Arena & 14 MCP Tools (`hyperion/arena/`, `hyperion/mcp/server.py`)**: Runs persistent SQLite ELO matches between Red exploit finders and Blue CEGIS defenders, exposed over **Stdio JSON-RPC 2.0** (`python main.py --mcp`) and **Streamable HTTP** (`POST /mcp`) alongside prompts `auto_fix_verified` and `ultra_red_blue_audit`.
- **Automated Test Synthesis, Mutation Killing & Hardware Protection**: Generates `pytest`, `vitest`, and `jest` suites backed by the `IRInterpreter` VM, kills `SURVIVED` mutants with `DPLL(T)`, detects `UNSAT` dead branches, runs SQLite with `PRAGMA journal_mode=MEMORY;`, throttles workers to `BELOW_NORMAL_PRIORITY_CLASS`, and trips an emergency stop under `50ms`.
- **Web Studio (5 Main Tabs)**: Interactive Vietnamese-first UI with Warm-Dark (`#141413`) and Warm-Light (`#faf9f5`) themes, real-time oscilloscope, interactive CFG canvas, and Tab 5 (`Xưởng Ultra & Đấu trường`) with 4 sub-tabs (`http://127.0.0.1:8765/`).

---

## Giao diện Web Studio (5 Tab chính — Warm-Dark & Warm-Light)

Giao diện `Web Studio` được thiết kế tối giản theo bảng màu tương phản dịu mắt (hỗ trợ chuyển đổi trực tiếp giữa **Giao diện Tối `#141413`** và **Giao diện Sáng `#faf9f5`**), tối ưu vừa khít một hàng ở độ phân giải chuẩn `1280x800`:

- **Thanh bên chuyển nhanh 2 ngăn**: Chuyển đổi tức thì giữa **Cấu hình & An toàn** (chế độ chạy, nguồn mã, vùng nhớ đệm RAM ép tải, ngưỡng RAM trống) và **Danh sách hàm** đã phân tích.
- **Tab 1 — Hiệu năng & Luồng xử lý**: Biểu đồ dao động phần cứng thời gian thực (CPU%, RAM trống%, SMT/giây, Đột biến/giây) đặt cạnh bảng chỉ số động cơ và luồng theo dõi tiến trình / nhân chứng lỗi.
- **Tab 2 — Đồ thị CFG, Nhánh chết & Tua vết**: Vẽ đồ thị luồng điều khiển (`CFG`), cây chế ngự, luồng dữ liệu `DFG`, tô nổi các nhánh chết `UNSAT` và điều khiển tua từng bước (`Bước trước` / `Bước tiếp`) trạng thái biến thực tế.
- **Tab 3 — Sinh Unit Test & Kiểm chứng Refactor**: Gồm 5 ngăn con (**Phân tích nhanh**, **Sinh Unit Test**, **Kiểm chứng Refactor**, **Kiểm chứng Git & MCP**, **Tự vá lỗi CEGIS & Quét SARIF**) giúp quét `git diff` ngữ nghĩa, sao chép cấu hình MCP, tự sinh bản vá đã kiểm chứng toán học, xem đồ thị chuỗi taint liên hàm và tải báo cáo SARIF 2.1.0.
- **Tab 4 — Diệt Mutant SMT & Xếp hạng**: Bảng ma trận đột biến trên RAM, nút tiêu diệt mutant sống sót bằng SMT và bảng xếp hạng benchmark đa máy trên SQLite.
- **Tab 5 — Xưởng Ultra & Đấu trường**: Phân tách 4 ngăn con toàn chiều rộng cho toàn bộ năng lực **HYPERION ULTRA**:
  1. **Concolic Fuzzer & Octagon DBM**: Soạn thảo Python/TS/C, biểu đồ vùng phủ cạnh CFG theo vòng lặp, thống kê loại bỏ cảnh báo giả bằng bất biến `Octagon DBM` và hồ sơ lỗi.
  2. **WASM, C & Tương đương đa ngôn ngữ**: Kéo thả/tải tệp nhị phân `.wasm` hoặc chọn 3 mẫu demo (`safe_clamp_add`, `mem_oob_and_div`, `i32_wrap_calc`), xem IR SSA nâng lên và đối chiếu song song `Python / TS / C / WASM`.
  3. **Time-Travel DPLL(T) & Chứng chỉ PCP**: Tua từng bước trạng thái bộ giải `DPLL(T)` kèm bảng dòng thời gian `SSA/Interval/Octagon`; tạo gói chứng chỉ `PCP SHA-256`, xem mã tái hiện lỗi PoC, kiểm tra chữ ký và thử giả mạo trực tiếp.
  4. **Đấu trường MCP Red vs Blue**: Khởi tạo trận đấu đối kháng, chạy 1 vòng tự động (`Red tấn công` → `Blue phòng thủ CEGIS` → trọng tài kiểm chứng), theo dõi diễn biến trực tiếp và bảng xếp hạng ELO trên SQLite.

## Kiến trúc 5 Động cơ HYPERION ULTRA & Bộ Công cụ Thực chiến

1. **Phân tích quan hệ Octagon DBM (`hyperion/analysis/octagon.py`)**:
   - Dùng ma trận giới hạn hiệu `2n × 2n` (`±x ± y ≤ c`) kết hợp bao đóng Floyd-Warshall để suy luận chính xác bất biến tuyến tính giữa chỉ số vòng lặp và độ dài mảng (`0 ≤ i < len`), chứng minh an toàn và loại bỏ cảnh báo `BUFFER_INDEX_OOB` giả từ phân tích miền khoảng.
2. **Concolic Hybrid Fuzzer (`hyperion/fuzzer/concolic.py`) & Time-Travel `DPLL(T)` Tracer (`hyperion/solver/tracer.py`)**:
   - Kết hợp fuzzing có bitmap độ phủ cạnh CFG trên `IRInterpreter` với phủ định nhánh đường chạy bằng `DPLL(T)` để phá các chốt số học khó (ví dụ `x * 7 + y == 91`) và săn lỗi thực thi (`DIV_BY_ZERO`, `BUFFER_OOB`, `ASSERTION_VIOLATION`, `TAINT_REACHABLE`).
   - Ghi vết chi tiết từng pha `QUERY_START`, `DECISION`, `UNIT_PROP`, `THEORY_CHECK`, `CONFLICT`, `BACKJUMP`, `SAT`, `UNSAT` gắn với trạng thái `Interval` và `Octagon` trên từng khối cơ bản.
3. **Nâng nhị phân `.wasm`, C-Subset Lifter & Kiểm chứng Tương đương Đa ngôn ngữ (`hyperion/frontends/wasm_lifter.py`, `hyperion/frontends/c_lifter.py`, `hyperion/equivalence/cross_lang.py`)**:
   - Giải mã trực tiếp tệp nhị phân WebAssembly (`\x00asm`, LEB128, các section Type/Function/Memory/Export/Code) cùng 3 mẫu tích hợp sẵn (`safe_clamp_add`, `mem_oob_and_div`, `i32_wrap_calc`).
   - Phân tích cú pháp tập con C (`for`/`while`, mảng cố định, phép toán bit, sink `system`/`strcpy`/`sql_exec`...) và đối chiếu ngữ nghĩa chéo `Python / TS / C / WASM`, phân loại chính xác `I32_OVERFLOW`, `NEG_DIV_SEMANTICS`, `TRAP_MISMATCH` và `VALUE_MISMATCH`.
4. **PoC Thực thi Ngay & Chứng chỉ Vá lỗi PCP SHA-256 (`hyperion/pcp/bundle.py`)**:
   - Sinh mã tái hiện lỗi độc lập (`poc_code`) chạy thẳng bằng Python (`.py`) hoặc Node.js (`.mjs`) có sẵn stub mô phỏng sink, in `[HYPERION PoC] REPRODUCED ...` và thoát mã `0` khi tái hiện thành công.
   - Đóng gói bản vá CEGIS cùng 5 mã băm SHA-256 chuẩn hóa (`source_sha256`, `patched_sha256`, `diff_sha256`, `proof_payload_sha256`, `bundle_sha256`) theo lược đồ `hyperion.pcp/1.0`; bộ xác thực độc lập tự tính lại mã băm và tái chạy kiểm chứng `DPLL(T)` trên `patched_code` để phát hiện mọi hành vi giả mạo (`tampered_fields`).
5. **Đấu trường MCP Red vs Blue (`hyperion/arena/engine.py`) & Cốt lõi Kiểm chứng Hiện hữu**:
   - Lưu trữ trận đấu và điểm ELO tác tử (`arena_matches`, `arena_agents`) trong SQLite chạy chế độ RAM (`PRAGMA journal_mode=MEMORY;`).
   - Kết nối trực tiếp với **CEGIS Auto-Patch** (`hyperion/autofix/`), **Taint liên hàm & SARIF 2.1.0** (`hyperion/security/`), **Sinh Unit Test (`pytest`/`vitest`/`jest`)**, **Diệt Mutant bằng SMT**, **Phát hiện nhánh chết `UNSAT`** và **Semantic Git Diff Smart/Strict Gate**.

## Máy chủ MCP (14 Công cụ & 2 Prompt)

Cung cấp **14 công cụ chuẩn MCP JSON-RPC 2.0** qua cả **Stdio** (`python main.py --mcp`) và **Streamable HTTP** (`http://127.0.0.1:8765/mcp`):

| Nhóm | Công cụ MCP |
|------|-------------|
| Kiểm chứng & Test | `hyperion_verify_refactor`, `hyperion_verify_git_diff`, `hyperion_find_bugs`, `hyperion_detect_dead_branches`, `hyperion_kill_mutants`, `hyperion_generate_tests`, `hyperion_trace_replay` |
| Tự vá & Bảo mật | `hyperion_auto_patch`, `hyperion_scan_sarif` |
| **HYPERION ULTRA** | `hyperion_concolic_fuzz`, `hyperion_octagon_analyze`, `hyperion_cross_lang_equiv`, `hyperion_build_pcp`, `hyperion_arena_action` |

- **Prompt tích hợp**: `auto_fix_verified` (tìm lỗi → tự vá CEGIS → chứng minh tương đương) và `ultra_red_blue_audit` (phân tích Octagon/Concolic → tấn công Red → vá Blue → xuất gói PCP).

Sinh đoạn cấu hình sẵn đường dẫn đúng theo ổ đĩa hiện tại:

```powershell
python main.py --print-mcp-config antigravity   # Dán vào ~/.gemini/config/mcp_config.json
python main.py --print-mcp-config claude        # Lệnh `claude mcp add` & .mcp.json
python main.py --print-mcp-config codex         # Khối TOML cho ~/.codex/config.toml
python main.py --print-mcp-config cursor        # Tệp .cursor/mcp.json
python main.py --print-mcp-config http          # Streamable HTTP tại http://127.0.0.1:8765/mcp
```

Ví dụ cấu hình Stdio cho **Antigravity** (`~/.gemini/config/mcp_config.json`):

```json
{
  "mcpServers": {
    "hyperion-verifier": {
      "command": "python",
      "args": ["G:/000 Bach/0000 Personal storage/Codebase/main.py", "--mcp"]
    }
  }
}
```

## Cơ chế Bảo vệ Phần cứng & Tuổi thọ `Win10_SSD`

- **Không ghi tệp tạm ra đĩa**: Toàn bộ AST, `Unified SSA IR`, đồ thị `CFG`, đường chạy ký hiệu và hàng ngàn bản đột biến được xử lý 100% trên RAM. SQLite (`data/benchmarks.sqlite3`, `data/arena.sqlite3`) chạy với `PRAGMA journal_mode=MEMORY;` để giảm tối đa số lần ghi flash lên ổ SSD.
- **Giữ Windows luôn mượt mà**: Các tiến trình con tự đặt mức ưu tiên `BELOW_NORMAL_PRIORITY_CLASS` (`0x00004000`) với chữ ký `HANDLE` 64-bit chuẩn trên Windows (`wintypes.HANDLE` / `ctypes.c_void_p`).
- **Cầu chì RAM & Dừng Khẩn Cấp**: Giám sát liên tục RAM trống hệ thống qua `GlobalMemoryStatusEx` và bộ nhớ tiến trình qua `GetProcessMemoryInfo`, tự động ngắt khi vượt ngưỡng an toàn, kèm nút **Dừng khẩn cấp** dừng tức thì dưới `50ms`.

## Hướng dẫn Khởi chạy Nhanh & Kiểm thử

1. **Mở giao diện Web Studio tiếng Việt (khuyên dùng)**:
   - Nhấp đúp `run_hyperion.bat` hoặc chạy `.\run_hyperion.ps1` rồi truy cập `http://127.0.0.1:8765/`.
   - Hoặc khởi chạy trực tiếp bằng Python (không ghi tệp `.pyc`):
     ```powershell
     $env:PYTHONDONTWRITEBYTECODE = "1"
     python main.py --port 8765
     ```
2. **Chấm điểm Benchmark đa nhân qua CLI**:
   ```powershell
   python main.py --benchmark-cli --scale 2
   ```
3. **Các lệnh kiểm chứng thực chiến, Semantic Git Diff & HYPERION ULTRA trên CLI**:
   ```powershell
   python main.py --gen-tests path\to\file.py --framework pytest
   python main.py --prove-equiv old.py new.py --lang python
   python main.py --kill-mutants file.py --lang python
   python main.py --dead-branches file.py --lang python
   python main.py --trace-replay file.py --inputs '{"x": 0}'
   python main.py --auto-patch file.py --lang python
   python main.py --scan-security . --sarif-out hyperion-report.sarif.json
   python main.py --verify-git-diff --repo . --markdown
   python main.py --install-hook path\to\your_repo
   python main.py --octagon path\to\file.py --json
   python main.py --concolic-fuzz path\to\file.py --iterations 120 --smt-budget 32 --json
   python main.py --inspect-wasm demo:mem_oob_and_div --json
   python main.py --cross-equiv old.py new.c --old-lang python --new-lang c --json
   python main.py --build-pcp path\to\file.py --pcp-out bundle.pcp.json
   python main.py --verify-pcp bundle.pcp.json --json
   python main.py --mcp
   ```
4. **Chạy toàn bộ 4 cổng kiểm thử tự động**:
   ```powershell
   $env:PYTHONDONTWRITEBYTECODE = "1"
   python tests/verify_all.py
   python tests/e2e_suite.py
   node --check web/dist/app.js
   python main.py --verify-git-diff --repo .
   ```
