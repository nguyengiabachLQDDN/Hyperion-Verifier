"""Máy chủ MCP (Model Context Protocol) 100% Zero-Dependency cho HYPERION.

Hỗ trợ song song 2 giao thức chuẩn MCP JSON-RPC 2.0:
  1. Stdio Transport (`python main.py --mcp`) — cho Antigravity, Claude Code, Codex CLI, Cursor.
  2. Streamable HTTP Transport (`POST /mcp`) — gắn trực tiếp vào máy chủ Web Studio.
"""

from collections import deque
import json
from pathlib import Path
import sys
import threading
import time
from typing import Any, Deque, Dict, List, Optional, Tuple

from hyperion import __version__
from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.analysis.octagon import analyze_octagon_source, run_octagon_analysis
from hyperion.arena import ArenaEngine
from hyperion.autofix import synthesize_verified_patch
from hyperion.config import ROOT_DIR
from hyperion.equivalence.cross_lang import prove_cross_language_equivalence
from hyperion.equivalence.prover import prove_equivalence
from hyperion.frontends.c_lifter import lift_c_source
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.frontends.wasm_lifter import (
    build_demo_wasm_modules,
    inspect_wasm_bytes,
    lift_wasm_base64,
    lift_wasm_bytes,
)
from hyperion.fuzzer import run_concolic_fuzz
from hyperion.gitdiff.verifier import verify_git_diff
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import IRFunction, IRModule
from hyperion.mutation.engine import IRInterpreter, kill_surviving_mutants
from hyperion.pcp import build_pcp_bundle, verify_pcp_bundle
from hyperion.security import build_sarif_report, scan_project_security
from hyperion.solver.tracer import trace_solver_and_ir
from hyperion.symbolic.engine import replay_function_trace, run_symbolic_execution
from hyperion.testgen.generator import generate_all_frameworks

MCP_PROTOCOL_VERSION = "2025-03-26"
SUPPORTED_PROTOCOL_VERSIONS = {"2025-03-26", "2024-11-05"}
MAX_CALL_LOG = 50


READ_ONLY_ANNOTATIONS = {
    "readOnlyHint": True,
    "destructiveHint": False,
    "idempotentHint": True,
    "openWorldHint": False,
}

ARENA_ACTION_ANNOTATIONS = {
    "readOnlyHint": False,
    "destructiveHint": False,
    "idempotentHint": False,
    "openWorldHint": False,
}


TOOL_DEFINITIONS: List[Dict[str, Any]] = [
    {
        "name": "hyperion_verify_refactor",
        "description": (
            "Chứng minh toán học xem Hàm Cũ và Hàm Mới (Python hoặc TypeScript/JS) có tương đương ngữ nghĩa "
            "hay không bằng Unified SSA IR và bộ giải DPLL(T). Nếu có sai khác, trả về chính xác vector đầu vào phản ví dụ."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "old_code": {"type": "string", "description": "Mã nguồn phiên bản gốc (Hàm Cũ)."},
                "new_code": {"type": "string", "description": "Mã nguồn phiên bản đã viết lại / refactor (Hàm Mới)."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript"],
                    "default": "python",
                    "description": "Ngôn ngữ nguồn: python hoặc typescript.",
                },
                "old_fn": {"type": "string", "description": "Tên hàm cụ thể ở bản cũ (tùy chọn)."},
                "new_fn": {"type": "string", "description": "Tên hàm cụ thể ở bản mới (tùy chọn)."},
            },
            "required": ["old_code", "new_code"],
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_verify_git_diff",
        "description": (
            "Quét git diff trong một kho Git cục bộ (working tree, staged hoặc khoảng commit base..head), "
            "ghép cặp các hàm Python/TypeScript bị sửa để kiểm chứng tương đương, tìm lỗi nghiêm trọng "
            "(DIV_BY_ZERO, BUFFER_OOB, TAINT_REACHABLE, ASSERTION_VIOLATION) và nhánh chết UNSAT."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "repo_path": {"type": "string", "default": ".", "description": "Đường dẫn kho Git cục bộ."},
                "mode": {
                    "type": "string",
                    "enum": ["working", "staged", "range"],
                    "default": "working",
                    "description": "Chế độ diff: working (HEAD -> working), staged (HEAD -> index), range (base..head).",
                },
                "base_ref": {"type": "string", "default": "HEAD", "description": "Commit/nhánh gốc khi mode='range'."},
                "head_ref": {"type": "string", "default": "", "description": "Commit/nhánh đích khi mode='range'."},
                "strict": {
                    "type": "boolean",
                    "default": False,
                    "description": "False = Smart Gate (chặn lỗi nghiêm trọng, cảnh báo đổi hành vi); True = chặn cả NON_EQUIVALENT.",
                },
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_find_bugs",
        "description": (
            "Chạy Diễn dịch Trừu tượng (Interval + Taint) và Thực thi Ký hiệu DPLL(T) trên đoạn mã hoặc tệp nguồn "
            "để tìm lỗi chia 0, tràn mảng, vi phạm assert hoặc luồng taint vào sink nguy hiểm kèm đầu vào tái hiện."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Đoạn mã nguồn cần kiểm tra (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp mã nguồn cục bộ (thay cho code)."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript"],
                    "default": "python",
                },
                "fn_name": {"type": "string", "description": "Tên hàm muốn tập trung phân tích (tùy chọn)."},
                "max_paths": {"type": "integer", "default": 80, "minimum": 8, "maximum": 512},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_detect_dead_branches",
        "description": (
            "Phát hiện các nhánh điều kiện mâu thuẫn không bao giờ đạt tới được (UNSAT dead branches) "
            "trên mã Python hoặc TypeScript/JS."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Mã nguồn đầu vào (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp cục bộ."},
                "language": {"type": "string", "enum": ["python", "typescript"], "default": "python"},
                "fn_name": {"type": "string", "description": "Tên hàm cụ thể (tùy chọn)."},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_kill_mutants",
        "description": (
            "Chạy kiểm thử đột biến 100% trên RAM (AOR, ROR, LCR, CR, BSR) rồi dùng bộ giải DPLL(T) "
            "lập truy vấn vi phân tìm đầu vào tiêu diệt các đột biến còn sống sót (SURVIVED)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Mã nguồn đầu vào (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp cục bộ."},
                "language": {"type": "string", "enum": ["python", "typescript"], "default": "python"},
                "fn_name": {"type": "string", "description": "Tên hàm cụ thể (tùy chọn)."},
                "max_mutants": {"type": "integer", "default": 60, "minimum": 4, "maximum": 256},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_generate_tests",
        "description": (
            "Tự động sinh bộ Unit Test hoàn chỉnh cho pytest, vitest hoặc jest với giá trị kỳ vọng xác thực "
            "bởi máy ảo IRInterpreter và các ca kiểm thử diệt đột biến."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Mã nguồn đầu vào (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp cục bộ."},
                "language": {"type": "string", "enum": ["python", "typescript"], "default": "python"},
                "framework": {
                    "type": "string",
                    "enum": ["pytest", "vitest", "jest"],
                    "default": "pytest",
                },
                "fn_name": {"type": "string", "description": "Tên hàm cụ thể (tùy chọn)."},
                "kill_mutants": {"type": "boolean", "default": True},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_trace_replay",
        "description": (
            "Tua từng bước đường chạy thực thi trên Unified SSA IR với bộ tham số đầu vào JSON cụ thể, "
            "trả về trạng thái biến, khoảng giá trị và điểm trap lỗi ở từng lệnh."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Mã nguồn đầu vào (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp cục bộ."},
                "inputs": {
                    "type": "object",
                    "description": "Đối tượng JSON chứa tham số đầu vào (ví dụ {\"k\": 5}).",
                },
                "language": {"type": "string", "enum": ["python", "typescript"], "default": "python"},
                "fn_name": {"type": "string", "description": "Tên hàm cụ thể (tùy chọn)."},
            },
            "required": ["inputs"],
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_auto_patch",
        "description": (
            "Tự động tổng hợp và kiểm chứng toán học bản vá lỗi (DIV_BY_ZERO, BUFFER_OOB, TAINT_REACHABLE, "
            "ASSERTION_VIOLATION) bằng vòng lặp CEGIS kèm diff hợp nhất và chứng chỉ bảo toàn đường chạy an toàn."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Đoạn mã nguồn cần tự vá (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp mã nguồn cục bộ (thay cho code)."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript"],
                    "default": "python",
                    "description": "Ngôn ngữ nguồn: python hoặc typescript.",
                },
                "fn_name": {"type": "string", "description": "Tên hàm mục tiêu muốn vá (tùy chọn)."},
                "max_iterations": {
                    "type": "integer",
                    "default": 8,
                    "minimum": 1,
                    "maximum": 32,
                    "description": "Số vòng lặp CEGIS tối đa khi sửa nhiều lỗi nối tiếp.",
                },
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_scan_sarif",
        "description": (
            "Quét đồ thị lời gọi liên hàm để phát hiện chuỗi luồng Taint nhiều bước và lỗi bảo mật "
            "trên tệp hoặc toàn dự án Python/TypeScript, tùy chọn xuất kèm báo cáo chuẩn SARIF 2.1.0."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "target_path": {
                    "type": "string",
                    "default": ".",
                    "description": "Đường dẫn thư mục hoặc tệp mã nguồn cần quét.",
                },
                "max_files": {
                    "type": "integer",
                    "default": 60,
                    "minimum": 1,
                    "maximum": 500,
                    "description": "Số lượng tệp tối đa được quét.",
                },
                "include_tests": {
                    "type": "boolean",
                    "default": False,
                    "description": "Có quét cả các tệp kiểm thử hay không.",
                },
                "include_sarif": {
                    "type": "boolean",
                    "default": False,
                    "description": "True để đính kèm báo cáo chuẩn SARIF 2.1.0 ở trường 'sarif'.",
                },
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_concolic_fuzz",
        "description": (
            "Chạy kiểm thử mờ lai ghép Concolic dẫn đường bằng SMT DPLL(T) trên mã Python, TypeScript/JS hoặc C "
            "để mở rộng độ phủ nhánh CFG và săn đầu vào gây sập chương trình."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Đoạn mã nguồn cần fuzz (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp mã nguồn cục bộ."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript", "c"],
                    "default": "python",
                    "description": "Ngôn ngữ nguồn: python, typescript hoặc c.",
                },
                "fn_name": {"type": "string", "description": "Tên hàm mục tiêu (tùy chọn)."},
                "max_iterations": {"type": "integer", "default": 120, "minimum": 1, "maximum": 2000},
                "smt_budget": {"type": "integer", "default": 32, "minimum": 0, "maximum": 512},
                "seed": {"type": "integer", "default": 42},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_octagon_analyze",
        "description": (
            "Chạy phân tích trừu tượng quan hệ Octagon DBM (2n x 2n) để suy diễn bất biến dạng ±x ± y ≤ c, "
            "chứng minh an toàn truy cập mảng và loại bỏ cảnh báo dương tính giả so với miền khoảng."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "code": {"type": "string", "description": "Đoạn mã nguồn cần phân tích (hoặc truyền file_path)."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp mã nguồn cục bộ."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript", "c"],
                    "default": "python",
                    "description": "Ngôn ngữ nguồn: python, typescript hoặc c.",
                },
                "fn_name": {"type": "string", "description": "Tên hàm mục tiêu (tùy chọn)."},
            },
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_cross_lang_equiv",
        "description": (
            "Kiểm chứng tương đương ngữ nghĩa xuyên ngôn ngữ giữa Python, TypeScript/JS, C và WebAssembly (.wasm), "
            "phát hiện tràn số 32-bit (I32_OVERFLOW), khác biệt chia số âm (NEG_DIV_SEMANTICS) và sai lệch bẫy lỗi."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "old_code": {"type": "string", "description": "Mã nguồn gốc (hoặc chuỗi base64/demo:<name> cho WASM)."},
                "new_code": {"type": "string", "description": "Mã nguồn đối chiếu (hoặc chuỗi base64/demo:<name> cho WASM)."},
                "old_lang": {
                    "type": "string",
                    "enum": ["python", "typescript", "c", "wasm"],
                    "default": "python",
                },
                "new_lang": {
                    "type": "string",
                    "enum": ["python", "typescript", "c", "wasm"],
                    "default": "c",
                },
                "old_fn": {"type": "string", "description": "Tên hàm ở bản cũ (tùy chọn)."},
                "new_fn": {"type": "string", "description": "Tên hàm ở bản mới (tùy chọn)."},
            },
            "required": ["old_code", "new_code"],
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_build_pcp",
        "description": (
            "Tạo gói chứng chỉ vá lỗi mang chữ ký SHA-256 (PCP) kèm PoC tái hiện chạy ngay, "
            "hoặc kiểm định tính toàn vẹn của một gói PCP sẵn có."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "action": {
                    "type": "string",
                    "enum": ["build", "verify"],
                    "default": "build",
                    "description": "Chế độ: 'build' để tạo gói PCP mới, 'verify' để xác thực gói PCP.",
                },
                "code": {"type": "string", "description": "Mã nguồn cần tạo PCP (khi action='build')."},
                "file_path": {"type": "string", "description": "Đường dẫn tệp mã nguồn (khi action='build')."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript", "c"],
                    "default": "python",
                },
                "fn_name": {"type": "string", "description": "Tên hàm mục tiêu (tùy chọn)."},
                "bundle": {"type": "object", "description": "Đối tượng JSON gói PCP cần kiểm tra (khi action='verify')."},
            },
            "required": ["action"],
        },
        "annotations": READ_ONLY_ANNOTATIONS,
    },
    {
        "name": "hyperion_arena_action",
        "description": (
            "Điều khiển Đấu trường kiểm chứng đối kháng Red vs Blue lưu bền vững trên SQLite: "
            "tạo trận đấu, gửi đòn tấn công Red, gửi bản vá phòng thủ Blue CEGIS, chạy vòng tự động, xem trạng thái và bảng xếp hạng ELO."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "action": {
                    "type": "string",
                    "enum": ["create", "attack", "defend", "auto_round", "status", "leaderboard"],
                    "description": "Thao tác trên đấu trường Red vs Blue.",
                },
                "match_id": {"type": "integer", "description": "Mã trận đấu (bắt buộc cho attack/defend/auto_round/status chi tiết)."},
                "title": {"type": "string", "description": "Tiêu đề trận đấu (khi action='create')."},
                "code": {"type": "string", "description": "Mã nguồn mục tiêu (khi action='create')."},
                "fn_name": {"type": "string", "description": "Tên hàm mục tiêu (tùy chọn khi action='create')."},
                "language": {
                    "type": "string",
                    "enum": ["python", "typescript", "c", "wasm"],
                    "default": "python",
                },
                "agent": {"type": "string", "description": "Tên agent Red hoặc Blue."},
                "inputs": {"type": "object", "description": "Vector đầu vào phản ví dụ cho phe Red (tùy chọn, tự tìm nếu bỏ trống)."},
                "patched_code": {"type": "string", "description": "Mã nguồn bản vá cho phe Blue (tùy chọn, tự vá CEGIS nếu bỏ trống)."},
                "note": {"type": "string", "description": "Ghi chú kèm lượt đánh/phòng thủ."},
            },
            "required": ["action"],
        },
        "annotations": ARENA_ACTION_ANNOTATIONS,
    },
]

PROMPT_DEFINITIONS: List[Dict[str, Any]] = [
    {
        "name": "verify_ai_refactor",
        "description": "Quy trình xác minh toán học một đoạn refactor do AI vừa tạo bằng HYPERION.",
        "arguments": [
            {"name": "language", "description": "python hoặc typescript", "required": False},
        ],
    },
    {
        "name": "audit_git_changes",
        "description": "Quy trình quét Semantic Git Diff trước khi commit để chặn lỗi chia 0, tràn mảng và sai lệch hành vi.",
        "arguments": [
            {"name": "repo_path", "description": "Đường dẫn kho Git cần kiểm tra", "required": False},
        ],
    },
    {
        "name": "auto_fix_verified",
        "description": "Quy trình tìm lỗi, tự sinh bản vá CEGIS và xác minh tương đương hành vi bằng HYPERION.",
        "arguments": [
            {"name": "language", "description": "python hoặc typescript", "required": False},
        ],
    },
    {
        "name": "ultra_red_blue_audit",
        "description": "Quy trình kiểm toán HYPERION ULTRA: Octagon -> Concolic Fuzz -> Đấu trường Red/Blue -> Chứng chỉ PCP SHA-256.",
        "arguments": [
            {"name": "language", "description": "python, typescript hoặc c", "required": False},
        ],
    },
]

RESOURCE_DEFINITIONS: List[Dict[str, Any]] = [
    {
        "uri": "hyperion://status",
        "name": "Trạng thái máy chủ HYPERION MCP",
        "description": "Phiên bản động cơ, ngôn ngữ hỗ trợ và nhật ký các lời gọi MCP gần đây.",
        "mimeType": "application/json",
    },
    {
        "uri": "hyperion://tools",
        "name": "Danh mục công cụ HYPERION MCP",
        "description": f"Danh sách đầy đủ {len(TOOL_DEFINITIONS)} công cụ kiểm chứng toán học kèm JSON Schema.",
        "mimeType": "application/json",
    },
]


def _normalize_mcp_lang(raw_lang: str, suffix: str = "") -> str:
    explicit = (raw_lang or "").strip().lower()
    if explicit in ("typescript", "ts", "javascript", "js", "tsx", "jsx"):
        return "typescript"
    if explicit in ("c", "cpp", "h"):
        return "c"
    if explicit in ("wasm", "wat", "webassembly"):
        return "wasm"
    if explicit == "python":
        return "python"
    ext = suffix.lower()
    if ext in (".ts", ".tsx", ".js", ".jsx"):
        return "typescript"
    if ext in (".c", ".h"):
        return "c"
    if ext == ".wasm":
        return "wasm"
    return "python"


def _resolve_code_and_lang(args: Dict[str, Any]) -> Tuple[Optional[str], str, str, Optional[str]]:
    """Đọc mã nguồn từ `code` hoặc `file_path` kèm nhận diện ngôn ngữ."""
    raw_code = args.get("code")
    raw_path = args.get("file_path")
    explicit_lang = str(args.get("language") or "").strip().lower()

    if isinstance(raw_code, str) and raw_code.strip():
        lang = _normalize_mcp_lang(explicit_lang)
        ext = {"typescript": "ts", "c": "c", "wasm": "wasm"}.get(lang, "py")
        return raw_code, lang, f"<mcp>.{ext}", None

    if isinstance(raw_path, str) and raw_path.strip():
        p = Path(raw_path).resolve()
        if not p.exists() or not p.is_file():
            return None, "python", raw_path, f"Không tìm thấy tệp mã nguồn: {raw_path}"
        try:
            text = p.read_text(encoding="utf-8", errors="replace")
        except Exception as exc:
            return None, "python", raw_path, f"Không thể đọc tệp '{raw_path}': {exc}"
        lang = _normalize_mcp_lang(explicit_lang, suffix=p.suffix)
        return text, lang, str(p), None

    return None, "python", "<mcp>", "Cần truyền 'code' (chuỗi mã nguồn) hoặc 'file_path' (đường dẫn tệp)."


def _lift_and_select(
    code: str, lang: str, source_file: str, fn_name: Optional[str] = None
) -> Tuple[IRModule, List[IRFunction]]:
    stem = Path(source_file).stem if not source_file.startswith("<") else "mcp_snippet"
    if lang == "typescript":
        mod = parse_ts_dsl_source(code, module_name=stem, source_file=source_file)
    elif lang == "c":
        mod = lift_c_source(code, module_name=stem, source_file=source_file)
    elif lang == "wasm":
        mod = lift_wasm_base64(code, module_name=stem)
    else:
        mod = lift_python_source(code, module_name=stem, source_file=source_file)
    if not mod.functions:
        return mod, []
    if fn_name:
        matched = [f for f in mod.functions if f.name == fn_name or f.name.endswith(f".{fn_name}")]
        return mod, matched or [mod.functions[0]]
    return mod, list(mod.functions)


class HyperionMCPCore:
    """Bộ xử lý giao thức MCP JSON-RPC 2.0 dùng chung cho cả Stdio và Streamable HTTP."""

    def __init__(self, arena: Optional[ArenaEngine] = None) -> None:
        self._lock = threading.RLock()
        self._recent_calls: Deque[Dict[str, Any]] = deque(maxlen=MAX_CALL_LOG)
        self._total_calls = 0
        self.arena: ArenaEngine = arena if arena is not None else ArenaEngine()

    def _record_call(
        self, transport: str, tool_name: str, duration_ms: float, ok: bool, summary: str
    ) -> None:
        with self._lock:
            self._total_calls += 1
            self._recent_calls.appendleft(
                {
                    "id": self._total_calls,
                    "timestamp": time.strftime("%H:%M:%S"),
                    "transport": transport,
                    "tool": tool_name,
                    "duration_ms": round(duration_ms, 1),
                    "ok": ok,
                    "summary": summary[:180],
                }
            )

    def get_info(self, port: int = 8765) -> Dict[str, Any]:
        with self._lock:
            recent = list(self._recent_calls)
            total = self._total_calls
        return {
            "server_name": "hyperion-verifier",
            "version": __version__,
            "protocol_version": MCP_PROTOCOL_VERSION,
            "http_endpoint": f"http://127.0.0.1:{port}/mcp",
            "stdio_command": f'python "{(ROOT_DIR / "main.py").resolve()}" --mcp',
            "total_calls": total,
            "tool_count": len(TOOL_DEFINITIONS),
            "recent_calls": recent,
            "tools": [
                {"name": t["name"], "description": t["description"]}
                for t in TOOL_DEFINITIONS
            ],
            "configs": generate_all_mcp_configs(port=port),
        }

    def execute_tool(
        self, name: str, arguments: Dict[str, Any], transport: str = "stdio"
    ) -> Tuple[Dict[str, Any], bool]:
        """Thực thi một công cụ MCP và trả về (payload_dict, is_error)."""
        t0 = time.perf_counter()
        args = arguments if isinstance(arguments, dict) else {}

        try:
            if name == "hyperion_verify_refactor":
                old_code = str(args.get("old_code") or "")
                new_code = str(args.get("new_code") or "")
                if not old_code.strip() or not new_code.strip():
                    raise ValueError("Cần cung cấp đầy đủ 'old_code' và 'new_code'.")
                lang = str(args.get("language") or "python")
                res = prove_equivalence(
                    old_code,
                    new_code,
                    language=lang,
                    old_fn=args.get("old_fn"),
                    new_fn=args.get("new_fn"),
                )
                self._record_call(
                    transport, name, (time.perf_counter() - t0) * 1000, True, res.get("summary", res.get("status", ""))
                )
                return res, False

            if name == "hyperion_verify_git_diff":
                res = verify_git_diff(
                    repo_path=str(args.get("repo_path") or "."),
                    mode=str(args.get("mode") or "working"),
                    base_ref=str(args.get("base_ref") or "HEAD"),
                    head_ref=str(args.get("head_ref") or ""),
                    strict=bool(args.get("strict", False)),
                )
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport, name, (time.perf_counter() - t0) * 1000, ok, res.get("summary", "")
                )
                return res, not ok

            if name == "hyperion_find_bugs":
                code, lang, src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                mod, fns = _lift_and_select(code, lang, src_file, args.get("fn_name"))
                max_paths = max(8, min(int(args.get("max_paths", 80)), 512))
                reports = []
                total_cx = 0
                for fn in fns:
                    optimize_function_ssa(fn)
                    cfg = compute_cfg_analysis(fn)
                    ai = run_abstract_interpretation(fn, cfg)
                    sym = run_symbolic_execution(fn, max_paths=max_paths)
                    total_cx += len(sym.counterexamples)
                    reports.append(
                        {
                            "function": fn.name,
                            "language": fn.source_lang,
                            "cyclomatic_complexity": cfg.cyclomatic_complexity,
                            "paths_explored": sym.paths_explored,
                            "smt_queries": sym.smt_queries,
                            "counterexamples": [c.to_dict() for c in sym.counterexamples],
                            "dead_branches": sym.dead_branches,
                            "ai_findings": [f.to_dict() for f in ai.findings],
                            "intervals": ai.intervals,
                            "tainted_vars": ai.tainted_vars,
                        }
                    )
                res = {
                    "source_file": src_file,
                    "parse_errors": mod.parse_errors,
                    "functions_analyzed": len(reports),
                    "total_counterexamples": total_cx,
                    "functions": reports,
                }
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    True,
                    f"Phân tích {len(reports)} hàm, phát hiện {total_cx} phản ví dụ lỗi.",
                )
                return res, False

            if name == "hyperion_detect_dead_branches":
                code, lang, src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                mod, fns = _lift_and_select(code, lang, src_file, args.get("fn_name"))
                items = []
                total_dead = 0
                for fn in fns:
                    optimize_function_ssa(fn)
                    sym = run_symbolic_execution(fn, max_paths=80)
                    total_dead += len(sym.dead_branches)
                    items.append(
                        {
                            "function": fn.name,
                            "language": fn.source_lang,
                            "dead_branches": sym.dead_branches,
                        }
                    )
                res = {
                    "source_file": src_file,
                    "parse_errors": mod.parse_errors,
                    "total_dead_branches": total_dead,
                    "functions": items,
                }
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    True,
                    f"Tìm thấy {total_dead} nhánh code chết UNSAT trên {len(items)} hàm.",
                )
                return res, False

            if name == "hyperion_kill_mutants":
                code, lang, src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                mod, fns = _lift_and_select(code, lang, src_file, args.get("fn_name"))
                if not fns:
                    raise ValueError("Không tìm thấy hàm hợp lệ trong mã nguồn đầu vào.")
                fn = fns[0]
                max_muts = max(4, min(int(args.get("max_mutants", 60)), 256))
                optimize_function_ssa(fn)
                sym = run_symbolic_execution(fn, max_paths=64)
                mut = kill_surviving_mutants(fn, sym.synthesized_test_vectors, max_mutants=max_muts, gas_limit=4000)
                res = {
                    "function": fn.name,
                    "language": fn.source_lang,
                    "total_mutants": mut.total_mutants,
                    "initial_survived": mut.initial_survived,
                    "newly_killed": mut.newly_killed,
                    "remaining_survived": mut.survived,
                    "mutation_score_pct": mut.mutation_score_pct,
                    "kill_witnesses": mut.kill_witnesses,
                    "records": [r.to_dict() for r in mut.records],
                }
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    True,
                    f"Diệt thêm {mut.newly_killed} mutant (điểm đột biến: {mut.mutation_score_pct}%).",
                )
                return res, False

            if name == "hyperion_generate_tests":
                code, lang, src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                framework = str(args.get("framework") or ("vitest" if lang == "typescript" else "pytest"))
                if framework not in ("pytest", "vitest", "jest"):
                    framework = "pytest"
                mod, fns = _lift_and_select(code, lang, src_file, args.get("fn_name"))
                do_kill = bool(args.get("kill_mutants", True))
                suites = []
                for fn in fns:
                    optimize_function_ssa(fn)
                    sym = run_symbolic_execution(fn, max_paths=64)
                    extra = list(sym.synthesized_test_vectors)
                    if do_kill:
                        km = kill_surviving_mutants(fn, extra, max_mutants=60, gas_limit=4000)
                        extra = km.witness_vectors
                    suite = generate_all_frameworks(fn, symbolic_res=sym, extra_vectors=extra)
                    suites.append(
                        {
                            "function": suite["function"],
                            "framework": framework,
                            "case_count": len(suite["cases"]),
                            "code": suite.get(framework, suite["pytest"]),
                            "cases": suite["cases"],
                        }
                    )
                res = {
                    "source_file": src_file,
                    "framework": framework,
                    "parse_errors": mod.parse_errors,
                    "suites": suites,
                }
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    True,
                    f"Đã sinh bộ test {framework} cho {len(suites)} hàm.",
                )
                return res, False

            if name == "hyperion_trace_replay":
                inputs = args.get("inputs")
                if not isinstance(inputs, dict):
                    raise ValueError("Tham số 'inputs' phải là một đối tượng JSON (ví dụ: {\"k\": 5}).")
                code, lang, src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                mod, fns = _lift_and_select(code, lang, src_file, args.get("fn_name"))
                if not fns:
                    raise ValueError("Không tìm thấy hàm hợp lệ để tua vết.")
                fn = fns[0]
                optimize_function_ssa(fn)
                cfg = compute_cfg_analysis(fn)
                ai = run_abstract_interpretation(fn, cfg)
                vm_out = IRInterpreter(gas_limit=2000).execute(fn, inputs)
                steps = replay_function_trace(fn, inputs, intervals=ai.intervals, gas_limit=2000)
                res = {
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
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    True,
                    f"Tua vết {len(steps)} bước -> {vm_out.status} ({vm_out.return_value}).",
                )
                return res, False

            if name == "hyperion_auto_patch":
                code, lang, _src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                max_iterations = max(1, min(int(args.get("max_iterations", 8)), 32))
                res = synthesize_verified_patch(
                    code,
                    language=lang,
                    fn_name=str(args["fn_name"]) if args.get("fn_name") else None,
                    max_iterations=max_iterations,
                )
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or res.get("status") or ""),
                )
                return res, not ok

            if name == "hyperion_scan_sarif":
                max_files = max(1, min(int(args.get("max_files", 60)), 500))
                res = scan_project_security(
                    target_path=str(args.get("target_path") or "."),
                    max_files=max_files,
                    include_tests=bool(args.get("include_tests", False)),
                )
                if bool(args.get("include_sarif", False)):
                    res["sarif"] = build_sarif_report(res)
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or ""),
                )
                return res, not ok

            if name == "hyperion_concolic_fuzz":
                code, lang, _src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                max_iterations = max(1, min(int(args.get("max_iterations", 120)), 2000))
                smt_budget = max(0, min(int(args.get("smt_budget", 32)), 512))
                seed = int(args.get("seed", 42))
                res = run_concolic_fuzz(
                    code,
                    language=lang,
                    fn_name=str(args["fn_name"]) if args.get("fn_name") else None,
                    max_iterations=max_iterations,
                    smt_budget=smt_budget,
                    seed=seed,
                )
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or ""),
                )
                return res, not ok

            if name == "hyperion_octagon_analyze":
                code, lang, _src_file, err = _resolve_code_and_lang(args)
                if err or code is None:
                    raise ValueError(err or "Thiếu mã nguồn.")
                res = analyze_octagon_source(
                    code,
                    language=lang,
                    fn_name=str(args["fn_name"]) if args.get("fn_name") else None,
                )
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or ""),
                )
                return res, not ok

            if name == "hyperion_cross_lang_equiv":
                old_code = str(args.get("old_code") or "")
                new_code = str(args.get("new_code") or "")
                if not old_code.strip() or not new_code.strip():
                    raise ValueError("Cần cung cấp đầy đủ 'old_code' và 'new_code'.")
                res = prove_cross_language_equivalence(
                    old_code,
                    new_code,
                    old_lang=str(args.get("old_lang") or "python"),
                    new_lang=str(args.get("new_lang") or "c"),
                    old_fn=str(args["old_fn"]) if args.get("old_fn") else None,
                    new_fn=str(args["new_fn"]) if args.get("new_fn") else None,
                )
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or res.get("status") or ""),
                )
                return res, not ok

            if name == "hyperion_build_pcp":
                action = str(args.get("action") or "build").strip().lower()
                if action == "verify":
                    bundle = args.get("bundle")
                    if not isinstance(bundle, dict):
                        raise ValueError("Tham số 'bundle' phải là đối tượng JSON hợp lệ khi action='verify'.")
                    res = verify_pcp_bundle(bundle)
                elif action == "build":
                    code, lang, _src_file, err = _resolve_code_and_lang(args)
                    if err or code is None:
                        raise ValueError(err or "Thiếu mã nguồn.")
                    res = build_pcp_bundle(
                        code,
                        language=lang,
                        fn_name=str(args["fn_name"]) if args.get("fn_name") else None,
                    )
                else:
                    raise ValueError(f"Action '{action}' không hợp lệ cho hyperion_build_pcp (chỉ 'build' hoặc 'verify').")
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or ""),
                )
                return res, not ok

            if name == "hyperion_arena_action":
                action = str(args.get("action") or "status").strip().lower()
                if action == "create":
                    code = str(args.get("code") or "")
                    if not code.strip():
                        raise ValueError("Cần cung cấp 'code' khi tạo trận đấu (action='create').")
                    res = self.arena.create_match(
                        title=str(args.get("title") or "Trận đấu MCP Red vs Blue"),
                        code=code,
                        language=str(args.get("language") or "python"),
                        fn_name=str(args["fn_name"]) if args.get("fn_name") else None,
                        red_agent=str(args.get("agent") or "Red-Auto"),
                    )
                elif action == "attack":
                    if args.get("match_id") is None:
                        raise ValueError("Cần cung cấp 'match_id' khi action='attack'.")
                    res = self.arena.submit_red_attack(
                        match_id=int(args["match_id"]),
                        agent=str(args.get("agent") or "Red-Auto"),
                        inputs=args.get("inputs") if isinstance(args.get("inputs"), dict) else None,
                        note=str(args.get("note") or ""),
                    )
                elif action == "defend":
                    if args.get("match_id") is None:
                        raise ValueError("Cần cung cấp 'match_id' khi action='defend'.")
                    res = self.arena.submit_blue_defense(
                        match_id=int(args["match_id"]),
                        agent=str(args.get("agent") or "Blue-CEGIS"),
                        patched_code=str(args.get("patched_code") or ""),
                        note=str(args.get("note") or ""),
                    )
                elif action == "auto_round":
                    if args.get("match_id") is None:
                        raise ValueError("Cần cung cấp 'match_id' khi action='auto_round'.")
                    res = self.arena.run_auto_round(int(args["match_id"]))
                elif action == "status":
                    if args.get("match_id") is not None:
                        m = self.arena.get_match(int(args["match_id"]))
                        if m is None:
                            res = {"ok": False, "error": f"Không tìm thấy trận đấu #{args['match_id']}."}
                        else:
                            res = {"ok": True, "match": m}
                    else:
                        res = {"ok": True, "matches": self.arena.list_matches(limit=20)}
                elif action == "leaderboard":
                    res = {"ok": True, "leaderboard": self.arena.get_leaderboard(limit=20)}
                else:
                    raise ValueError(f"Action '{action}' không hợp lệ cho hyperion_arena_action.")
                ok = bool(res.get("ok", False))
                self._record_call(
                    transport,
                    name,
                    (time.perf_counter() - t0) * 1000,
                    ok,
                    str(res.get("summary") or f"arena:{action}"),
                )
                return res, not ok

            raise KeyError(f"Không tìm thấy công cụ MCP '{name}'.")

        except Exception as exc:
            msg = str(exc)
            self._record_call(transport, name, (time.perf_counter() - t0) * 1000, False, msg)
            return {"error": msg}, True

    def _error_response(self, req_id: Any, code: int, message: str) -> Dict[str, Any]:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": code, "message": message},
        }

    def _handle_single(self, req: Any, transport: str) -> Optional[Dict[str, Any]]:
        if not isinstance(req, dict) or req.get("jsonrpc") != "2.0" or "method" not in req:
            req_id = req.get("id") if isinstance(req, dict) else None
            return self._error_response(req_id, -32600, "Yêu cầu JSON-RPC 2.0 không hợp lệ.")

        method = str(req.get("method", ""))
        params = req.get("params") or {}
        has_id = "id" in req
        req_id = req.get("id")

        # Notifications (không có `id` hoặc bắt đầu bằng `notifications/`) không trả phản hồi
        if not has_id or method.startswith("notifications/"):
            return None

        if method == "initialize":
            client_proto = str(params.get("protocolVersion") or MCP_PROTOCOL_VERSION)
            negotiated = (
                client_proto
                if client_proto in SUPPORTED_PROTOCOL_VERSIONS
                else MCP_PROTOCOL_VERSION
            )
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": negotiated,
                    "capabilities": {
                        "tools": {"listChanged": False},
                        "prompts": {"listChanged": False},
                        "resources": {"subscribe": False, "listChanged": False},
                    },
                    "serverInfo": {
                        "name": "hyperion-verifier",
                        "version": __version__,
                    },
                    "instructions": (
                        "HYPERION là máy chủ MCP kiểm chứng toán học cục bộ (DPLL(T) SMT, "
                        "Equivalence Prover, Semantic Git Diff, In-RAM Mutation Killer) cho Python và TypeScript."
                    ),
                },
            }

        if method == "ping":
            return {"jsonrpc": "2.0", "id": req_id, "result": {}}

        if method == "tools/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOL_DEFINITIONS}}

        if method == "tools/call":
            if not isinstance(params, dict) or not params.get("name"):
                return self._error_response(req_id, -32602, "Thiếu tên công cụ ('name') trong tools/call.")
            tool_name = str(params["name"])
            tool_args = params.get("arguments") or {}
            payload, is_err = self.execute_tool(tool_name, tool_args, transport=transport)
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [
                        {
                            "type": "text",
                            "text": json.dumps(payload, ensure_ascii=False, indent=2),
                        }
                    ],
                    "structuredContent": payload,
                    "isError": is_err,
                },
            }

        if method == "prompts/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"prompts": PROMPT_DEFINITIONS}}

        if method == "prompts/get":
            pname = str(params.get("name") or "")
            pargs = params.get("arguments") or {}
            if pname == "verify_ai_refactor":
                lang = str(pargs.get("language") or "python")
                text = (
                    f"Hãy dùng công cụ `hyperion_verify_refactor` (language='{lang}') để so sánh phiên bản hàm cũ và hàm mới. "
                    "Sau đó gọi `hyperion_find_bugs` trên hàm mới. Nếu phát hiện phản ví dụ sai khác hoặc lỗi chia 0/tràn mảng, "
                    "hãy sửa mã nguồn theo đúng vector đầu vào phản chứng rồi xác minh lại cho tới khi đạt EQUIVALENT và 0 lỗi."
                )
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "description": "Quy trình xác minh toán học refactor bằng HYPERION.",
                        "messages": [{"role": "user", "content": {"type": "text", "text": text}}],
                    },
                }
            if pname == "audit_git_changes":
                repo = str(pargs.get("repo_path") or ".")
                text = (
                    f"Hãy gọi `hyperion_verify_git_diff` với repo_path='{repo}' và mode='working' (hoặc 'staged' trước khi commit). "
                    "Báo cáo rõ hàm nào tương đương, hàm nào thay đổi hành vi kèm phản ví dụ, và sửa toàn bộ lỗi nghiêm trọng trước khi commit."
                )
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "description": "Quy trình kiểm toán Semantic Git Diff trước commit.",
                        "messages": [{"role": "user", "content": {"type": "text", "text": text}}],
                    },
                }
            if pname == "auto_fix_verified":
                lang = str(pargs.get("language") or "python")
                text = (
                    f"Hãy thực hiện quy trình tự vá lỗi có kiểm chứng toán học (language='{lang}'): "
                    "1) Gọi `hyperion_find_bugs` để liệt kê toàn bộ lỗi nghiêm trọng và phản ví dụ. "
                    "2) Gọi `hyperion_auto_patch` để tổng hợp bản vá CEGIS loại bỏ lỗi và bảo toàn đường chạy an toàn. "
                    "3) Gọi `hyperion_verify_refactor` so sánh mã gốc và bản vá đã chọn để xác nhận hành vi trên mọi đường chạy an toàn trước khi đề xuất áp dụng."
                )
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "description": "Quy trình tự vá lỗi CEGIS và xác minh tương đương bằng HYPERION.",
                        "messages": [{"role": "user", "content": {"type": "text", "text": text}}],
                    },
                }
            if pname == "ultra_red_blue_audit":
                lang = str(pargs.get("language") or "python")
                text = (
                    f"Hãy thực hiện quy trình kiểm toán đối kháng HYPERION ULTRA (language='{lang}'): "
                    "1) Gọi `hyperion_octagon_analyze` để kiểm chứng bất biến quan hệ mảng và loại bỏ cảnh báo giả. "
                    "2) Gọi `hyperion_concolic_fuzz` để mở rộng độ phủ nhánh bằng DPLL(T) và săn phản ví dụ lỗi. "
                    "3) Gọi `hyperion_arena_action` với action='create' rồi 'auto_round' để phe Red tấn công và phe Blue tự vá CEGIS. "
                    "4) Gọi `hyperion_build_pcp` (action='build' và 'verify') để xuất chứng chỉ SHA-256 và xác nhận tính toàn vẹn."
                )
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "description": "Quy trình kiểm toán đối kháng Red vs Blue và cấp chứng chỉ PCP SHA-256.",
                        "messages": [{"role": "user", "content": {"type": "text", "text": text}}],
                    },
                }
            return self._error_response(req_id, -32602, f"Không tìm thấy prompt '{pname}'.")

        if method == "resources/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"resources": RESOURCE_DEFINITIONS}}

        if method == "resources/read":
            uri = str(params.get("uri") or "")
            if uri == "hyperion://status":
                data = self.get_info()
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "contents": [
                            {
                                "uri": uri,
                                "mimeType": "application/json",
                                "text": json.dumps(
                                    {
                                        "server_name": data["server_name"],
                                        "version": data["version"],
                                        "protocol_version": data["protocol_version"],
                                        "tool_count": data["tool_count"],
                                        "total_calls": data["total_calls"],
                                        "recent_calls": data["recent_calls"],
                                    },
                                    ensure_ascii=False,
                                    indent=2,
                                ),
                            }
                        ]
                    },
                }
            if uri == "hyperion://tools":
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "contents": [
                            {
                                "uri": uri,
                                "mimeType": "application/json",
                                "text": json.dumps(TOOL_DEFINITIONS, ensure_ascii=False, indent=2),
                            }
                        ]
                    },
                }
            return self._error_response(req_id, -32602, f"Không tìm thấy resource '{uri}'.")

        return self._error_response(req_id, -32601, f"Phương thức MCP không được hỗ trợ: '{method}'.")

    def handle_jsonrpc_message(
        self, message: Any, transport: str = "stdio"
    ) -> Optional[Any]:
        """Xử lý yêu cầu đơn lẻ hoặc mảng batch JSON-RPC 2.0."""
        if isinstance(message, list):
            if not message:
                return self._error_response(None, -32600, "Mảng batch JSON-RPC rỗng.")
            responses = []
            for item in message:
                resp = self._handle_single(item, transport=transport)
                if resp is not None:
                    responses.append(resp)
            return responses if responses else None
        return self._handle_single(message, transport=transport)


def generate_mcp_config(client: str = "antigravity", port: int = 8765) -> Dict[str, str]:
    """Sinh đoạn cấu hình MCP sẵn sàng dán cho Antigravity, Claude Code, Codex CLI, Cursor hoặc HTTP."""
    main_py = (ROOT_DIR / "main.py").resolve().as_posix()
    key = (client or "antigravity").strip().lower()

    if key == "codex":
        snippet = (
            "# Dán vào ~/.codex/config.toml\n"
            "[mcp_servers.hyperion-verifier]\n"
            'command = "python"\n'
            f'args = ["{main_py}", "--mcp"]\n'
        )
        return {
            "client": "codex",
            "title": "OpenAI Codex CLI (~/.codex/config.toml)",
            "format": "toml",
            "snippet": snippet,
        }

    if key == "claude":
        json_cfg = json.dumps(
            {
                "mcpServers": {
                    "hyperion-verifier": {
                        "command": "python",
                        "args": [main_py, "--mcp"],
                    }
                }
            },
            indent=2,
            ensure_ascii=False,
        )
        snippet = (
            f'# Cách 1 — Lệnh Claude Code CLI:\n'
            f'claude mcp add hyperion-verifier -- python "{main_py}" --mcp\n\n'
            f"# Cách 2 — Tệp .mcp.json hoặc claude_desktop_config.json:\n"
            f"{json_cfg}"
        )
        return {
            "client": "claude",
            "title": "Claude Code / Claude Desktop (.mcp.json)",
            "format": "text",
            "snippet": snippet,
        }

    if key == "cursor":
        snippet = json.dumps(
            {
                "mcpServers": {
                    "hyperion-verifier": {
                        "command": "python",
                        "args": [main_py, "--mcp"],
                    }
                }
            },
            indent=2,
            ensure_ascii=False,
        )
        return {
            "client": "cursor",
            "title": "Cursor (.cursor/mcp.json)",
            "format": "json",
            "snippet": snippet,
        }

    if key == "http":
        snippet = json.dumps(
            {
                "mcpServers": {
                    "hyperion-verifier-http": {
                        "url": f"http://127.0.0.1:{port}/mcp"
                    }
                }
            },
            indent=2,
            ensure_ascii=False,
        )
        return {
            "client": "http",
            "title": f"Streamable HTTP (http://127.0.0.1:{port}/mcp)",
            "format": "json",
            "snippet": snippet,
        }

    # Mặc định: Antigravity (~/.gemini/config/mcp_config.json)
    snippet = json.dumps(
        {
            "mcpServers": {
                "hyperion-verifier": {
                    "command": "python",
                    "args": [main_py, "--mcp"],
                }
            }
        },
        indent=2,
        ensure_ascii=False,
    )
    return {
        "client": "antigravity",
        "title": "Antigravity (~/.gemini/config/mcp_config.json)",
        "format": "json",
        "snippet": snippet,
    }


def generate_all_mcp_configs(port: int = 8765) -> Dict[str, Dict[str, str]]:
    return {
        c: generate_mcp_config(c, port=port)
        for c in ("antigravity", "claude", "codex", "cursor", "http")
    }


def run_stdio_server(core: Optional[HyperionMCPCore] = None) -> int:
    """Chạy vòng lặp MCP Stdio JSON-RPC 2.0 (tự hỗ trợ cả NDJSON và Content-Length framing)."""
    mcp = core or HyperionMCPCore()
    stdin_buf = sys.stdin.buffer
    stdout_buf = sys.stdout.buffer

    def send_response(obj: Any, use_content_length: bool) -> None:
        raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        if use_content_length:
            header = f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii")
            stdout_buf.write(header + raw)
        else:
            stdout_buf.write(raw + b"\n")
        stdout_buf.flush()

    while True:
        line = stdin_buf.readline()
        if not line:
            break
        stripped = line.strip()
        if not stripped:
            continue

        use_cl = False
        payload_bytes: bytes

        if stripped.lower().startswith(b"content-length:"):
            use_cl = True
            try:
                content_len = int(stripped.split(b":", 1)[1].strip())
            except ValueError:
                send_response(
                    mcp._error_response(None, -32700, "Header Content-Length không hợp lệ."), True
                )
                continue
            # Đọc qua các header còn lại đến dòng trống
            while True:
                hline = stdin_buf.readline()
                if not hline or hline in (b"\r\n", b"\n"):
                    break
            payload_bytes = stdin_buf.read(content_len)
        else:
            payload_bytes = stripped

        try:
            msg = json.loads(payload_bytes.decode("utf-8"))
        except Exception as exc:
            send_response(
                mcp._error_response(None, -32700, f"Lỗi phân tích JSON-RPC: {exc}"), use_cl
            )
            continue

        resp = mcp.handle_jsonrpc_message(msg, transport="stdio")
        if resp is not None:
            send_response(resp, use_cl)

    return 0
