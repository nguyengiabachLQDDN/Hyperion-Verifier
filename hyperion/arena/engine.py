"""Stateful Red/Blue Verification Benchmark Arena with portable SQLite persistence."""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import sqlite3
import threading
import time
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.autofix import synthesize_verified_patch
from hyperion.config import DATA_DIR
from hyperion.frontends.python_lifter import lift_python_source
from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import IRFunction, IRModule
from hyperion.mutation.engine import IRInterpreter
from hyperion.symbolic.engine import run_symbolic_execution

CRITICAL_BUG_KINDS = frozenset(
    ("DIV_BY_ZERO", "BUFFER_OOB", "TAINT_REACHABLE", "ASSERTION_VIOLATION")
)
VALID_MATCH_STATUSES = frozenset(
    ("OPEN", "RED_LEADING", "BLUE_HOLDING", "VERIFIED_RELEASE")
)


def _normalize_lang(language: str) -> str:
    low = (language or "python").strip().lower()
    if low in ("typescript", "ts", "javascript", "js", "tsx", "jsx"):
        return "typescript"
    if low in ("c", "cpp", "h"):
        return "c"
    if low in ("wasm", "wat", "webassembly"):
        return "wasm"
    return "python"


def _lift_code(code: str, language: str, name: str = "arena_target") -> IRModule:
    norm = _normalize_lang(language)
    if norm == "typescript":
        return parse_ts_dsl_source(code, module_name=name, source_file=f"<{name}>.ts")
    if norm == "c":
        from hyperion.frontends.c_lifter import lift_c_source

        return lift_c_source(code, module_name=name, source_file=f"<{name}>.c")
    if norm == "wasm":
        from hyperion.frontends.wasm_lifter import build_demo_wasm_modules, lift_wasm_base64

        stripped = code.strip()
        if stripped.startswith("demo:"):
            demo_name = stripped.split(":", 1)[1].strip()
            demos = build_demo_wasm_modules()
            if demo_name not in demos:
                mod = IRModule(name=name, source_file=f"<{demo_name}>.wasm")
                mod.parse_errors.append(f"Không tìm thấy mẫu WASM '{demo_name}'.")
                return mod
            return lift_wasm_base64(str(demos[demo_name].get("wasm_base64", "")), module_name=demo_name)
        return lift_wasm_base64(stripped, module_name=name)
    return lift_python_source(code, module_name=name, source_file=f"<{name}>.py")


def _select_fn(mod: IRModule, fn_name: Optional[str]) -> Optional[IRFunction]:
    if not mod.functions:
        return None
    if not fn_name:
        return mod.functions[0]
    for fn in mod.functions:
        if fn.name == fn_name or fn.name.endswith(f".{fn_name}"):
            return fn
    return mod.functions[0]


def _analyze_ir(
    code: str,
    language: str,
    fn_name: Optional[str] = None,
    max_paths: int = 64,
) -> Tuple[Optional[IRModule], Optional[IRFunction], List[Dict[str, Any]], List[Dict[str, int]], int]:
    mod = _lift_code(code, language)
    if mod.parse_errors and not mod.functions:
        return mod, None, [], [], 0
    fn = _select_fn(mod, fn_name)
    if fn is None:
        return mod, None, [], [], 0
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
    vectors = [dict(v) for v in sym.synthesized_test_vectors]
    return mod, fn, bugs, vectors, int(sym.smt_queries)


def _values_equal(a: Any, b: Any) -> bool:
    if isinstance(a, bool) or isinstance(b, bool):
        return type(a) is type(b) and bool(a) == bool(b)
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(float(a) - float(b)) <= 1e-9
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_values_equal(x, y) for x, y in zip(a, b))
    return a == b


def _normalize_inputs(fn: IRFunction, raw: Dict[str, Any]) -> Dict[str, int]:
    out: Dict[str, int] = {}
    for p in fn.params:
        val = raw.get(p.name, 0)
        try:
            out[p.name] = int(val)
        except (TypeError, ValueError):
            out[p.name] = 0
    for k, v in raw.items():
        if k not in out:
            try:
                out[str(k)] = int(v)
            except (TypeError, ValueError):
                continue
    return out


def _collect_safe_cases(
    fn: IRFunction,
    sym_vectors: List[Dict[str, int]],
    max_cases: int = 20,
) -> List[Tuple[Dict[str, int], Any]]:
    vm = IRInterpreter(gas_limit=3000)
    param_names = [p.name for p in fn.params]
    candidates: List[Dict[str, int]] = []
    seen: Set[Tuple[Tuple[str, int], ...]] = set()

    def push(raw: Dict[str, Any]) -> None:
        vec = {p: int(raw.get(p, 0)) for p in param_names}
        key = tuple(sorted(vec.items()))
        if key not in seen:
            seen.add(key)
            candidates.append(vec)

    if not param_names:
        push({})
    else:
        for sv in sym_vectors:
            push(sv)
        for val in (1, 2, 3, 5, 10, 0, -1, 4):
            push({p: val for p in param_names})
        if len(param_names) >= 2:
            for a, b in ((1, 2), (2, 1), (3, 1), (5, 2), (4, 3), (10, 5)):
                vec = {p: (a if i % 2 == 0 else b) for i, p in enumerate(param_names)}
                push(vec)

    safe: List[Tuple[Dict[str, int], Any]] = []
    for vec in candidates:
        out = vm.execute(fn, vec)
        if out.status == "OK":
            safe.append((vec, out.return_value))
            if len(safe) >= max_cases:
                break
    return safe


def _elo_update(rating_a: float, rating_b: float, score_a: float, k: float = 32.0) -> Tuple[float, float]:
    exp_a = 1.0 / (1.0 + math.pow(10.0, (rating_b - rating_a) / 400.0))
    exp_b = 1.0 - exp_a
    new_a = max(100.0, rating_a + k * (score_a - exp_a))
    new_b = max(100.0, rating_b + k * ((1.0 - score_a) - exp_b))
    return round(new_a, 2), round(new_b, 2)


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


class ArenaEngine:
    """Manages Red/Blue verification matches, referee verdicts, PCP hashes, and ELO rankings."""

    def __init__(
        self,
        db_path: Optional[Path | str] = None,
        event_callback: Optional[Callable[[Dict[str, Any]], None]] = None,
    ) -> None:
        self.db_path = Path(db_path) if db_path is not None else (DATA_DIR / "arena.sqlite3")
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._event_callback = event_callback
        self._lock = threading.RLock()
        self._init_schema()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path), timeout=5.0)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA journal_mode=MEMORY;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        return conn

    def _init_schema(self) -> None:
        with self._lock, self._connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS arena_matches (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    created_at REAL NOT NULL,
                    updated_at REAL NOT NULL,
                    title TEXT NOT NULL,
                    language TEXT NOT NULL,
                    fn_name TEXT NOT NULL,
                    original_code TEXT NOT NULL,
                    current_code TEXT NOT NULL,
                    status TEXT NOT NULL,
                    red_agent TEXT NOT NULL,
                    blue_agent TEXT NOT NULL,
                    red_score INTEGER NOT NULL DEFAULT 0,
                    blue_score INTEGER NOT NULL DEFAULT 0,
                    rounds INTEGER NOT NULL DEFAULT 0,
                    verified_release INTEGER NOT NULL DEFAULT 0,
                    events_json TEXT NOT NULL
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS arena_agents (
                    agent_name TEXT PRIMARY KEY,
                    role TEXT NOT NULL,
                    elo REAL NOT NULL DEFAULT 1200.0,
                    wins INTEGER NOT NULL DEFAULT 0,
                    losses INTEGER NOT NULL DEFAULT 0,
                    draws INTEGER NOT NULL DEFAULT 0,
                    attacks_landed INTEGER NOT NULL DEFAULT 0,
                    patches_verified INTEGER NOT NULL DEFAULT 0,
                    updated_at REAL NOT NULL
                )
                """
            )
            conn.commit()

    def _emit_event(self, event: Dict[str, Any]) -> None:
        if self._event_callback is None:
            return
        try:
            payload = {"type": "arena_update", **event}
            self._event_callback(payload)
        except Exception:
            return

    def _ensure_agent(self, conn: sqlite3.Connection, agent_name: str, role: str) -> sqlite3.Row:
        clean_name = (agent_name or ("Red-Auto" if role == "RED" else "Blue-CEGIS")).strip() or "Agent"
        norm_role = "RED" if role.upper() == "RED" else "BLUE"
        now = time.time()
        conn.execute(
            """
            INSERT OR IGNORE INTO arena_agents (
                agent_name, role, elo, wins, losses, draws,
                attacks_landed, patches_verified, updated_at
            ) VALUES (?, ?, 1200.0, 0, 0, 0, 0, 0, ?)
            """,
            (clean_name, norm_role, now),
        )
        row = conn.execute(
            "SELECT * FROM arena_agents WHERE agent_name = ?",
            (clean_name,),
        ).fetchone()
        return row  # type: ignore[return-value]

    def _apply_elo_result(
        self,
        conn: sqlite3.Connection,
        red_agent: str,
        blue_agent: str,
        red_outcome: float,
        attack_landed: bool = False,
        patch_verified: bool = False,
    ) -> Tuple[float, float]:
        red_row = self._ensure_agent(conn, red_agent, "RED")
        blue_row = self._ensure_agent(conn, blue_agent, "BLUE")
        new_red, new_blue = _elo_update(float(red_row["elo"]), float(blue_row["elo"]), red_outcome)
        now = time.time()

        red_win = 1 if red_outcome == 1.0 else 0
        red_loss = 1 if red_outcome == 0.0 else 0
        red_draw = 1 if red_outcome == 0.5 else 0
        blue_win = 1 if red_outcome == 0.0 else 0
        blue_loss = 1 if red_outcome == 1.0 else 0
        blue_draw = 1 if red_outcome == 0.5 else 0

        conn.execute(
            """
            UPDATE arena_agents
            SET elo = ?, wins = wins + ?, losses = losses + ?, draws = draws + ?,
                attacks_landed = attacks_landed + ?, updated_at = ?
            WHERE agent_name = ?
            """,
            (new_red, red_win, red_loss, red_draw, 1 if attack_landed else 0, now, red_row["agent_name"]),
        )
        conn.execute(
            """
            UPDATE arena_agents
            SET elo = ?, wins = wins + ?, losses = losses + ?, draws = draws + ?,
                patches_verified = patches_verified + ?, updated_at = ?
            WHERE agent_name = ?
            """,
            (new_blue, blue_win, blue_loss, blue_draw, 1 if patch_verified else 0, now, blue_row["agent_name"]),
        )
        return new_red, new_blue

    def _row_to_match(self, row: sqlite3.Row) -> Dict[str, Any]:
        d = dict(row)
        raw_events = d.pop("events_json", "[]")
        try:
            events = json.loads(raw_events) if raw_events else []
        except Exception:
            events = []
        if not isinstance(events, list):
            events = []
        d["verified_release"] = bool(d.get("verified_release", 0))
        d["events"] = events
        return d

    def create_match(
        self,
        title: str,
        code: str,
        language: str = "python",
        fn_name: Optional[str] = None,
        red_agent: str = "Red-Auto",
        blue_agent: str = "Blue-CEGIS",
    ) -> Dict[str, Any]:
        if not isinstance(code, str) or not code.strip():
            return {"ok": False, "error": "Mã nguồn tạo trận đấu đang trống."}

        lang = _normalize_lang(language)
        clean_title = (title or "Trận kiểm chứng Red/Blue").strip()
        clean_red = (red_agent or "Red-Auto").strip()
        clean_blue = (blue_agent or "Blue-CEGIS").strip()

        mod, fn, bugs, _vectors, _smt = _analyze_ir(code, lang, fn_name=fn_name, max_paths=48)
        resolved_fn = fn.name if fn is not None else (fn_name or "")
        parse_errors = list(mod.parse_errors) if mod is not None else []
        if fn is None:
            detail = "; ".join(parse_errors) if parse_errors else "Không tìm thấy hàm hợp lệ."
            return {"ok": False, "error": f"Không thể khởi tạo trận đấu: {detail}", "parse_errors": parse_errors}

        now = time.time()
        init_event = {
            "round": 0,
            "timestamp": now,
            "side": "REFEREE",
            "agent": "HYPERION-Referee",
            "action": "CREATE_MATCH",
            "verdict": "OPEN",
            "baseline_bugs": len(bugs),
            "note": f"Khởi tạo đấu trường '{clean_title}' ({lang} :: {resolved_fn}) với {len(bugs)} lỗi tiềm ẩn ban đầu.",
        }
        events_json = json.dumps([init_event], ensure_ascii=False)

        with self._lock, self._connect() as conn:
            self._ensure_agent(conn, clean_red, "RED")
            self._ensure_agent(conn, clean_blue, "BLUE")
            cur = conn.execute(
                """
                INSERT INTO arena_matches (
                    created_at, updated_at, title, language, fn_name,
                    original_code, current_code, status,
                    red_agent, blue_agent, red_score, blue_score,
                    rounds, verified_release, events_json
                ) VALUES (?, ?, ?, ?, ?, ?, ?, 'OPEN', ?, ?, 0, 0, 0, 0, ?)
                """,
                (
                    now,
                    now,
                    clean_title,
                    lang,
                    resolved_fn,
                    code,
                    code,
                    clean_red,
                    clean_blue,
                    events_json,
                ),
            )
            match_id = int(cur.lastrowid or 0)
            row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (match_id,)).fetchone()
            conn.commit()

        match = self._row_to_match(row)  # type: ignore[arg-type]
        self._emit_event({"match_id": match_id, **init_event})
        return {
            "ok": True,
            "match_id": match_id,
            "match": match,
            "baseline_bugs": bugs,
            "summary": init_event["note"],
        }

    def _discover_red_attack(
        self,
        code: str,
        language: str,
        fn_name: str,
        attack_type: str,
    ) -> Tuple[Optional[Dict[str, int]], str, int, str]:
        _mod, fn, bugs, _vectors, _smt = _analyze_ir(code, language, fn_name=fn_name, max_paths=64)
        if bugs:
            chosen = bugs[0]
            if attack_type:
                for b in bugs:
                    if b["kind"].lower() == attack_type.lower():
                        chosen = b
                        break
            return (
                dict(chosen.get("inputs", {})),
                str(chosen.get("kind", "DEFECT")),
                int(chosen.get("line", 0)),
                str(chosen.get("description", "")),
            )

        # Fallback: SMT-guided concolic fuzzer for deeper branches
        try:
            from hyperion.fuzzer import run_concolic_fuzz

            fuzz = run_concolic_fuzz(
                code,
                language=language,
                fn_name=fn_name or None,
                max_iterations=80,
                smt_budget=24,
                seed=42,
            )
            crashes = fuzz.get("crashes") or []
            if crashes:
                c0 = crashes[0]
                return (
                    dict(c0.get("inputs", {})),
                    str(c0.get("kind", "CRASH")),
                    int(c0.get("line", 0)),
                    str(c0.get("error", "")),
                )
        except Exception:
            pass

        default_inputs = {p.name: 0 for p in fn.params} if fn is not None else {}
        return default_inputs, "PROBE", 0, "Không tự động tìm thấy vector lỗi."

    def submit_red_attack(
        self,
        match_id: int,
        agent: str = "Red-Auto",
        attack_type: str = "counterexample",
        inputs: Optional[Dict[str, Any]] = None,
        note: str = "",
    ) -> Dict[str, Any]:
        mid = int(match_id)
        with self._lock, self._connect() as conn:
            row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
            if row is None:
                return {"ok": False, "error": f"Không tìm thấy trận đấu #{mid}."}
            match = self._row_to_match(row)

        code = str(match["current_code"])
        lang = str(match["language"])
        fn_name = str(match["fn_name"])
        red_agent = (agent or str(match["red_agent"]) or "Red-Auto").strip()
        blue_agent = str(match["blue_agent"] or "Blue-CEGIS")

        _mod, fn, bugs, _vectors, _smt = _analyze_ir(code, lang, fn_name=fn_name, max_paths=64)
        if fn is None:
            return {"ok": False, "error": f"Không thể phân tích mã hiện tại của trận #{mid}."}

        discovered_kind = ""
        discovered_line = 0
        discovered_desc = ""
        if inputs is None:
            probe_inputs, discovered_kind, discovered_line, discovered_desc = self._discover_red_attack(
                code, lang, fn_name, attack_type
            )
            norm_inputs = _normalize_inputs(fn, probe_inputs or {})
        else:
            if not isinstance(inputs, dict):
                return {"ok": False, "error": "Tham số 'inputs' phải là đối tượng JSON (dict)."}
            norm_inputs = _normalize_inputs(fn, inputs)

        vm_out = IRInterpreter(gas_limit=3000).execute(fn, norm_inputs)
        landed = False
        defect_kind = discovered_kind or attack_type.upper()
        defect_line = discovered_line
        verdict_detail = ""

        if vm_out.status == "TRAP":
            landed = True
            err_text = str(vm_out.error or "")
            if "div" in err_text.lower() or "zero" in err_text.lower():
                defect_kind = "DIV_BY_ZERO"
            elif "oob" in err_text.lower() or "bound" in err_text.lower() or "index" in err_text.lower():
                defect_kind = "BUFFER_OOB"
            elif "assert" in err_text.lower():
                defect_kind = "ASSERTION_VIOLATION"
            else:
                defect_kind = discovered_kind or "RUNTIME_TRAP"
            verdict_detail = f"VM xác nhận TRAP ({defect_kind}): {err_text} với đầu vào {norm_inputs}."
        else:
            # Check symbolic counterexamples (covers TAINT_REACHABLE and exact input matches)
            matched_bug: Optional[Dict[str, Any]] = None
            for b in bugs:
                b_inputs = _normalize_inputs(fn, b.get("inputs", {}))
                if b_inputs == norm_inputs:
                    matched_bug = b
                    break
            if matched_bug is None and inputs is None and bugs:
                matched_bug = bugs[0]
            if matched_bug is None:
                # For TAINT_REACHABLE, any reachable tainted sink input is valid when symbolic engine proves taint
                for b in bugs:
                    if b.get("kind") == "TAINT_REACHABLE":
                        matched_bug = b
                        break
            if matched_bug is not None:
                landed = True
                defect_kind = str(matched_bug["kind"])
                defect_line = int(matched_bug.get("line", 0))
                verdict_detail = (
                    f"Bộ giải ký hiệu xác nhận {defect_kind} tại dòng {defect_line} "
                    f"({matched_bug.get('description', discovered_desc)})."
                )
            else:
                verdict_detail = (
                    f"Phòng thủ đứng vững: đầu vào {norm_inputs} trả về {vm_out.return_value} (status={vm_out.status})."
                )

        new_round = int(match["rounds"]) + 1
        red_score = int(match["red_score"]) + (1 if landed else 0)
        blue_score = int(match["blue_score"]) + (0 if landed else 1)
        verified_release = False if landed else bool(match["verified_release"])
        if landed:
            new_status = "RED_LEADING"
            red_outcome = 1.0
        else:
            new_status = "VERIFIED_RELEASE" if verified_release else "BLUE_HOLDING"
            red_outcome = 0.0

        now = time.time()
        event = {
            "round": new_round,
            "timestamp": now,
            "side": "RED",
            "agent": red_agent,
            "action": "ATTACK",
            "attack_type": attack_type,
            "inputs": norm_inputs,
            "landed": landed,
            "defect_kind": defect_kind if landed else "",
            "line": defect_line if landed else 0,
            "vm_status": vm_out.status,
            "verdict": "ATTACK_LANDED" if landed else "ATTACK_BLOCKED",
            "note": note or verdict_detail,
            "detail": verdict_detail,
        }
        events = list(match["events"]) + [event]

        with self._lock, self._connect() as conn:
            red_elo, blue_elo = self._apply_elo_result(
                conn,
                red_agent=red_agent,
                blue_agent=blue_agent,
                red_outcome=red_outcome,
                attack_landed=landed,
                patch_verified=False,
            )
            event["red_elo"] = red_elo
            event["blue_elo"] = blue_elo
            events[-1] = event
            conn.execute(
                """
                UPDATE arena_matches
                SET updated_at = ?, status = ?, red_agent = ?, red_score = ?, blue_score = ?,
                    rounds = ?, verified_release = ?, events_json = ?
                WHERE id = ?
                """,
                (
                    now,
                    new_status,
                    red_agent,
                    red_score,
                    blue_score,
                    new_round,
                    1 if verified_release else 0,
                    json.dumps(events, ensure_ascii=False),
                    mid,
                ),
            )
            updated_row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
            conn.commit()

        updated_match = self._row_to_match(updated_row)  # type: ignore[arg-type]
        self._emit_event({"match_id": mid, **event})
        return {
            "ok": True,
            "match_id": mid,
            "landed": landed,
            "defect_kind": event["defect_kind"],
            "inputs": norm_inputs,
            "verdict": event["verdict"],
            "red_elo": red_elo,
            "blue_elo": blue_elo,
            "summary": verdict_detail,
            "event": event,
            "match": updated_match,
        }

    def _compute_pcp_hash(self, code: str, lang: str, fn_name: str, patched_code: str) -> Tuple[str, Dict[str, Any]]:
        try:
            from hyperion.pcp import build_pcp_bundle

            bundle = build_pcp_bundle(code, language=lang, fn_name=fn_name or None, max_iterations=8)
            hashes = bundle.get("hashes") or {}
            b_hash = str(hashes.get("bundle_sha256") or "")
            if b_hash and str(bundle.get("patched_code") or "") == patched_code:
                return b_hash, {"pcp_status": bundle.get("status"), "hashes": hashes}
        except Exception:
            pass
        source_sha = hashlib.sha256(code.encode("utf-8")).hexdigest()
        patched_sha = hashlib.sha256(patched_code.encode("utf-8")).hexdigest()
        fallback_payload = {
            "schema": "hyperion.arena.pcp-verified/1.0",
            "language": lang,
            "function": fn_name,
            "source_sha256": source_sha,
            "patched_sha256": patched_sha,
        }
        digest = _canonical_sha256(fallback_payload)
        return digest, {"pcp_status": "SHA256_VERIFIED", "hashes": {**fallback_payload, "bundle_sha256": digest}}

    def submit_blue_defense(
        self,
        match_id: int,
        agent: str = "Blue-CEGIS",
        patched_code: str = "",
        note: str = "",
    ) -> Dict[str, Any]:
        mid = int(match_id)
        with self._lock, self._connect() as conn:
            row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
            if row is None:
                return {"ok": False, "error": f"Không tìm thấy trận đấu #{mid}."}
            match = self._row_to_match(row)

        orig_code = str(match["original_code"])
        cur_code = str(match["current_code"])
        lang = str(match["language"])
        fn_name = str(match["fn_name"])
        red_agent = str(match["red_agent"] or "Red-Auto")
        blue_agent = (agent or str(match["blue_agent"]) or "Blue-CEGIS").strip()

        candidate_code = patched_code if isinstance(patched_code, str) and patched_code.strip() else ""
        strategy = "manual_patch"
        if not candidate_code:
            cegis = synthesize_verified_patch(
                cur_code,
                language=lang,
                fn_name=fn_name or None,
                max_iterations=8,
                max_paths=64,
            )
            best = cegis.get("best_patch")
            if isinstance(best, dict) and str(best.get("patched_code") or "").strip():
                candidate_code = str(best["patched_code"])
                strategy = str(best.get("strategy") or "cegis_auto")
            elif cegis.get("status") == "ALREADY_CLEAN":
                candidate_code = cur_code
                strategy = "already_clean"
            else:
                reason = str(cegis.get("summary") or "CEGIS không tổng hợp được bản vá hợp lệ.")
                return self._record_rejected_defense(mid, match, blue_agent, red_agent, reason, note, strategy)

        orig_mod, orig_fn, _orig_bugs, orig_vecs, _ = _analyze_ir(orig_code, lang, fn_name=fn_name, max_paths=64)
        cand_mod, cand_fn, cand_bugs, _cand_vecs, _ = _analyze_ir(candidate_code, lang, fn_name=fn_name, max_paths=64)
        if cand_fn is None:
            errs = "; ".join(cand_mod.parse_errors) if cand_mod is not None else "lỗi parse"
            return self._record_rejected_defense(
                mid, match, blue_agent, red_agent, f"Bản vá không thể biên dịch sang SSA IR: {errs}", note, strategy
            )

        # Collect prior landed Red counterexamples
        prior_attacks = [
            ev.get("inputs", {})
            for ev in match["events"]
            if ev.get("side") == "RED" and ev.get("landed") and isinstance(ev.get("inputs"), dict)
        ]

        vm = IRInterpreter(gas_limit=3000)
        cleared_attacks = 0
        failed_attacks: List[Dict[str, Any]] = []
        for atk_raw in prior_attacks:
            atk_in = _normalize_inputs(cand_fn, atk_raw)
            out = vm.execute(cand_fn, atk_in)
            if out.status == "TRAP":
                failed_attacks.append({"inputs": atk_in, "error": out.error})
            else:
                cleared_attacks += 1

        safe_cases = _collect_safe_cases(orig_fn, orig_vecs, max_cases=20) if orig_fn is not None else []
        preserved_safe = 0
        for vec, expected in safe_cases:
            out = vm.execute(cand_fn, vec)
            if out.status == "OK" and _values_equal(out.return_value, expected):
                preserved_safe += 1

        remaining_bugs = len(cand_bugs)
        all_safe_ok = preserved_safe == len(safe_cases)
        verified = (remaining_bugs == 0) and (len(failed_attacks) == 0) and all_safe_ok

        pcp_hash = ""
        pcp_meta: Dict[str, Any] = {}
        if verified:
            pcp_hash, pcp_meta = self._compute_pcp_hash(orig_code, lang, fn_name, candidate_code)
            verdict_detail = (
                f"Trọng tài xác nhận VERIFIED_RELEASE (strategy={strategy}): 0 lỗi còn lại, "
                f"chặn {cleared_attacks}/{len(prior_attacks)} phản ví dụ Red, "
                f"bảo toàn {preserved_safe}/{len(safe_cases)} ca an toàn. PCP={pcp_hash[:16]}..."
            )
        else:
            reasons: List[str] = []
            if remaining_bugs:
                reasons.append(f"còn {remaining_bugs} lỗi")
            if failed_attacks:
                reasons.append(f"chưa chặn {len(failed_attacks)} phản ví dụ Red")
            if not all_safe_ok:
                reasons.append(f"chỉ bảo toàn {preserved_safe}/{len(safe_cases)} ca an toàn")
            verdict_detail = f"Trọng tài từ chối bản vá ({', '.join(reasons)})."

        new_round = int(match["rounds"]) + 1
        blue_score = int(match["blue_score"]) + (1 if verified else 0)
        red_score = int(match["red_score"])
        new_status = "VERIFIED_RELEASE" if verified else str(match["status"])
        if not verified and new_status == "VERIFIED_RELEASE":
            new_status = "RED_LEADING"
        next_code = candidate_code if verified else cur_code
        red_outcome = 0.0 if verified else 1.0

        now = time.time()
        event = {
            "round": new_round,
            "timestamp": now,
            "side": "BLUE",
            "agent": blue_agent,
            "action": "DEFEND",
            "strategy": strategy,
            "accepted": verified,
            "remaining_bugs": remaining_bugs,
            "cleared_attacks": cleared_attacks,
            "total_attacks": len(prior_attacks),
            "preserved_safe_cases": preserved_safe,
            "checked_safe_cases": len(safe_cases),
            "pcp_sha256": pcp_hash,
            "pcp_status": pcp_meta.get("pcp_status", ""),
            "verdict": "VERIFIED_RELEASE" if verified else "PATCH_REJECTED",
            "note": note or verdict_detail,
            "detail": verdict_detail,
        }
        events = list(match["events"]) + [event]

        with self._lock, self._connect() as conn:
            red_elo, blue_elo = self._apply_elo_result(
                conn,
                red_agent=red_agent,
                blue_agent=blue_agent,
                red_outcome=red_outcome,
                attack_landed=False,
                patch_verified=verified,
            )
            event["red_elo"] = red_elo
            event["blue_elo"] = blue_elo
            events[-1] = event
            conn.execute(
                """
                UPDATE arena_matches
                SET updated_at = ?, current_code = ?, status = ?, blue_agent = ?,
                    red_score = ?, blue_score = ?, rounds = ?, verified_release = ?, events_json = ?
                WHERE id = ?
                """,
                (
                    now,
                    next_code,
                    new_status,
                    blue_agent,
                    red_score,
                    blue_score,
                    new_round,
                    1 if verified else 0,
                    json.dumps(events, ensure_ascii=False),
                    mid,
                ),
            )
            updated_row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
            conn.commit()

        updated_match = self._row_to_match(updated_row)  # type: ignore[arg-type]
        self._emit_event({"match_id": mid, **event})
        return {
            "ok": True,
            "match_id": mid,
            "accepted": verified,
            "verified_release": verified,
            "strategy": strategy,
            "remaining_bugs": remaining_bugs,
            "cleared_attacks": cleared_attacks,
            "preserved_safe_cases": preserved_safe,
            "checked_safe_cases": len(safe_cases),
            "pcp_sha256": pcp_hash,
            "pcp": pcp_meta,
            "verdict": event["verdict"],
            "red_elo": red_elo,
            "blue_elo": blue_elo,
            "summary": verdict_detail,
            "event": event,
            "match": updated_match,
        }

    def _record_rejected_defense(
        self,
        mid: int,
        match: Dict[str, Any],
        blue_agent: str,
        red_agent: str,
        reason: str,
        note: str,
        strategy: str,
    ) -> Dict[str, Any]:
        new_round = int(match["rounds"]) + 1
        now = time.time()
        event = {
            "round": new_round,
            "timestamp": now,
            "side": "BLUE",
            "agent": blue_agent,
            "action": "DEFEND",
            "strategy": strategy,
            "accepted": False,
            "remaining_bugs": -1,
            "pcp_sha256": "",
            "verdict": "PATCH_REJECTED",
            "note": note or reason,
            "detail": reason,
        }
        events = list(match["events"]) + [event]
        new_status = "RED_LEADING" if match["status"] != "OPEN" else "OPEN"
        with self._lock, self._connect() as conn:
            red_elo, blue_elo = self._apply_elo_result(
                conn,
                red_agent=red_agent,
                blue_agent=blue_agent,
                red_outcome=1.0,
                attack_landed=False,
                patch_verified=False,
            )
            event["red_elo"] = red_elo
            event["blue_elo"] = blue_elo
            events[-1] = event
            conn.execute(
                """
                UPDATE arena_matches
                SET updated_at = ?, status = ?, blue_agent = ?, rounds = ?,
                    verified_release = 0, events_json = ?
                WHERE id = ?
                """,
                (now, new_status, blue_agent, new_round, json.dumps(events, ensure_ascii=False), mid),
            )
            updated_row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
            conn.commit()
        updated_match = self._row_to_match(updated_row)  # type: ignore[arg-type]
        self._emit_event({"match_id": mid, **event})
        return {
            "ok": True,
            "match_id": mid,
            "accepted": False,
            "verified_release": False,
            "strategy": strategy,
            "verdict": "PATCH_REJECTED",
            "red_elo": red_elo,
            "blue_elo": blue_elo,
            "summary": reason,
            "event": event,
            "match": updated_match,
        }

    def run_auto_round(self, match_id: int) -> Dict[str, Any]:
        mid = int(match_id)
        match = self.get_match(mid)
        if match is None:
            return {"ok": False, "error": f"Không tìm thấy trận đấu #{mid}."}

        red_res = self.submit_red_attack(
            mid,
            agent=str(match["red_agent"]),
            attack_type="counterexample",
            inputs=None,
            note="Vòng tấn công tự động (Red-Auto).",
        )
        if not red_res.get("ok"):
            return red_res

        blue_res = self.submit_blue_defense(
            mid,
            agent=str(match["blue_agent"]),
            patched_code="",
            note="Vòng tự vá CEGIS tự động (Blue-CEGIS).",
        )
        if not blue_res.get("ok"):
            return blue_res

        final_match = blue_res.get("match") or self.get_match(mid)
        verdict = (
            "VERIFIED_RELEASE"
            if blue_res.get("verified_release")
            else ("RED_ADVANTAGE" if red_res.get("landed") else "STALEMATE")
        )
        return {
            "ok": True,
            "match_id": mid,
            "verdict": verdict,
            "red": red_res,
            "blue": blue_res,
            "match": final_match,
            "summary": (
                f"Hiệp tự động trận #{mid}: Red={'TRÚNG' if red_res.get('landed') else 'CHẶN'} | "
                f"Blue={blue_res.get('verdict')} -> {final_match.get('status') if final_match else verdict}."
            ),
        }

    def get_match(self, match_id: int) -> Optional[Dict[str, Any]]:
        mid = int(match_id)
        with self._lock, self._connect() as conn:
            row = conn.execute("SELECT * FROM arena_matches WHERE id = ?", (mid,)).fetchone()
        if row is None:
            return None
        return self._row_to_match(row)

    def list_matches(self, limit: int = 20) -> List[Dict[str, Any]]:
        lim = max(1, min(int(limit), 200))
        with self._lock, self._connect() as conn:
            rows = conn.execute(
                "SELECT * FROM arena_matches ORDER BY updated_at DESC, id DESC LIMIT ?",
                (lim,),
            ).fetchall()
        return [self._row_to_match(r) for r in rows]

    def get_leaderboard(self, limit: int = 20) -> List[Dict[str, Any]]:
        lim = max(1, min(int(limit), 200))
        with self._lock, self._connect() as conn:
            rows = conn.execute(
                """
                SELECT agent_name, role, elo, wins, losses, draws,
                       attacks_landed, patches_verified, updated_at
                FROM arena_agents
                ORDER BY elo DESC, wins DESC, agent_name ASC
                LIMIT ?
                """,
                (lim,),
            ).fetchall()
        return [dict(r) for r in rows]
