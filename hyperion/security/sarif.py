"""SARIF 2.1.0 Exporter for HYPERION Inter-Procedural Call-Graph Security Scans."""

import hashlib
from typing import Any, Dict, List, Tuple

SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_VERSION = "2.1.0"
TOOL_NAME = "HYPERION Verifier"
TOOL_VERSION = "1.0.0"

_RULE_DEFS: List[Dict[str, Any]] = [
    {
        "id": "HYP-TAINT-MULTIHOP",
        "name": "InterProceduralTaintFlow",
        "shortDescription": {"text": "Luồng dữ liệu taint đa bước liên hàm đi tới sink bảo mật"},
        "fullDescription": {
            "text": "Dữ liệu chưa được kiểm duyệt đi qua nhiều hàm/tệp và chạm tới sink nhạy cảm (SQL, OS command, eval, buffer write)."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["security", "taint", "inter-procedural", "CWE-89"],
            "cwe": "CWE-89",
            "precision": "high",
            "security-severity": "9.0",
        },
    },
    {
        "id": "HYP-TAINT-SINK",
        "name": "TaintedDataReachesSink",
        "shortDescription": {"text": "Dữ liệu chưa kiểm duyệt đi thẳng tới sink bảo mật"},
        "fullDescription": {
            "text": "Thực thi ký hiệu DPLL(T) chứng minh tồn tại đường chạy khả thi đưa dữ liệu không tin cậy tới sink nhạy cảm."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["security", "taint", "CWE-89"],
            "cwe": "CWE-89",
            "precision": "high",
            "security-severity": "8.6",
        },
    },
    {
        "id": "HYP-DIV-ZERO",
        "name": "DivisionByZero",
        "shortDescription": {"text": "Nguy cơ chia cho 0 trên đường chạy khả thi"},
        "fullDescription": {
            "text": "Bộ giải DPLL(T) tìm được phản ví dụ cụ thể khiến số chia bằng 0."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["correctness", "reliability", "CWE-369"],
            "cwe": "CWE-369",
            "precision": "high",
            "security-severity": "7.5",
        },
    },
    {
        "id": "HYP-BUFFER-OOB",
        "name": "BufferOutOfBounds",
        "shortDescription": {"text": "Truy cập mảng vượt ngoài giới hạn biên"},
        "fullDescription": {
            "text": "Thực thi ký hiệu tìm được phản ví dụ chỉ số âm hoặc vượt quá độ dài mảng."
        },
        "defaultConfiguration": {"level": "error"},
        "properties": {
            "tags": ["security", "memory", "CWE-125"],
            "cwe": "CWE-125",
            "precision": "high",
            "security-severity": "8.8",
        },
    },
    {
        "id": "HYP-ASSERT-FAIL",
        "name": "AssertionViolation",
        "shortDescription": {"text": "Khẳng định (assert) bị vi phạm trên đường chạy khả thi"},
        "fullDescription": {
            "text": "Bộ giải DPLL(T) tìm được đầu vào cụ thể khiến điều kiện assert sai."
        },
        "defaultConfiguration": {"level": "warning"},
        "properties": {
            "tags": ["correctness", "reliability", "CWE-617"],
            "cwe": "CWE-617",
            "precision": "high",
            "security-severity": "6.0",
        },
    },
]

_VALID_LEVELS = {"error", "warning", "note", "none"}


def _normalize_uri(path_str: str) -> str:
    uri = (path_str or "unknown").replace("\\", "/")
    while uri.startswith("./"):
        uri = uri[2:]
    return uri


def _split_chain_step(step: str) -> Tuple[str, str]:
    if ":" in step:
        file_part, fn_part = step.rsplit(":", 1)
        if "@" in fn_part:
            fn_part = fn_part.split("@", 1)[0]
        return _normalize_uri(file_part), fn_part
    return "unknown", step


def _fingerprint(finding: Dict[str, Any]) -> str:
    raw = "|".join(
        [
            str(finding.get("rule_id", "")),
            _normalize_uri(str(finding.get("file", ""))),
            str(finding.get("function", "")),
            str(finding.get("line", 1)),
            "->".join(str(x) for x in (finding.get("call_chain") or [])),
        ]
    )
    return hashlib.sha256(raw.encode("utf-8", errors="replace")).hexdigest()[:24]


def _make_rule_stub(rule_id: str, cwe: str) -> Dict[str, Any]:
    tags = ["security", "hyperion"]
    if cwe:
        tags.append(cwe)
    return {
        "id": rule_id,
        "name": rule_id,
        "shortDescription": {"text": f"Phát hiện từ HYPERION ({rule_id})"},
        "defaultConfiguration": {"level": "warning"},
        "properties": {
            "tags": tags,
            "cwe": cwe or "CWE-703",
        },
    }


def build_sarif_report(scan_result: Dict[str, Any]) -> Dict[str, Any]:
    """Chuyển đổi kết quả scan_project_security() sang định dạng chuẩn SARIF 2.1.0."""
    rules: List[Dict[str, Any]] = [
        {
            **r,
            "properties": {
                **r["properties"],
                "tags": list(r["properties"]["tags"]),
            },
        }
        for r in _RULE_DEFS
    ]
    rule_index_map: Dict[str, int] = {r["id"]: idx for idx, r in enumerate(rules)}

    summaries: Dict[str, Any] = scan_result.get("summaries") or {}
    node_lines: Dict[str, int] = {}
    for nid, info in summaries.items():
        if isinstance(info, dict):
            node_lines[str(nid)] = max(1, int(info.get("line") or 1))
    call_graph = scan_result.get("call_graph") or {}
    for node in call_graph.get("nodes") or []:
        if isinstance(node, dict) and node.get("id"):
            node_lines.setdefault(str(node["id"]), max(1, int(node.get("line") or 1)))

    results: List[Dict[str, Any]] = []
    for finding in scan_result.get("findings") or []:
        if not isinstance(finding, dict):
            continue
        rule_id = str(finding.get("rule_id") or "HYP-TAINT-SINK")
        cwe = str(finding.get("cwe") or "")
        if rule_id not in rule_index_map:
            rule_index_map[rule_id] = len(rules)
            rules.append(_make_rule_stub(rule_id, cwe))

        raw_level = str(finding.get("sarif_level") or "warning").lower()
        level = raw_level if raw_level in _VALID_LEVELS else "warning"
        uri = _normalize_uri(str(finding.get("file") or "unknown"))
        line_no = max(1, int(finding.get("line") or 1))
        fn_name = str(finding.get("function") or "")
        message_text = str(finding.get("message") or f"Phát hiện {rule_id}")
        call_chain = [str(s) for s in (finding.get("call_chain") or [])]

        res_obj: Dict[str, Any] = {
            "ruleId": rule_id,
            "ruleIndex": rule_index_map[rule_id],
            "level": level,
            "message": {"text": message_text},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {
                            "uri": uri,
                            "uriBaseId": "%SRCROOT%",
                        },
                        "region": {"startLine": line_no},
                    },
                    "logicalLocations": (
                        [{"name": fn_name, "kind": "function"}] if fn_name else []
                    ),
                }
            ],
            "partialFingerprints": {
                "primaryLocationLineHash": _fingerprint(finding),
            },
            "properties": {
                "id": finding.get("id", ""),
                "cwe": cwe or rules[rule_index_map[rule_id]]["properties"].get("cwe", ""),
                "kind": finding.get("kind", ""),
                "severity": finding.get("severity", ""),
                "hops": int(finding.get("hops") or max(1, len(call_chain))),
                "inputs": dict(finding.get("inputs") or {}),
            },
        }

        if len(call_chain) >= 2:
            tf_locations: List[Dict[str, Any]] = []
            for idx, step in enumerate(call_chain):
                step_file, step_fn = _split_chain_step(step)
                step_line = node_lines.get(step, line_no if idx == 0 else 1)
                if idx == 0:
                    step_msg = f"Điểm bắt đầu dữ liệu taint tại {step}"
                elif idx == len(call_chain) - 1:
                    step_msg = f"Điểm sink nhạy cảm tại {step}"
                else:
                    step_msg = f"Lan truyền taint qua hàm trung gian {step}"
                tf_locations.append(
                    {
                        "location": {
                            "physicalLocation": {
                                "artifactLocation": {
                                    "uri": step_file,
                                    "uriBaseId": "%SRCROOT%",
                                },
                                "region": {"startLine": max(1, int(step_line))},
                            },
                            "logicalLocations": [{"name": step_fn, "kind": "function"}],
                            "message": {"text": step_msg},
                        },
                        "nestingLevel": idx,
                    }
                )
            res_obj["codeFlows"] = [
                {
                    "message": {
                        "text": f"Chuỗi lan truyền taint đa bước: {' -> '.join(call_chain)}"
                    },
                    "threadFlows": [{"locations": tf_locations}],
                }
            ]

        results.append(res_obj)

    return {
        "$schema": SARIF_SCHEMA,
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": TOOL_NAME,
                        "version": TOOL_VERSION,
                        "rules": rules,
                    }
                },
                "results": results,
                "invocations": [
                    {
                        "executionSuccessful": bool(scan_result.get("ok", True)),
                    }
                ],
            }
        ],
    }
