"""Inter-Procedural Call-Graph Taint Analysis & SARIF 2.1.0 Reporting."""

from hyperion.security.callgraph import scan_project_security
from hyperion.security.sarif import build_sarif_report

__all__ = ["scan_project_security", "build_sarif_report"]
