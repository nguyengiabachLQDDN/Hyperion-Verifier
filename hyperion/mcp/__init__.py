"""Zero-Dependency Dual-Transport MCP Server (Stdio JSON-RPC 2.0 + Streamable HTTP) cho HYPERION."""

from hyperion.mcp.server import (
    MCP_PROTOCOL_VERSION,
    HyperionMCPCore,
    generate_mcp_config,
    generate_all_mcp_configs,
    run_stdio_server,
)

__all__ = [
    "MCP_PROTOCOL_VERSION",
    "HyperionMCPCore",
    "generate_mcp_config",
    "generate_all_mcp_configs",
    "run_stdio_server",
]
