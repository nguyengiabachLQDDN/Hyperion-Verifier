// language: TypeScript, file: web/src/app.ts, target: Browser ES Module
// Giao diện Web Studio HYPERION (100% tiếng Việt): SSE Telemetry, Đồ thị CFG/UNSAT/Tua vết, Sinh Unit Test, Kiểm chứng Tương đương & Diệt Mutant SMT

export interface CfgNode {
  id: number;
  label: string;
  inst_count: number;
  instructions: string[];
  is_entry: boolean;
  is_exit: boolean;
  is_loop_header: boolean;
  in_loop: boolean;
  has_sink: boolean;
  has_assert: boolean;
  idom: number;
  is_dead?: boolean;
  dead_reason?: string;
  x?: number;
  y?: number;
}

export interface CfgEdge {
  source: number;
  target: number;
  kind: string;
  is_dead?: boolean;
}

export interface CfgGraph {
  function: string;
  language: string;
  cyclomatic_complexity: number;
  loop_count: number;
  nodes: CfgNode[];
  edges: CfgEdge[];
  dom_edges: { source: number; target: number }[];
  dfg_edges: { source: number; target: number; var: string }[];
}

export interface TraceStep {
  step: number;
  block_id: number;
  block_label: string;
  line: number;
  instruction: string;
  vars: Record<string, unknown>;
  intervals: Record<string, string>;
  event: string;
}

interface JsWorkerStat {
  id: number;
  satSolved: number;
  clausesPerSec: number;
}

interface CallGraphNodeData {
  id: string | number;
  name: string;
  file: string;
  language?: string;
  line?: number;
  is_source?: boolean;
  is_sanitizer?: boolean;
  has_sink?: boolean;
  tainted_params?: number[];
  tainted_return?: boolean;
  bug_count?: number;
}

interface CallGraphEdgeData {
  from: string | number;
  to: string | number;
  line?: number;
  tainted?: boolean;
  param_flow?: unknown;
}

interface PatchProofCertificate {
  engine?: string;
  target_bugs_before?: number;
  target_bugs_after?: number;
  safe_paths_checked?: number;
  safe_paths_preserved?: number;
  smt_queries?: number;
}

interface BestPatchData {
  patch_id?: string | number;
  strategy?: string;
  title?: string;
  verified?: boolean;
  unified_diff?: string;
  patched_code?: string;
  proof_certificate?: PatchProofCertificate;
}

interface SecurityFindingData {
  id?: string;
  rule_id?: string;
  cwe?: string;
  kind?: string;
  severity?: string;
  file?: string;
  function?: string;
  line?: number;
  message?: string;
  call_chain?: string[];
  hops?: number;
}

const SAMPLE_PY = `def audit_packet_gateway(user_input, header_len, mode):
    buf = [10, 20, 30, 40, 50, 60]
    token = read_packet(user_input)
    acc = (header_len ^ 19) + 4
    if header_len > 30 and header_len < 10:
        return -999
    if mode == 7 and header_len >= 6:
        val = buf[header_len]
        acc = acc + val
    if mode < 0:
        sql_query(token, acc)
    denom = mode - 3
    if header_len > 12:
        acc = acc // denom
    assert acc >= 0, "gateway_acc_non_negative"
    return acc
`;

const SAMPLE_TS = `export function verifySessionFrame(frameLen: number, flags: number, slot: number, untrustedPayload: number): number {
    let slots = [1, 2, 3, 4];
    let sig = (frameLen ^ 29) + (flags & 15);
    if (flags > 20 && flags < 5) {
        return -1;
    }
    if (flags == 5 && slot >= 4) {
        let bad = slots[slot];
        sig = sig + bad;
    }
    if (frameLen == 21 && flags < 0) {
        sqlExec(untrustedPayload, sig);
    }
    assert(sig > -100, "sig_invariant");
    return sig;
}
`;

const SAMPLE_EQUIV_OLD_PY = `def tinh_phi_truy_cap(role, amount, coupon):
    if role <= 0:
        return -1
    fee = amount * 2
    if role == 2:
        fee = fee - coupon
    else:
        if coupon > 10:
            fee = fee - 10
        else:
            fee = fee - coupon
    if fee < 0:
        return 0
    return fee
`;

const SAMPLE_EQUIV_NEW_PY = `def tinh_phi_moi(role, amount, coupon):
    if role <= 0:
        return -1
    discount = coupon
    if role != 2 and coupon > 10:
        discount = 10
    fee = amount * 2 - discount
    if fee < 0:
        return 0
    return fee
`;

const SAMPLE_PATCH_PY = `def xu_ly_khung_du_lieu(idx, factor):
    bang = [10, 20, 30, 40]
    tong = 0
    if idx >= 4:
        tong = bang[idx]
    denom = factor - 5
    ket_qua = 100 // denom
    return tong + ket_qua
`;

const SAMPLE_PATCH_TS = `export function xuLyKhungDuLieu(idx: number, factor: number): number {
    let bang: number[] = [10, 20, 30, 40];
    let tong: number = 0;
    if (idx >= 4) {
        tong = bang[idx];
    }
    let denom = factor - 5;
    let ketQua = 100 / denom;
    return tong + ketQua;
}
`;

const $ = <T extends HTMLElement>(id: string): T => document.getElementById(id) as T;

interface CanvasPalette {
  grid: string;
  axisLabel: string;
  cpu: string;
  ram: string;
  smt: string;
  mut: string;
  cfgEdgeDefault: string;
  cfgEdgeTrue: string;
  cfgEdgeFalse: string;
  cfgEdgeBack: string;
  cfgEdgeDead: string;
  cfgEdgeDom: string;
  cfgEdgeDfg: string;
  cfgNodeBg: string;
  cfgNodeBorder: string;
  cfgNodeDeadBg: string;
  cfgNodeDeadBorder: string;
  cfgNodeEntryBg: string;
  cfgNodeEntryBorder: string;
  cfgNodeSinkBg: string;
  cfgNodeSinkBorder: string;
  cfgNodeLoopBg: string;
  cfgNodeLoopBorder: string;
  cfgNodeExitBg: string;
  cfgNodeExitBorder: string;
  cfgNodeReplayBg: string;
  cfgNodeReplayBorder: string;
  cfgNodeSelectedBorder: string;
  cfgText: string;
  cfgSubText: string;
  cfgDeadSubText: string;
}

function getCanvasPalette(): CanvasPalette {
  const isLight = document.documentElement.dataset.theme === "light";
  if (isLight) {
    return {
      grid: "#e4e1d6",
      axisLabel: "#6e6b62",
      cpu: "#c96442",
      ram: "#5f7247",
      smt: "#4e7ca8",
      mut: "#6e6b62",
      cfgEdgeDefault: "#6e6b62",
      cfgEdgeTrue: "#5f7247",
      cfgEdgeFalse: "#b57918",
      cfgEdgeBack: "#c96442",
      cfgEdgeDead: "#c04134",
      cfgEdgeDom: "rgba(78, 124, 168, 0.5)",
      cfgEdgeDfg: "rgba(201, 100, 66, 0.42)",
      cfgNodeBg: "#ffffff",
      cfgNodeBorder: "#c9c5b6",
      cfgNodeDeadBg: "#fbeceb",
      cfgNodeDeadBorder: "#c04134",
      cfgNodeEntryBg: "#edf3f8",
      cfgNodeEntryBorder: "#4e7ca8",
      cfgNodeSinkBg: "#faeee9",
      cfgNodeSinkBorder: "#c96442",
      cfgNodeLoopBg: "#faf4e6",
      cfgNodeLoopBorder: "#b57918",
      cfgNodeExitBg: "#eef3ea",
      cfgNodeExitBorder: "#5f7247",
      cfgNodeReplayBg: "#e3edf6",
      cfgNodeReplayBorder: "#4e7ca8",
      cfgNodeSelectedBorder: "#c96442",
      cfgText: "#141413",
      cfgSubText: "#5e5c54",
      cfgDeadSubText: "#a83428",
    };
  }
  return {
    grid: "#2a2824",
    axisLabel: "#7c7a72",
    cpu: "#d97757",
    ram: "#788c5d",
    smt: "#6a9bcc",
    mut: "#b0aea5",
    cfgEdgeDefault: "#7a7870",
    cfgEdgeTrue: "#788c5d",
    cfgEdgeFalse: "#e0a448",
    cfgEdgeBack: "#d97757",
    cfgEdgeDead: "#d95d4e",
    cfgEdgeDom: "rgba(106, 155, 204, 0.5)",
    cfgEdgeDfg: "rgba(217, 119, 87, 0.42)",
    cfgNodeBg: "#1c1b19",
    cfgNodeBorder: "#423f38",
    cfgNodeDeadBg: "#2b1815",
    cfgNodeDeadBorder: "#d95d4e",
    cfgNodeEntryBg: "#172330",
    cfgNodeEntryBorder: "#6a9bcc",
    cfgNodeSinkBg: "#2c1b16",
    cfgNodeSinkBorder: "#d97757",
    cfgNodeLoopBg: "#28231a",
    cfgNodeLoopBorder: "#e0a448",
    cfgNodeExitBg: "#1c2419",
    cfgNodeExitBorder: "#788c5d",
    cfgNodeReplayBg: "#1e2d3d",
    cfgNodeReplayBorder: "#6a9bcc",
    cfgNodeSelectedBorder: "#d97757",
    cfgText: "#faf9f5",
    cfgSubText: "#b0aea5",
    cfgDeadSubText: "#f0998d",
  };
}

class CfgRenderer {
  private canvas: HTMLCanvasElement;
  private ctx: CanvasRenderingContext2D;
  private graph: CfgGraph | null = null;
  private selectedId: number | null = null;
  private activeReplayBlockId: number | null = null;
  private dragNode: CfgNode | null = null;
  private panning = false;
  private panX = 40;
  private panY = 30;
  private zoom = 1.0;
  private lastMouse = { x: 0, y: 0 };
  public showDead = true;
  public showDom = true;
  public showDfg = true;

  private animFrameId: number | null = null;

  constructor(canvas: HTMLCanvasElement) {
    this.canvas = canvas;
    this.ctx = canvas.getContext("2d")!;
    this.bindEvents();
  }

  public setGraph(g: CfgGraph | null): void {
    this.graph = g;
    this.selectedId = null;
    this.activeReplayBlockId = null;
    if (g) {
      this.layoutGraph(g);
      this.startLoop();
    } else {
      this.drawFrame();
    }
  }

  private startLoop(): void {
    if (this.animFrameId === null) {
      this.animFrameId = requestAnimationFrame(this.animate);
    }
  }

  public setActiveReplayBlock(blockId: number | null): void {
    this.activeReplayBlockId = blockId;
    this.drawFrame();
  }

  public redraw(): void {
    this.drawFrame();
  }

  public resetLayout(): void {
    if (!this.graph) return;
    this.panX = 40;
    this.panY = 30;
    this.zoom = 1.0;
    this.layoutGraph(this.graph);
    this.drawFrame();
  }

  private layoutGraph(g: CfgGraph): void {
    const w = this.canvas.width || 800;
    const cols = Math.max(2, Math.ceil(Math.sqrt(g.nodes.length)));
    g.nodes.forEach((n, idx) => {
      const row = Math.floor(idx / cols);
      const col = idx % cols;
      n.x = 120 + col * 210 + (row % 2) * 45;
      n.y = 80 + row * 125;
    });
    if (g.nodes.length > 0 && w > 0) {
      this.panX = Math.max(20, (w - cols * 210) / 2);
    }
  }

  private toWorld(sx: number, sy: number): { x: number; y: number } {
    return { x: (sx - this.panX) / this.zoom, y: (sy - this.panY) / this.zoom };
  }

  private bindEvents(): void {
    this.canvas.addEventListener("mousedown", (e) => {
      const rect = this.canvas.getBoundingClientRect();
      const sx = e.clientX - rect.left;
      const sy = e.clientY - rect.top;
      this.lastMouse = { x: sx, y: sy };
      const pt = this.toWorld(sx, sy);

      if (this.graph) {
        for (const n of this.graph.nodes) {
          if (Math.abs(pt.x - (n.x ?? 0)) < 78 && Math.abs(pt.y - (n.y ?? 0)) < 28) {
            this.dragNode = n;
            this.selectedId = n.id;
            this.updateOverlay(n);
            return;
          }
        }
      }
      this.panning = true;
    });

    window.addEventListener("mousemove", (e) => {
      if (!this.dragNode && !this.panning) return;
      const rect = this.canvas.getBoundingClientRect();
      const sx = e.clientX - rect.left;
      const sy = e.clientY - rect.top;
      if (this.dragNode) {
        const pt = this.toWorld(sx, sy);
        this.dragNode.x = pt.x;
        this.dragNode.y = pt.y;
      } else if (this.panning) {
        this.panX += sx - this.lastMouse.x;
        this.panY += sy - this.lastMouse.y;
      }
      this.lastMouse = { x: sx, y: sy };
    });

    window.addEventListener("mouseup", () => {
      this.dragNode = null;
      this.panning = false;
    });

    this.canvas.addEventListener("wheel", (e) => {
      e.preventDefault();
      const factor = e.deltaY < 0 ? 1.1 : 0.9;
      this.zoom = Math.max(0.35, Math.min(2.5, this.zoom * factor));
    }, { passive: false });
  }

  private updateOverlay(n: CfgNode): void {
    const box = $("cfgBlockOverlay");
    const deadTxt = n.is_dead ? `\n[NHÁNH CODE CHẾT UNSAT]: ${n.dead_reason || "Không thể đạt tới"}` : "";
    const lines = [
      `${n.label} (idom=B${n.idom}, số lệnh=${n.inst_count})${deadTxt}`,
      "----------------------------------------",
      ...n.instructions,
    ];
    box.textContent = lines.join("\n");
  }

  private drawArrow(x1: number, y1: number, x2: number, y2: number, color: string, dashed = false): void {
    const ctx = this.ctx;
    ctx.save();
    ctx.strokeStyle = color;
    ctx.fillStyle = color;
    ctx.lineWidth = 1.6;
    if (dashed) ctx.setLineDash([5, 4]);
    ctx.beginPath();
    ctx.moveTo(x1, y1);
    ctx.lineTo(x2, y2);
    ctx.stroke();

    const ang = Math.atan2(y2 - y1, x2 - x1);
    const len = 8;
    ctx.beginPath();
    ctx.moveTo(x2, y2);
    ctx.lineTo(x2 - len * Math.cos(ang - 0.38), y2 - len * Math.sin(ang - 0.38));
    ctx.lineTo(x2 - len * Math.cos(ang + 0.38), y2 - len * Math.sin(ang + 0.38));
    ctx.closePath();
    ctx.fill();
    ctx.restore();
  }

  private animate = (): void => {
    this.drawFrame();
    if (this.graph && this.graph.nodes.length > 0) {
      this.animFrameId = requestAnimationFrame(this.animate);
    } else {
      this.animFrameId = null;
    }
  };

  private drawFrame(): void {
    const parent = this.canvas.parentElement;
    if (parent) {
      if (this.canvas.width !== parent.clientWidth || this.canvas.height !== parent.clientHeight) {
        this.canvas.width = Math.max(300, parent.clientWidth);
        this.canvas.height = Math.max(300, parent.clientHeight);
      }
    }
    const ctx = this.ctx;
    const pal = getCanvasPalette();
    ctx.clearRect(0, 0, this.canvas.width, this.canvas.height);

    if (this.graph && this.graph.nodes.length > 0) {
      const nodeMap = new Map<number, CfgNode>();
      for (const n of this.graph.nodes) nodeMap.set(n.id, n);

      ctx.save();
      ctx.translate(this.panX, this.panY);
      ctx.scale(this.zoom, this.zoom);

      if (this.showDom) {
        for (const de of this.graph.dom_edges) {
          const s = nodeMap.get(de.source);
          const t = nodeMap.get(de.target);
          if (s && t) {
            this.drawArrow((s.x ?? 0) - 10, s.y ?? 0, (t.x ?? 0) - 10, (t.y ?? 0) - 24, pal.cfgEdgeDom, true);
          }
        }
      }

      if (this.showDfg) {
        for (const fe of this.graph.dfg_edges) {
          const s = nodeMap.get(fe.source);
          const t = nodeMap.get(fe.target);
          if (s && t) {
            this.drawArrow((s.x ?? 0) + 12, s.y ?? 0, (t.x ?? 0) + 12, (t.y ?? 0) - 24, pal.cfgEdgeDfg, true);
          }
        }
      }

      for (const e of this.graph.edges) {
        const s = nodeMap.get(e.source);
        const t = nodeMap.get(e.target);
        if (!s || !t) continue;
        let col = pal.cfgEdgeDefault;
        let dashed = false;
        if (this.showDead && e.is_dead) {
          col = pal.cfgEdgeDead;
          dashed = true;
        } else if (e.kind === "true") col = pal.cfgEdgeTrue;
        else if (e.kind === "false") col = pal.cfgEdgeFalse;
        else if (e.kind === "back_edge") col = pal.cfgEdgeBack;
        this.drawArrow(s.x ?? 0, (s.y ?? 0) + 26, t.x ?? 0, (t.y ?? 0) - 26, col, dashed);
      }

      for (const n of this.graph.nodes) {
        const x = (n.x ?? 0) - 76;
        const y = (n.y ?? 0) - 26;
        let border = pal.cfgNodeBorder;
        let fill = pal.cfgNodeBg;
        if (this.showDead && n.is_dead) {
          border = pal.cfgNodeDeadBorder;
          fill = pal.cfgNodeDeadBg;
        } else if (n.is_entry) {
          border = pal.cfgNodeEntryBorder;
          fill = pal.cfgNodeEntryBg;
        } else if (n.has_sink) {
          border = pal.cfgNodeSinkBorder;
          fill = pal.cfgNodeSinkBg;
        } else if (n.is_loop_header) {
          border = pal.cfgNodeLoopBorder;
          fill = pal.cfgNodeLoopBg;
        } else if (n.is_exit) {
          border = pal.cfgNodeExitBorder;
          fill = pal.cfgNodeExitBg;
        }

        const isReplayFocus = this.activeReplayBlockId === n.id;
        if (isReplayFocus) {
          border = pal.cfgNodeReplayBorder;
          fill = pal.cfgNodeReplayBg;
        } else if (this.selectedId === n.id) {
          border = pal.cfgNodeSelectedBorder;
        }

        ctx.save();
        if (this.showDead && n.is_dead) {
          ctx.setLineDash([4, 3]);
        }
        ctx.fillStyle = fill;
        ctx.strokeStyle = border;
        ctx.lineWidth = isReplayFocus ? 3 : (this.selectedId === n.id ? 2.5 : 1.5);
        ctx.beginPath();
        ctx.roundRect(x, y, 152, 52, 6);
        ctx.fill();
        ctx.stroke();
        ctx.restore();

        ctx.fillStyle = pal.cfgText;
        ctx.font = "bold 11px Consolas, monospace";
        ctx.fillText(n.label.slice(0, 20), x + 8, y + 18);
        ctx.fillStyle = (this.showDead && n.is_dead) ? pal.cfgDeadSubText : pal.cfgSubText;
        ctx.font = "10px Consolas, monospace";
        const tag = (this.showDead && n.is_dead)
          ? "UNSAT CHẾT"
          : n.has_sink ? "ĐÍCH SINK" : n.is_loop_header ? "VÒNG LẶP" : n.is_entry ? "ĐẦU VÀO" : n.is_exit ? "KẾT THÚC" : "KHỐI";
        ctx.fillText(`${tag} | ${n.inst_count} lệnh`, x + 8, y + 38);
      }

      ctx.restore();
    }
  }
}

class HyperionStudio {
  private cfgRenderer: CfgRenderer;
  private jsWorkers: Worker[] = [];
  private jsStats = new Map<number, JsWorkerStat>();
  private catalog: any[] = [];
  private activeFnDetail: any = null;
  private traceSteps: TraceStep[] = [];
  private traceIndex = 0;
  private sse: EventSource | null = null;
  private lastTelemetryHistory: any[] = [];
  private mcpInfo: any = null;
  private lastPatchedCode = "";
  private lastPatchLang = "python";
  private selectedCgNodeId: string | null = null;
  private lastCallGraph: { nodes: CallGraphNodeData[]; edges: CallGraphEdgeData[] } = { nodes: [], edges: [] };

  constructor() {
    this.cfgRenderer = new CfgRenderer($<HTMLCanvasElement>("cfgCanvas"));
    this.bindUI();
    this.initTheme();
    this.drawTelemetryChart([]);
    this.loadSampleCode();
    this.loadEquivalenceSamples();
    this.loadPatchSample();
    this.refreshStatusOnce();
    this.refreshLeaderboard();
    this.refreshMcpInfo();
    setTimeout(() => this.connectSSE(), 3500);
  }

  private initTheme(): void {
    let saved: string | null = null;
    try {
      saved = localStorage.getItem("hyperion-theme");
    } catch {
      saved = null;
    }
    const theme: "dark" | "light" = saved === "light" ? "light" : "dark";
    this.applyTheme(theme);
  }

  private applyTheme(theme: "dark" | "light"): void {
    document.documentElement.dataset.theme = theme;
    try {
      localStorage.setItem("hyperion-theme", theme);
    } catch {
      // Bỏ qua nếu trình duyệt chặn localStorage
    }
    const btn = $("btnThemeToggle");
    if (btn) {
      const sun = btn.querySelector(".ico-sun");
      const moon = btn.querySelector(".ico-moon");
      if (sun) sun.classList.toggle("hidden", theme === "light");
      if (moon) moon.classList.toggle("hidden", theme === "dark");
    }
    const lbl = $("themeToggleLabel");
    if (lbl) {
      lbl.textContent = theme === "light" ? "Giao diện Tối" : "Giao diện Sáng";
    }
    this.cfgRenderer.redraw();
    this.drawTelemetryChart(this.lastTelemetryHistory);
    if (this.lastCallGraph.nodes.length > 0) {
      const prevId = this.selectedCgNodeId;
      this.renderCallGraphSvg(this.lastCallGraph.nodes, this.lastCallGraph.edges);
      if (prevId) {
        const el = document.querySelector(`#secCallGraphSvg .cg-node[data-node-id="${prevId.replace(/\\/g, "\\\\").replace(/"/g, '\\"')}"]`) as SVGGElement | null;
        el?.dispatchEvent(new Event("click"));
      }
    }
  }

  private toggleTheme(): void {
    const current = document.documentElement.dataset.theme === "light" ? "light" : "dark";
    this.applyTheme(current === "light" ? "dark" : "light");
  }

  private async refreshStatusOnce(): Promise<void> {
    try {
      const res = await fetch("/api/status");
      if (res.ok) {
        this.applySnapshot(await res.json());
      }
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

  private bindUI(): void {
    document.querySelectorAll(".tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const tab = (btn as HTMLElement).dataset.tab!;
        document.querySelectorAll(".tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".tab-view").forEach((v) => v.classList.remove("active"));
        btn.classList.add("active");
        $(`view-${tab}`).classList.add("active");
        if (tab === "cfg") {
          requestAnimationFrame(() => this.cfgRenderer.redraw());
        }
      });
    });

    document.querySelectorAll(".side-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const paneId = (btn as HTMLElement).dataset.sidePane!;
        document.querySelectorAll(".side-tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".side-pane").forEach((p) => p.classList.remove("active"));
        btn.classList.add("active");
        $(paneId).classList.add("active");
      });
    });

    document.querySelectorAll(".sub-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const subId = (btn as HTMLElement).dataset.subTab!;
        document.querySelectorAll(".sub-tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".sub-view").forEach((v) => v.classList.remove("active"));
        btn.classList.add("active");
        $(subId).classList.add("active");
      });
    });

    $("btnThemeToggle").addEventListener("click", () => this.toggleTheme());

    const syncRange = (inputId: string, labelId: string) => {
      const inp = $<HTMLInputElement>(inputId);
      const lbl = $(labelId);
      inp.addEventListener("input", () => { lbl.textContent = inp.value; });
    };
    syncRange("cfgScale", "lblScale");
    syncRange("cfgWorkers", "lblWorkers");
    syncRange("cfgMaxRam", "lblMaxRam");
    syncRange("cfgRamArena", "lblRamArena");
    syncRange("cfgFreeFloor", "lblFreeFloor");
    syncRange("cfgTimeout", "lblTimeout");
    syncRange("cfgJsWorkers", "lblJsWorkers");

    $<HTMLSelectElement>("cfgCorpus").addEventListener("change", (e) => {
      const val = (e.target as HTMLSelectElement).value;
      $("customPathWrap").classList.toggle("hidden", val !== "custom_path");
    });

    $("btnStart").addEventListener("click", () => this.startRun());
    $("btnEmergencyStop").addEventListener("click", () => this.emergencyStop());
    $("btnLoadSample").addEventListener("click", () => this.loadSampleCode());
    $("btnAnalyzeSnippet").addEventListener("click", () => this.analyzeSnippet());
    $("btnGenerateTests").addEventListener("click", () => this.generateUnitTests());
    $("btnCopyTests").addEventListener("click", () => this.copyGeneratedTests());
    $("btnProveEquiv").addEventListener("click", () => this.proveEquivalenceUI());
    $("btnKillMutants").addEventListener("click", () => this.killMutantsUI());
    $("btnRefreshBoard").addEventListener("click", () => this.refreshLeaderboard());
    $("btnResetGraph").addEventListener("click", () => this.cfgRenderer.resetLayout());
    $("fnSearch").addEventListener("input", () => this.renderFunctionCatalog());

    $("btnTracePrev").addEventListener("click", () => this.stepTrace(-1));
    $("btnTraceNext").addEventListener("click", () => this.stepTrace(1));
    $("btnTraceReset").addEventListener("click", () => this.setTraceStep(0));
    $("btnRunTraceReplay").addEventListener("click", () => this.runTraceReplayUI());

    $("btnRunGitDiff")?.addEventListener("click", () => this.runGitDiffUI());
    $("btnRefreshMcp")?.addEventListener("click", () => this.refreshMcpInfo());
    $("btnCopyMcpConfig")?.addEventListener("click", () => this.copyMcpConfig());
    $("mcpClientSelect")?.addEventListener("change", () => this.renderMcpConfig());
    $("gitDiffMode")?.addEventListener("change", (e) => {
      const mode = (e.target as HTMLSelectElement).value;
      $("gitRangeWrap")?.classList.toggle("hidden", mode !== "range");
    });

    $("btnUsePlaygroundCode")?.addEventListener("click", () => this.usePlaygroundCodeForPatch());
    $("patchLangSelect")?.addEventListener("change", () => this.onPatchLangChange());
    $("btnRunAutoPatch")?.addEventListener("click", () => this.runAutoPatchUI());
    $("btnApplyPatch")?.addEventListener("click", () => this.applyPatchedCode());
    $("btnCopyPatch")?.addEventListener("click", () => this.copyPatchedCode());
    $("btnRunSecScan")?.addEventListener("click", () => this.runSecurityScanUI());
    $("btnDownloadSarif")?.addEventListener("click", () => this.downloadSarifUI());

    $<HTMLSelectElement>("testFrameworkSelect").addEventListener("change", () => this.renderGeneratedTestsView());
    $<HTMLInputElement>("chkShowDead").addEventListener("change", (e) => {
      this.cfgRenderer.showDead = (e.target as HTMLInputElement).checked;
      this.cfgRenderer.redraw();
    });
    $<HTMLInputElement>("chkShowDom").addEventListener("change", (e) => {
      this.cfgRenderer.showDom = (e.target as HTMLInputElement).checked;
      this.cfgRenderer.redraw();
    });
    $<HTMLInputElement>("chkShowDfg").addEventListener("change", (e) => {
      this.cfgRenderer.showDfg = (e.target as HTMLInputElement).checked;
      this.cfgRenderer.redraw();
    });
  }

  private loadSampleCode(): void {
    const lang = $<HTMLSelectElement>("pgLang").value;
    $<HTMLTextAreaElement>("srcEditor").value = lang === "python" ? SAMPLE_PY : SAMPLE_TS;
  }

  private loadEquivalenceSamples(): void {
    $<HTMLTextAreaElement>("equivOldEditor").value = SAMPLE_EQUIV_OLD_PY;
    $<HTMLTextAreaElement>("equivNewEditor").value = SAMPLE_EQUIV_NEW_PY;
  }

  private loadPatchSample(): void {
    const input = $<HTMLTextAreaElement>("patchSourceInput");
    const sel = $<HTMLSelectElement>("patchLangSelect");
    if (!input || !sel) return;
    input.value = sel.value === "typescript" ? SAMPLE_PATCH_TS : SAMPLE_PATCH_PY;
  }

  private onPatchLangChange(): void {
    const input = $<HTMLTextAreaElement>("patchSourceInput");
    const sel = $<HTMLSelectElement>("patchLangSelect");
    if (!input || !sel) return;
    const val = input.value.trim();
    if (!val || val === SAMPLE_PATCH_PY.trim() || val === SAMPLE_PATCH_TS.trim()) {
      input.value = sel.value === "typescript" ? SAMPLE_PATCH_TS : SAMPLE_PATCH_PY;
    }
  }

  private usePlaygroundCodeForPatch(): void {
    const src = $<HTMLTextAreaElement>("srcEditor");
    const dst = $<HTMLTextAreaElement>("patchSourceInput");
    const pgLang = $<HTMLSelectElement>("pgLang");
    const patchLang = $<HTMLSelectElement>("patchLangSelect");
    if (!src || !dst) return;
    dst.value = src.value;
    if (pgLang && patchLang) {
      patchLang.value = pgLang.value === "typescript" ? "typescript" : "python";
    }
  }

  private connectSSE(): void {
    if (this.sse) this.sse.close();
    this.sse = new EventSource("/api/stream");
    this.sse.onmessage = (ev) => {
      try {
        const data = JSON.parse(ev.data);
        this.applySnapshot(data);
      } catch {
        // Bỏ qua khung SSE lỗi tạm thời
      }
    };
  }

  private startWebWorkers(count: number): void {
    this.stopWebWorkers();
    for (let i = 0; i < count; i++) {
      const w = new Worker("/dist/compute_worker.js");
      w.onmessage = (ev) => {
        const d = ev.data;
        if (d?.type === "stats") {
          const prev = this.jsStats.get(d.workerId)?.satSolved ?? 0;
          this.jsStats.set(d.workerId, {
            id: d.workerId,
            satSolved: prev + d.satSolved,
            clausesPerSec: d.clausesPerSec,
          });
          $("gWebWorkers").textContent = String(this.jsWorkers.length);
        }
      };
      w.postMessage({ type: "start", workerId: i, seed: 424242 });
      this.jsWorkers.push(w);
    }
    $("gWebWorkers").textContent = String(this.jsWorkers.length);
  }

  private stopWebWorkers(): void {
    for (const w of this.jsWorkers) {
      w.postMessage({ type: "stop" });
      w.terminate();
    }
    this.jsWorkers = [];
    this.jsStats.clear();
    $("gWebWorkers").textContent = "0";
  }

  private async startRun(): Promise<void> {
    const payload = {
      mode: $<HTMLSelectElement>("cfgMode").value,
      corpus_source: $<HTMLSelectElement>("cfgCorpus").value,
      custom_path: $<HTMLInputElement>("cfgCustomPath").value,
      intensity: $<HTMLSelectElement>("cfgIntensity").value,
      scale_factor: Number($<HTMLInputElement>("cfgScale").value),
      enable_optimizer: $<HTMLInputElement>("chkOpt").checked,
      enable_abstract_interp: $<HTMLInputElement>("chkAi").checked,
      enable_symbolic: $<HTMLInputElement>("chkSym").checked,
      enable_mutation: $<HTMLInputElement>("chkMut").checked,
      safety: {
        max_workers: Number($<HTMLInputElement>("cfgWorkers").value),
        max_process_ram_mb: Number($<HTMLInputElement>("cfgMaxRam").value),
        ram_arena_mb: Number($<HTMLInputElement>("cfgRamArena").value),
        min_free_system_ram_pct: Number($<HTMLInputElement>("cfgFreeFloor").value),
        max_duration_sec: Number($<HTMLInputElement>("cfgTimeout").value),
        below_normal_priority: true,
      },
    };

    const res = await fetch("/api/run", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    const out = await res.json();
    if (out.ok && $<HTMLInputElement>("chkWebWorkerStress").checked) {
      this.startWebWorkers(Number($<HTMLInputElement>("cfgJsWorkers").value));
    }
  }

  private async emergencyStop(): Promise<void> {
    this.stopWebWorkers();
    await fetch("/api/stop", { method: "POST" });
  }

  private async analyzeSnippet(): Promise<void> {
    const code = $<HTMLTextAreaElement>("srcEditor").value;
    const language = $<HTMLSelectElement>("pgLang").value;
    const kill_mutants = $<HTMLInputElement>("chkAnalyzeKillMutants").checked;
    const res = await fetch("/api/analyze-snippet", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ code, language, kill_mutants }),
    });
    const data = await res.json();
    if (data.functions && data.functions.length > 0) {
      this.inspectFunctionObject(data.functions[0]);
    } else if (data.parse_errors?.length) {
      $("ssaViewer").textContent = "Lỗi phân tích cú pháp:\n" + data.parse_errors.join("\n");
    } else if (data.error) {
      $("ssaViewer").textContent = `Lỗi: ${data.error}`;
    }
  }

  private async generateUnitTests(): Promise<void> {
    const code = $<HTMLTextAreaElement>("srcEditor").value;
    const language = $<HTMLSelectElement>("pgLang").value;
    const framework = $<HTMLSelectElement>("testFrameworkSelect").value;
    const include_mutant_killers = $<HTMLInputElement>("chkAnalyzeKillMutants").checked;

    const res = await fetch("/api/generate-tests", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ code, language, framework, include_mutant_killers }),
    });
    const data = await res.json();
    if (data.functions && data.functions.length > 0) {
      if (!this.activeFnDetail) this.activeFnDetail = {};
      this.activeFnDetail.generated_tests = data.functions[0];
      this.renderGeneratedTestsView();
    } else if (data.error) {
      $("testGenViewer").textContent = `Lỗi sinh unit test: ${data.error}`;
    }
  }

  private renderGeneratedTestsView(): void {
    const fw = $<HTMLSelectElement>("testFrameworkSelect").value;
    const gt = this.activeFnDetail?.generated_tests;
    if (!gt) return;
    $("testGenViewer").textContent = gt[fw] || gt.pytest || "// Chưa có dữ liệu unit test.";
  }

  private async copyGeneratedTests(): Promise<void> {
    const txt = $("testGenViewer").textContent || "";
    try {
      await navigator.clipboard.writeText(txt);
    } catch {
      // Bỏ qua nếu môi trường không hỗ trợ clipboard
    }
  }

  private async proveEquivalenceUI(): Promise<void> {
    const old_code = $<HTMLTextAreaElement>("equivOldEditor").value;
    const new_code = $<HTMLTextAreaElement>("equivNewEditor").value;
    const language = $<HTMLSelectElement>("pgLang").value;
    const box = $("equivResultBox");
    box.textContent = "Đang chạy bộ giải DPLL(T) để kiểm chứng tương đương...";

    const res = await fetch("/api/equivalence", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ old_code, new_code, language }),
    });
    const data = await res.json();
    const lines = [
      `Trạng thái: ${data.status || "ERROR"} (${data.equivalent ? "TƯƠNG ĐƯƠNG" : "KHÔNG TƯƠNG ĐƯƠNG"})`,
      `Kết luận  : ${data.summary || data.error || ""}`,
      `Chi tiết  : ${data.paths_checked ?? 0} cặp đường chạy | ${data.smt_queries ?? 0} truy vấn DPLL(T)`,
    ];
    if (data.counterexample) {
      lines.push(`Phản ví dụ đầu vào: ${JSON.stringify(data.counterexample.inputs)}`);
      lines.push(`Đầu ra Hàm Cũ: ${JSON.stringify(data.counterexample.old_output)}`);
      lines.push(`Đầu ra Hàm Mới: ${JSON.stringify(data.counterexample.new_output)}`);
    }
    box.textContent = lines.join("\n");
  }

  private async killMutantsUI(): Promise<void> {
    const code = $<HTMLTextAreaElement>("srcEditor").value;
    const language = $<HTMLSelectElement>("pgLang").value;
    const summaryBox = $("mutantKillSummary");
    summaryBox.textContent = "Đang dùng DPLL(T) tìm nhân chứng tiêu diệt các đột biến SURVIVED...";

    const res = await fetch("/api/kill-mutants", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ code, language }),
    });
    const data = await res.json();
    if (data.error && !data.mutation) {
      summaryBox.textContent = `Lỗi: ${data.error}`;
      return;
    }

    const lines = [
      `Hàm: ${data.function} | Sống sót ban đầu: ${data.initial_survived} | Đã diệt thêm bằng SMT: ${data.newly_killed} | Còn sống: ${data.remaining_survived} | Điểm mới: ${data.new_score_pct}%`,
    ];
    for (const w of data.kill_witnesses || []) {
      lines.push(`- Đột biến #${w.mutant_id} (${w.operator} dòng ${w.line}): đầu vào ${JSON.stringify(w.witness_inputs)} | Gốc=${JSON.stringify(w.orig_output)} vs Đột biến=${JSON.stringify(w.mut_output)}`);
    }
    summaryBox.textContent = lines.join("\n");

    if (this.activeFnDetail) {
      this.activeFnDetail.mutation = data.mutation;
      if (data.appended_tests) {
        this.activeFnDetail.generated_tests = data.appended_tests;
        this.renderGeneratedTestsView();
      }
      this.renderMutationTable(data.mutation?.records || []);
    }
  }

  private async runTraceReplayUI(): Promise<void> {
    const rawInputs = $<HTMLInputElement>("traceInputsInput").value.trim() || "{}";
    let inputs: Record<string, unknown>;
    try {
      inputs = JSON.parse(rawInputs);
    } catch {
      $("traceStepDetailBox").textContent = "Lỗi: Chuỗi JSON tham số đầu vào không hợp lệ.";
      return;
    }

    const code = $<HTMLTextAreaElement>("srcEditor").value;
    const language = $<HTMLSelectElement>("pgLang").value;
    const res = await fetch("/api/trace-replay", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ code, language, inputs }),
    });
    const data = await res.json();
    if (data.trace_steps) {
      this.loadTraceSteps(data.trace_steps);
    } else if (data.error) {
      $("traceStepDetailBox").textContent = `Lỗi tua vết: ${data.error}`;
    }
  }

  private loadTraceSteps(steps: TraceStep[]): void {
    this.traceSteps = steps || [];
    this.setTraceStep(0);
  }

  private stepTrace(delta: number): void {
    if (!this.traceSteps.length) return;
    const next = Math.max(0, Math.min(this.traceSteps.length - 1, this.traceIndex + delta));
    this.setTraceStep(next);
  }

  private setTraceStep(idx: number): void {
    if (!this.traceSteps.length) {
      this.traceIndex = 0;
      $("traceStepLabel").textContent = "Bước 0/0";
      $("traceStepDetailBox").textContent = "Chưa có dữ liệu tua vết thực thi.";
      this.cfgRenderer.setActiveReplayBlock(null);
      return;
    }
    this.traceIndex = Math.max(0, Math.min(this.traceSteps.length - 1, idx));
    const st = this.traceSteps[this.traceIndex];
    $("traceStepLabel").textContent = `Bước ${this.traceIndex + 1}/${this.traceSteps.length} (B${st.block_id})`;
    this.cfgRenderer.setActiveReplayBlock(st.block_id);
    $("traceStepDetailBox").textContent = [
      `Bước #${st.step} | Khối B${st.block_id} (${st.block_label}) | Dòng ${st.line} | Sự kiện: ${st.event}`,
      `Lệnh SSA  : ${st.instruction}`,
      `Giá trị biến: ${JSON.stringify(st.vars)}`,
      `Khoảng giá trị: ${JSON.stringify(st.intervals)}`,
    ].join("\n");
  }

  private async selectFunction(fnId: number): Promise<void> {
    const res = await fetch(`/api/function/${fnId}`);
    if (!res.ok) return;
    const detail = await res.json();
    this.inspectFunctionObject(detail);
  }

  private inspectFunctionObject(fn: any): void {
    this.activeFnDetail = fn;
    $("cfgFnName").textContent = `${fn.name} (${fn.language})`;
    $("cfgFnMeta").textContent = `Khối: ${fn.blocks} | Độ phức tạp: ${fn.cyclomatic_complexity} | Vòng lặp: ${fn.loop_count} | Diệt đột biến: ${fn.mutation?.score_pct ?? 0}%`;

    this.cfgRenderer.setGraph(fn.cfg_graph || null);
    $<HTMLTextAreaElement>("srcEditor").value = fn.source_code || "";
    $("ssaViewer").textContent = fn.ssa_dump || "";

    const ivLines = Object.entries(fn.intervals || {}).map(([k, v]) => `${k.padEnd(20)} : ${v}`);
    const taintLine = fn.tainted_vars?.length ? `\nBiến SSA nhiễm bẩn: ${fn.tainted_vars.join(", ")}` : "\nBiến SSA nhiễm bẩn: không có";
    const aiLines = (fn.ai_findings || []).map((f: any) => `[${f.severity}] Dòng ${f.line}: ${f.kind} — ${f.message}`);
    $("aiIntervalsBox").textContent = [...ivLines, taintLine, "", ...aiLines].join("\n") || "Không có dữ liệu khoảng giá trị.";

    const cxLines = (fn.counterexamples || []).map(
      (c: any) => `[${c.severity}] ${c.kind} @ Dòng ${c.line} (B${c.block_id})\n  ${c.description}\n  Đầu vào: ${JSON.stringify(c.inputs)}\n  Đường chạy: ${c.path_blocks.map((b: number) => "B" + b).join(" -> ")}`
    );
    $("cxDetailBox").textContent = cxLines.join("\n\n") || "Không phát hiện phản ví dụ lỗi trên các đường chạy đã duyệt.";

    const deadLines = (fn.dead_branches || []).map(
      (d: any) => `[UNSAT] Khối B${d.block_id} -> B${d.target_block_id} (Dòng ${d.line}): ${d.reason}`
    );
    $("deadBranchesBox").textContent = deadLines.join("\n") || "Không phát hiện nhánh code chết UNSAT nào.";

    const firstCxWithTrace = (fn.counterexamples || []).find((c: any) => Array.isArray(c.trace_steps) && c.trace_steps.length > 0);
    if (firstCxWithTrace) {
      $<HTMLInputElement>("traceInputsInput").value = JSON.stringify(firstCxWithTrace.inputs || {});
      this.loadTraceSteps(firstCxWithTrace.trace_steps);
    } else {
      this.loadTraceSteps([]);
    }

    if (fn.generated_tests) {
      this.renderGeneratedTestsView();
    }
    this.renderMutationTable(fn.mutation?.records || []);
  }

  private renderMutationTable(records: any[]): void {
    const statusMap: Record<string, string> = {
      KILLED: "KILLED",
      SURVIVED: "SURVIVED",
      TIMEOUT: "TIMEOUT",
    };
    const tbody = $<HTMLTableSectionElement>("mutationTable").querySelector("tbody")!;
    tbody.innerHTML = "";
    for (const r of records) {
      const stLabel = statusMap[r.status] || r.status;
      const tr = document.createElement("tr");
      tr.innerHTML = `
        <td>#${r.mutant_id}</td>
        <td><code>${r.operator}</code></td>
        <td>B${r.block_id} / D${r.line}</td>
        <td><code>${this.escapeHtml(r.original)}</code></td>
        <td><code>${this.escapeHtml(r.mutated)}</code></td>
        <td class="st-${r.status}">${stLabel}${r.killed_by_smt ? " (SMT)" : ""}</td>
        <td>${r.steps_executed}</td>
      `;
      tbody.appendChild(tr);
    }
  }

  private applySnapshot(snap: any): void {
    const m = snap.machine || {};
    $("machineBanner").textContent = `${m.cpu_model || "CPU"} | ${m.logical_cores || "?"} luồng xử lý | ${m.total_ram_gb || "?"} GB RAM | ${m.hostname || ""}`;

    const hw = snap.hardware || {};
    $("gCpu").textContent = `${Number(hw.cpu_load_pct || 0).toFixed(1)}%`;
    $("gFreeRam").textContent = `${Number(hw.free_ram_pct || 0).toFixed(1)}% (${Math.round(hw.avail_ram_mb || 0)} MB)`;
    $("gProcRam").textContent = `${Math.round(hw.process_ram_mb || 0)} MB`;

    const badge = $("stateBadge");
    const st = String(snap.state || "IDLE");
    badge.textContent = st;
    badge.className = `status-pill state-${st.toLowerCase()}`;

    if (st !== "RUNNING" && this.jsWorkers.length > 0) {
      this.stopWebWorkers();
      this.refreshLeaderboard();
    }
    if (st === "COMPLETED" && snap.last_run_id) {
      this.refreshLeaderboard();
    }

    const banner = $("safetyBanner");
    if (snap.stop_reason && (st === "SAFETY_TRIPPED" || st === "STOPPED")) {
      banner.textContent = `CẦU CHÌ BẢO VỆ / ĐÃ DỪNG: ${snap.stop_reason}`;
      banner.classList.remove("hidden");
    } else {
      banner.classList.add("hidden");
    }

    const sc = snap.scores || {};
    const tot = snap.totals || {};
    $("scComposite").textContent = String(sc.composite_score ?? 0);
    $("scSsa").textContent = String(sc.ssa_cfg_score ?? 0);
    $("scSmt").textContent = String(sc.smt_symbolic_score ?? 0);
    $("scMut").textContent = String(sc.mutation_score ?? 0);
    $("totInsts").textContent = String(tot.ssa_instructions ?? 0);
    $("totSmt").textContent = String(tot.smt_queries ?? 0);
    $("totMut").textContent = String(tot.mutants_evaluated ?? 0);
    $("totVmSteps").textContent = String(tot.vm_steps ?? 0);
    $("totCx").textContent = String(tot.counterexamples ?? 0);
    $("totAi").textContent = String(tot.ai_findings ?? 0);

    const pct = snap.progress?.pct ?? 0;
    $("progressFill").style.width = `${pct}%`;
    $("runProgressText").textContent = `${snap.progress?.completed_units ?? 0}/${snap.progress?.total_units ?? 0} đơn vị (${snap.duration_sec ?? 0} giây)`;

    this.lastTelemetryHistory = snap.telemetry_history || [];
    this.drawTelemetryChart(this.lastTelemetryHistory);
    this.renderWorkers(snap.workers || []);
    this.renderFindings(snap.findings || []);

    if (Array.isArray(snap.functions) && snap.functions.length !== this.catalog.length) {
      this.catalog = snap.functions;
      this.renderFunctionCatalog();
      if (!this.activeFnDetail && this.catalog.length > 0) {
        this.selectFunction(this.catalog[0].id);
      }
    }
  }

  private renderWorkers(pyWorkers: any[]): void {
    const grid = $("workerGrid");
    const cards: string[] = [];
    for (const w of pyWorkers) {
      cards.push(`
        <div class="worker-card">
          <div><strong>PY PID ${w.pid}</strong></div>
          <div>Đơn vị: ${w.units} | Hàm: ${w.functions}</div>
          <div>SMT: ${w.smt_queries} | Đột biến: ${w.mutants}</div>
          <div>Thời gian: ${w.busy_sec} giây</div>
        </div>
      `);
    }
    this.jsStats.forEach((jw) => {
      cards.push(`
        <div class="worker-card js-worker">
          <div><strong>LUỒNG JS #${jw.id}</strong></div>
          <div>3-SAT đã giải: ${jw.satSolved}</div>
          <div>Tốc độ: ${jw.clausesPerSec} mệnh đề/s</div>
        </div>
      `);
    });
    grid.innerHTML = cards.join("") || '<div class="empty-msg">Các luồng đang rảnh. Khi chạy sẽ tự khóa ở mức ưu tiên thấp.</div>';
  }

  private renderFindings(findings: any[]): void {
    const box = $("findingsFeed");
    if (!findings.length) {
      box.innerHTML = '<div class="empty-msg">Chưa ghi nhận phát hiện lỗi nào.</div>';
      return;
    }
    const sevLabels: Record<string, string> = {
      CRITICAL: "CRITICAL",
      HIGH: "HIGH",
      MEDIUM: "MEDIUM",
      LOW: "LOW",
    };
    box.innerHTML = findings.slice(0, 30).map((f) => {
      const sev = sevLabels[f.severity] || f.severity || "INFO";
      return `
      <div class="finding-row sev-${this.escapeHtml(sev)}">
        <span class="sev-tag">${this.escapeHtml(sev)}</span>
        <div>
          <strong>${this.escapeHtml(f.kind)}</strong> trong <code>${this.escapeHtml(f.function)}</code> (Dòng ${f.line}) —
          ${this.escapeHtml(f.message)}
        </div>
      </div>
    `;
    }).join("");
  }

  private renderFunctionCatalog(): void {
    const q = $<HTMLInputElement>("fnSearch").value.toLowerCase();
    const list = $("fnList");
    const filtered = this.catalog.filter((f) => f.name.toLowerCase().includes(q));
    $("fnCount").textContent = String(this.catalog.length);
    if (!filtered.length) {
      list.innerHTML = '<div class="empty-msg">Không tìm thấy hàm nào phù hợp.</div>';
      return;
    }
    list.innerHTML = "";
    for (const f of filtered.slice(0, 80)) {
      const div = document.createElement("div");
      div.className = `fn-item ${this.activeFnDetail?.id === f.id ? "active" : ""}`;
      div.innerHTML = `
        <div class="fn-name">${this.escapeHtml(f.name)}</div>
        <div class="fn-meta">${f.language} | Khối:${f.blocks} CC:${f.cyclomatic_complexity} | Lỗi:${f.counterexamples} | Diệt:${f.mutation_score_pct}%</div>
      `;
      div.addEventListener("click", () => this.selectFunction(f.id));
      list.appendChild(div);
    }
  }

  private drawTelemetryChart(hist: any[]): void {
    const canvas = $<HTMLCanvasElement>("telemetryCanvas");
    const ctx = canvas.getContext("2d")!;
    const pal = getCanvasPalette();
    const w = canvas.width;
    const h = canvas.height;
    ctx.clearRect(0, 0, w, h);

    ctx.strokeStyle = pal.grid;
    ctx.lineWidth = 1;
    for (let i = 1; i < 4; i++) {
      const y = (h / 4) * i;
      ctx.beginPath();
      ctx.moveTo(0, y);
      ctx.lineTo(w, y);
      ctx.stroke();
    }
    for (let i = 1; i < 6; i++) {
      const x = (w / 6) * i;
      ctx.beginPath();
      ctx.moveTo(x, 0);
      ctx.lineTo(x, h);
      ctx.stroke();
    }

    ctx.fillStyle = pal.axisLabel;
    ctx.font = "10px Consolas, monospace";
    ctx.fillText("100%", 6, 14);
    ctx.fillText("50%", 6, h / 2 - 4);
    ctx.fillText("0%", 6, h - 6);

    if (hist.length < 2) return;

    const plotLine = (vals: number[], maxVal: number, color: string) => {
      ctx.strokeStyle = color;
      ctx.lineWidth = 2;
      ctx.beginPath();
      vals.forEach((v, idx) => {
        const x = (idx / (vals.length - 1)) * (w - 16) + 8;
        const norm = Math.min(1, Math.max(0, v / maxVal));
        const y = h - 10 - norm * (h - 20);
        if (idx === 0) ctx.moveTo(x, y);
        else ctx.lineTo(x, y);
      });
      ctx.stroke();
    };

    const maxRate = Math.max(100, ...hist.map((p) => Math.max(p.smt_per_sec || 0, p.mutants_per_sec || 0)));
    plotLine(hist.map((p) => p.cpu_pct || 0), 100, pal.cpu);
    plotLine(hist.map((p) => p.free_ram_pct || 0), 100, pal.ram);
    plotLine(hist.map((p) => p.smt_per_sec || 0), maxRate, pal.smt);
    plotLine(hist.map((p) => p.mutants_per_sec || 0), maxRate, pal.mut);
  }

  private async refreshLeaderboard(): Promise<void> {
    const res = await fetch("/api/leaderboard");
    if (!res.ok) return;
    const data = await res.json();
    const tbody = $<HTMLTableSectionElement>("leaderboardTable").querySelector("tbody")!;
    tbody.innerHTML = "";
    (data.runs || []).forEach((r: any, idx: number) => {
      const tr = document.createElement("tr");
      tr.innerHTML = `
        <td>#${idx + 1}</td>
        <td><strong>${this.escapeHtml(r.hostname)}</strong><br/><small>${this.escapeHtml(r.cpu_model)}</small></td>
        <td>${r.logical_cores} luồng / ${r.total_ram_gb}GB</td>
        <td>${this.escapeHtml(r.mode)} (${this.escapeHtml(r.corpus_source)})</td>
        <td><strong>${r.composite_score}</strong></td>
        <td>${r.ssa_cfg_score}</td>
        <td>${r.smt_symbolic_score}</td>
        <td>${r.mutation_score}</td>
        <td>${r.duration_sec} giây</td>
      `;
      tbody.appendChild(tr);
    });
  }

  private async refreshMcpInfo(): Promise<void> {
    try {
      const res = await fetch("/api/mcp-info");
      if (!res.ok) return;
      this.mcpInfo = await res.json();
      const ep = $("mcpEndpointBadge");
      const cnt = $("mcpCallCountBadge");
      if (ep) ep.textContent = `HTTP: ${this.mcpInfo.http_endpoint || "/mcp"}`;
      if (cnt) cnt.textContent = `${this.mcpInfo.total_calls ?? 0} lượt gọi`;
      this.renderMcpConfig();
      const logBox = $("mcpLogBox");
      if (logBox) {
        const calls = this.mcpInfo.recent_calls || [];
        if (!calls.length) {
          logBox.textContent = "Chưa có lượt gọi công cụ MCP nào qua HTTP hoặc Stdio trong phiên này.";
        } else {
          logBox.textContent = calls
            .map(
              (c: any) =>
                `[${c.timestamp}] (${c.transport}) ${c.tool} — ${c.ok ? "THÀNH CÔNG" : "LỖI"} (${c.duration_ms}ms)\n  ${c.summary}`
            )
            .join("\n\n");
        }
      }
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

  private renderMcpConfig(): void {
    const viewer = $("mcpConfigViewer");
    const sel = $<HTMLSelectElement>("mcpClientSelect");
    if (!viewer || !sel || !this.mcpInfo?.configs) return;
    const key = sel.value || "antigravity";
    const entry = this.mcpInfo.configs[key] || this.mcpInfo.configs.antigravity;
    if (entry) {
      viewer.textContent = `# ${entry.title}\n${entry.snippet}`;
    }
  }

  private async copyMcpConfig(): Promise<void> {
    const viewer = $("mcpConfigViewer");
    const btn = $("btnCopyMcpConfig");
    if (!viewer) return;
    const text = viewer.textContent || "";
    try {
      await navigator.clipboard.writeText(text);
      if (btn) {
        btn.textContent = "Đã sao chép";
        setTimeout(() => { btn.textContent = "Sao chép cấu hình"; }, 1400);
      }
    } catch {
      if (btn) btn.textContent = "Không sao chép được";
    }
  }

  private async runGitDiffUI(): Promise<void> {
    const box = $("gitDiffResultBox");
    if (!box) return;
    box.textContent = "Đang quét thay đổi Git và chạy bộ giải DPLL(T)...";
    const payload = {
      repo_path: ($<HTMLInputElement>("gitRepoInput")?.value || ".").trim(),
      mode: $<HTMLSelectElement>("gitDiffMode")?.value || "working",
      base_ref: ($<HTMLInputElement>("gitBaseRef")?.value || "HEAD~1").trim(),
      head_ref: ($<HTMLInputElement>("gitHeadRef")?.value || "HEAD").trim(),
      strict: Boolean($<HTMLInputElement>("chkGitStrict")?.checked),
    };
    try {
      const res = await fetch("/api/git-diff", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });
      const data = await res.json();
      if (!data.ok) {
        box.textContent = `Lỗi kiểm chứng Git: ${data.error || data.summary || "Không thể đọc kho Git."}`;
        return;
      }
      const lines = [
        `Kết luận: ${data.summary}`,
        `Phạm vi : ${data.diff_spec} | Kho: ${data.repo_path}`,
        "",
      ];
      for (const w of data.warnings || []) {
        lines.push(`[Cảnh báo] ${w}`);
      }
      for (const f of data.functions || []) {
        lines.push(
          `• ${f.file} :: ${f.function} [${f.semantic_status}] — lỗi: ${(f.critical_bugs || []).length}, nhánh chết: ${(f.dead_branches || []).length}`
        );
        if (f.counterexample) {
          lines.push(`    Phản ví dụ lệch: ${JSON.stringify(f.counterexample)}`);
        }
        for (const b of (f.critical_bugs || []).slice(0, 3)) {
          lines.push(`    [${b.kind}] Dòng ${b.line}: ${b.description} | Đầu vào: ${JSON.stringify(b.inputs)}`);
        }
      }
      if (!(data.functions || []).length) {
        lines.push("Không có hàm Python hoặc TypeScript nào thay đổi trong phạm vi đã chọn.");
      }
      box.textContent = lines.join("\n");
    } catch (err) {
      box.textContent = `Lỗi kết nối khi quét Git Diff: ${String(err)}`;
    }
  }

  private setPatchBadge(text: string, variant: "" | "status-ok" | "status-clean" | "status-fail"): void {
    const badge = $("patchProofBadge");
    if (!badge) return;
    badge.textContent = text;
    badge.className = variant ? `badge shield-badge ${variant}` : "badge shield-badge";
  }

  private renderPatchDiff(diffText: string): void {
    const viewer = $("patchDiffViewer");
    if (!viewer) return;
    if (!diffText || !diffText.trim()) {
      viewer.textContent = "// Không có khác biệt mã nguồn (bản vá trống hoặc hàm đã sạch lỗi).";
      return;
    }
    const html = diffText.split("\n").map((line) => {
      let cls = "diff-ctx";
      if (line.startsWith("+++") || line.startsWith("---")) cls = "diff-meta";
      else if (line.startsWith("@@")) cls = "diff-hunk";
      else if (line.startsWith("+")) cls = "diff-add";
      else if (line.startsWith("-")) cls = "diff-del";
      return `<span class="diff-line ${cls}">${this.escapeHtml(line) || " "}</span>`;
    }).join("");
    viewer.innerHTML = html;
  }

  private async runAutoPatchUI(): Promise<void> {
    const code = $<HTMLTextAreaElement>("patchSourceInput")?.value || "";
    const language = $<HTMLSelectElement>("patchLangSelect")?.value || "python";
    const summaryBox = $("patchSummaryBox");
    const btnRun = $<HTMLButtonElement>("btnRunAutoPatch");
    const btnApply = $<HTMLButtonElement>("btnApplyPatch");
    const btnCopy = $<HTMLButtonElement>("btnCopyPatch");
    if (!summaryBox) return;

    this.lastPatchedCode = "";
    this.lastPatchLang = language;
    if (btnApply) btnApply.disabled = true;
    if (btnCopy) btnCopy.disabled = true;
    if (btnRun) btnRun.disabled = true;
    this.setPatchBadge("Đang tổng hợp...", "");
    summaryBox.textContent = "Đang chạy vòng lặp CEGIS và kiểm chứng lại bằng DPLL(T)...";

    try {
      const res = await fetch("/api/auto-patch", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ code, language }),
      });
      const data = await res.json();
      const status = String(data.status || (res.ok ? "ERROR" : "ERROR"));
      const origBugs = Array.isArray(data.original_bugs) ? data.original_bugs : [];
      const best: BestPatchData | null = data.best_patch || null;
      const cert: PatchProofCertificate = best?.proof_certificate || {};

      if (!res.ok || status === "ERROR") {
        this.setPatchBadge("ERROR", "status-fail");
        const errMsg = data.summary || data.error || (data.parse_errors || []).join("\n") || "Không thể tổng hợp bản vá.";
        summaryBox.textContent = `Lỗi tự vá CEGIS: ${errMsg}`;
        this.renderPatchDiff("");
        return;
      }

      if (status === "ALREADY_CLEAN") {
        this.setPatchBadge("ALREADY_CLEAN", "status-clean");
        summaryBox.textContent = [
          `Trạng thái: ALREADY_CLEAN`,
          `Kết luận  : ${data.summary || "Hàm không có lỗi trọng yếu cần vá."}`,
          `Lỗi trước : 0 | Vòng CEGIS: ${data.cegis_iterations ?? 0} | Ứng viên: ${data.candidates_tested ?? 0}`,
        ].join("\n");
        this.renderPatchDiff("");
        return;
      }

      if (status === "PATCHED_VERIFIED" && best) {
        this.setPatchBadge("PATCHED_VERIFIED", "status-ok");
        const before = cert.target_bugs_before ?? origBugs.length;
        const after = cert.target_bugs_after ?? 0;
        const preserved = cert.safe_paths_preserved ?? 0;
        const checked = cert.safe_paths_checked ?? 0;
        const smt = cert.smt_queries ?? 0;
        const lines = [
          `Trạng thái : PATCHED_VERIFIED (${best.strategy || "guard_fix"})`,
          `Kết luận   : ${data.summary || best.title || "Đã kiểm chứng bản vá loại bỏ lỗi."}`,
          `Lỗi        : ${before} → ${after} | Bảo toàn ca an toàn: ${preserved}/${checked}`,
          `Vòng CEGIS : ${data.cegis_iterations ?? 0} | Ứng viên thử: ${data.candidates_tested ?? 0} | Truy vấn SMT: ${smt}`,
        ];
        if (origBugs.length > 0) {
          lines.push("Lỗi ban đầu: " + origBugs.map((b: any) => `${b.kind}@D${b.line}`).join(", "));
        }
        summaryBox.textContent = lines.join("\n");
        this.renderPatchDiff(best.unified_diff || "");
        if (best.patched_code) {
          this.lastPatchedCode = String(best.patched_code);
          if (btnApply) btnApply.disabled = false;
          if (btnCopy) btnCopy.disabled = false;
        }
        return;
      }

      this.setPatchBadge(status, "status-fail");
      summaryBox.textContent = [
        `Trạng thái : ${status}`,
        `Kết luận   : ${data.summary || "Chưa tìm được bản vá được kiểm chứng."}`,
        `Lỗi trước  : ${origBugs.length} | Vòng CEGIS: ${data.cegis_iterations ?? 0} | Ứng viên: ${data.candidates_tested ?? 0}`,
      ].join("\n");
      this.renderPatchDiff(best?.unified_diff || "");
    } catch (err) {
      this.setPatchBadge("ERROR", "status-fail");
      summaryBox.textContent = `Lỗi kết nối khi gọi /api/auto-patch: ${String(err)}`;
      this.renderPatchDiff("");
    } finally {
      if (btnRun) btnRun.disabled = false;
    }
  }

  private applyPatchedCode(): void {
    if (!this.lastPatchedCode) return;
    const editor = $<HTMLTextAreaElement>("srcEditor");
    const pgLang = $<HTMLSelectElement>("pgLang");
    const btn = $("btnApplyPatch");
    if (editor) editor.value = this.lastPatchedCode;
    if (pgLang) pgLang.value = this.lastPatchLang === "typescript" ? "typescript" : "python";
    if (btn) {
      const oldTxt = btn.textContent || "Áp dụng vào trình soạn thảo";
      btn.textContent = "Đã áp dụng";
      setTimeout(() => { btn.textContent = oldTxt; }, 1400);
    }
  }

  private async copyPatchedCode(): Promise<void> {
    if (!this.lastPatchedCode) return;
    const btn = $("btnCopyPatch");
    try {
      await navigator.clipboard.writeText(this.lastPatchedCode);
      if (btn) {
        const oldTxt = btn.textContent || "Sao chép mã đã vá";
        btn.textContent = "Đã sao chép";
        setTimeout(() => { btn.textContent = oldTxt; }, 1400);
      }
    } catch {
      if (btn) btn.textContent = "Không sao chép được";
    }
  }

  private async runSecurityScanUI(): Promise<void> {
    const target_path = ($<HTMLInputElement>("secTargetInput")?.value || ".").trim() || ".";
    const rawMax = Number($<HTMLInputElement>("secMaxFiles")?.value || 60);
    const max_files = Math.max(10, Math.min(200, Number.isFinite(rawMax) ? Math.round(rawMax) : 60));
    const include_tests = Boolean($<HTMLInputElement>("chkSecIncludeTests")?.checked);
    const statusBadge = $("secScanStatusBadge");
    const nodeDetail = $("secNodeDetail");
    const btn = $<HTMLButtonElement>("btnRunSecScan");

    if (btn) btn.disabled = true;
    if (statusBadge) statusBadge.textContent = "Đang quét...";
    if (nodeDetail) nodeDetail.textContent = `Đang quét chuỗi Taint liên hàm tại "${target_path}"...`;

    try {
      const res = await fetch("/api/security-scan", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ target_path, max_files, include_tests }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (statusBadge) statusBadge.textContent = "Lỗi quét";
        if (nodeDetail) nodeDetail.textContent = `Lỗi quét bảo mật: ${data.error || data.summary || "Không thể đọc mục tiêu."}`;
        return;
      }

      const st = data.stats || {};
      const elNodes = $("secStatNodes");
      const elEdges = $("secStatEdges");
      const elMulti = $("secStatMultiHop");
      const elCrit = $("secStatCritical");
      if (elNodes) elNodes.textContent = String(st.nodes ?? 0);
      if (elEdges) elEdges.textContent = String(st.edges ?? 0);
      if (elMulti) {
        const mv = Number(st.multi_hop_flows ?? 0);
        elMulti.textContent = String(mv);
        elMulti.className = mv > 0 ? "kpi-val kpi-blue" : "kpi-val";
      }
      if (elCrit) {
        const cv = Number(st.critical_findings ?? 0);
        elCrit.textContent = String(cv);
        elCrit.className = cv > 0 ? "kpi-val kpi-accent" : "kpi-val";
      }

      if (statusBadge) {
        statusBadge.textContent = `${data.files_scanned ?? 0} tệp | ${st.total_findings ?? (data.findings || []).length} cảnh báo`;
      }

      const cg = data.call_graph || { nodes: [], edges: [] };
      this.selectedCgNodeId = null;
      this.lastCallGraph = {
        nodes: Array.isArray(cg.nodes) ? cg.nodes : [],
        edges: Array.isArray(cg.edges) ? cg.edges : [],
      };
      this.renderCallGraphSvg(this.lastCallGraph.nodes, this.lastCallGraph.edges);
      this.renderSecFindingsTable(Array.isArray(data.findings) ? data.findings : []);

      if (nodeDetail) {
        nodeDetail.textContent = data.summary || "Hoàn tất quét. Nhấp vào một nút hàm trên đồ thị để xem chi tiết.";
      }
    } catch (err) {
      if (statusBadge) statusBadge.textContent = "Lỗi kết nối";
      if (nodeDetail) nodeDetail.textContent = `Lỗi kết nối khi gọi /api/security-scan: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

  private async downloadSarifUI(): Promise<void> {
    const target_path = ($<HTMLInputElement>("secTargetInput")?.value || ".").trim() || ".";
    const rawMax = Number($<HTMLInputElement>("secMaxFiles")?.value || 60);
    const max_files = Math.max(10, Math.min(200, Number.isFinite(rawMax) ? Math.round(rawMax) : 60));
    const include_tests = Boolean($<HTMLInputElement>("chkSecIncludeTests")?.checked);
    const statusBadge = $("secScanStatusBadge");
    const nodeDetail = $("secNodeDetail");
    const btn = $<HTMLButtonElement>("btnDownloadSarif");

    if (btn) btn.disabled = true;
    try {
      const res = await fetch("/api/security-scan/sarif", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ target_path, max_files, include_tests }),
      });
      if (!res.ok) {
        const msg = await res.text();
        if (nodeDetail) nodeDetail.textContent = `Không thể xuất SARIF 2.1.0 (${res.status}): ${msg.slice(0, 200)}`;
        return;
      }
      const blob = await res.blob();
      const url = URL.createObjectURL(blob);
      const a = document.createElement("a");
      a.href = url;
      a.download = "hyperion-report.sarif.json";
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
      if (statusBadge) statusBadge.textContent = "Đã tải SARIF 2.1.0";
    } catch (err) {
      if (nodeDetail) nodeDetail.textContent = `Lỗi kết nối khi tải SARIF 2.1.0: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

  private renderCallGraphSvg(nodes: CallGraphNodeData[], edges: CallGraphEdgeData[]): void {
    const svg = document.getElementById("secCallGraphSvg") as SVGSVGElement | null;
    if (!svg) return;
    const ns = "http://www.w3.org/2000/svg";
    while (svg.firstChild) svg.removeChild(svg.firstChild);

    if (!nodes.length) {
      svg.setAttribute("viewBox", "0 0 820 220");
      svg.setAttribute("preserveAspectRatio", "xMidYMid meet");
      svg.style.width = "100%";
      svg.style.height = "auto";
      const t = document.createElementNS(ns, "text");
      t.setAttribute("x", "410");
      t.setAttribute("y", "110");
      t.setAttribute("text-anchor", "middle");
      t.setAttribute("dominant-baseline", "middle");
      t.setAttribute("class", "cg-empty-text");
      t.textContent = "Không có nút hàm nào trong đồ thị kết quả.";
      svg.appendChild(t);
      return;
    }

    // Giới hạn số nút hiển thị để SVG luôn phản hồi mượt (ưu tiên nút nguồn, đích và nút có lỗi)
    const maxRender = 42;
    const sorted = [...nodes].sort((a, b) => {
      const score = (n: CallGraphNodeData) =>
        (n.has_sink ? 4 : 0) + (n.is_source ? 3 : 0) + ((n.bug_count || 0) > 0 ? 3 : 0) +
        (n.is_sanitizer ? 2 : 0) + ((n.tainted_params || []).length > 0 ? 2 : 0) + (n.tainted_return ? 1 : 0);
      return score(b) - score(a);
    });
    const visibleNodes = sorted.slice(0, maxRender);
    const idSet = new Set(visibleNodes.map((n) => String(n.id)));
    const visibleEdges = edges.filter((e) => idSet.has(String(e.from)) && idSet.has(String(e.to)));

    // Phân tầng 3 cột: Nguồn (0) -> Trung gian / Khử bẩn (1) -> Đích / Sink (2)
    const cols: CallGraphNodeData[][] = [[], [], []];
    for (const n of visibleNodes) {
      if (n.has_sink && !n.is_source) {
        cols[2].push(n);
      } else if (n.is_source) {
        cols[0].push(n);
      } else if (n.is_sanitizer) {
        cols[1].push(n);
      } else if ((n.bug_count || 0) > 0 && !visibleEdges.some((e) => String(e.from) === String(n.id))) {
        cols[2].push(n);
      } else {
        cols[1].push(n);
      }
    }

    // Nếu thiếu cột 0 hoặc 2, giữ khoảng cách đều dựa trên các cột có phần tử và căn giữa
    const activeColIndices = [0, 1, 2].filter((idx) => cols[idx].length > 0);
    const colTitles = ["Nguồn", "Trung gian / Khử bẩn", "Đích / Sink"];
    const nodeW = 184;
    const nodeH = 48;
    const colGap = 96;
    const rowGap = 14;
    const padX = 48;
    const padTop = 38;
    const padBot = 24;

    const maxRows = Math.max(1, ...cols.map((c) => c.length));
    const contentW = activeColIndices.length * nodeW + Math.max(0, activeColIndices.length - 1) * colGap;
    const width = Math.max(820, padX * 2 + contentW);
    const startX = (width - contentW) / 2;
    const height = Math.max(220, padTop + padBot + maxRows * nodeH + Math.max(0, maxRows - 1) * rowGap);

    svg.setAttribute("viewBox", `0 0 ${width} ${height}`);
    svg.setAttribute("preserveAspectRatio", "xMidYMid meet");
    svg.style.width = "100%";
    svg.style.height = "auto";
    svg.style.minWidth = "100%";

    const defs = document.createElementNS(ns, "defs");
    const makeMarker = (id: string, color: string) => {
      const m = document.createElementNS(ns, "marker");
      m.setAttribute("id", id);
      m.setAttribute("viewBox", "0 0 10 10");
      m.setAttribute("refX", "9");
      m.setAttribute("refY", "5");
      m.setAttribute("markerWidth", "6");
      m.setAttribute("markerHeight", "6");
      m.setAttribute("orient", "auto-start-reverse");
      const p = document.createElementNS(ns, "path");
      p.setAttribute("d", "M 0 1 L 10 5 L 0 9 z");
      p.setAttribute("fill", color);
      m.appendChild(p);
      return m;
    };
    const isLight = document.documentElement.dataset.theme === "light";
    defs.appendChild(makeMarker("cgArrowNormal", isLight ? "#4e7ca8" : "#6a9bcc"));
    defs.appendChild(makeMarker("cgArrowTaint", isLight ? "#c96442" : "#d97757"));
    svg.appendChild(defs);

    const pos = new Map<string, { x: number; y: number; col: number }>();
    activeColIndices.forEach((colIdx, visualIdx) => {
      const group = cols[colIdx];
      const cx = startX + visualIdx * (nodeW + colGap);
      const lbl = document.createElementNS(ns, "text");
      lbl.setAttribute("x", String(cx + nodeW / 2));
      lbl.setAttribute("y", "20");
      lbl.setAttribute("text-anchor", "middle");
      lbl.setAttribute("class", "cg-layer-label");
      lbl.textContent = colTitles[colIdx];
      svg.appendChild(lbl);

      const groupH = group.length * nodeH + Math.max(0, group.length - 1) * rowGap;
      const startY = padTop + Math.max(0, (height - padTop - padBot - groupH) / 2);
      group.forEach((n, rowIdx) => {
        pos.set(String(n.id), { x: cx, y: startY + rowIdx * (nodeH + rowGap), col: visualIdx });
      });
    });

    const edgeEls: { el: SVGPathElement; from: string; to: string }[] = [];
    const edgeLayer = document.createElementNS(ns, "g");
    for (const e of visibleEdges) {
      const fid = String(e.from);
      const tid = String(e.to);
      const s = pos.get(fid);
      const t = pos.get(tid);
      if (!s || !t) continue;
      const path = document.createElementNS(ns, "path");
      let d = "";
      if (fid === tid) {
        const sx = s.x + nodeW * 0.72;
        const sy = s.y;
        d = `M ${sx} ${sy} C ${sx + 26} ${sy - 26}, ${sx - 26} ${sy - 26}, ${sx - 18} ${sy}`;
      } else if (t.col > s.col) {
        const x1 = s.x + nodeW;
        const y1 = s.y + nodeH / 2;
        const x2 = t.x;
        const y2 = t.y + nodeH / 2;
        const mx = (x1 + x2) / 2;
        d = `M ${x1} ${y1} C ${mx} ${y1}, ${mx} ${y2}, ${x2} ${y2}`;
      } else if (t.col < s.col) {
        const x1 = s.x;
        const y1 = s.y + nodeH / 2;
        const x2 = t.x + nodeW;
        const y2 = t.y + nodeH / 2;
        const mx = (x1 + x2) / 2;
        d = `M ${x1} ${y1} C ${mx} ${y1 - 24}, ${mx} ${y2 - 24}, ${x2} ${y2}`;
      } else {
        const side = s.col === activeColIndices.length - 1 ? 1 : -1;
        const x1 = side > 0 ? s.x + nodeW : s.x;
        const y1 = s.y + nodeH / 2;
        const x2 = side > 0 ? t.x + nodeW : t.x;
        const y2 = t.y + nodeH / 2;
        const bow = x1 + side * 24;
        d = `M ${x1} ${y1} C ${bow} ${y1}, ${bow} ${y2}, ${x2} ${y2}`;
      }
      path.setAttribute("d", d);
      path.setAttribute("class", e.tainted ? "cg-edge cg-edge-tainted" : "cg-edge");
      path.setAttribute("marker-end", e.tainted ? "url(#cgArrowTaint)" : "url(#cgArrowNormal)");
      edgeLayer.appendChild(path);
      edgeEls.push({ el: path, from: fid, to: tid });
    }
    svg.appendChild(edgeLayer);

    const nodeEls = new Map<string, SVGGElement>();
    const nodeLayer = document.createElementNS(ns, "g");
    const selectNode = (node: CallGraphNodeData) => {
      const nid = String(node.id);
      this.selectedCgNodeId = nid;
      nodeEls.forEach((el, k) => el.classList.toggle("cg-selected", k === nid));
      for (const ee of edgeEls) {
        const hit = ee.from === nid || ee.to === nid;
        ee.el.classList.toggle("cg-edge-focus", hit);
        ee.el.classList.toggle("cg-edge-dim", !hit);
      }
      this.renderSelectedCallGraphNode(node, visibleEdges);
    };

    for (const n of visibleNodes) {
      const nid = String(n.id);
      const p = pos.get(nid);
      if (!p) continue;
      const g = document.createElementNS(ns, "g");
      const roleClasses = ["cg-node"];
      if (n.has_sink) roleClasses.push("cg-is-sink");
      else if (n.is_sanitizer) roleClasses.push("cg-is-sanitizer");
      else if (n.is_source) roleClasses.push("cg-is-source");
      g.setAttribute("class", roleClasses.join(" "));
      g.setAttribute("tabindex", "0");
      g.setAttribute("role", "button");
      g.setAttribute("data-node-id", nid);

      const rect = document.createElementNS(ns, "rect");
      rect.setAttribute("x", String(p.x));
      rect.setAttribute("y", String(p.y));
      rect.setAttribute("width", String(nodeW));
      rect.setAttribute("height", String(nodeH));
      rect.setAttribute("rx", "6");
      rect.setAttribute("class", "cg-box");
      g.appendChild(rect);

      const titleText = document.createElementNS(ns, "text");
      titleText.setAttribute("x", String(p.x + 10));
      titleText.setAttribute("y", String(p.y + 19));
      titleText.setAttribute("class", "cg-node-title");
      const shortName = String(n.name || "?").length > 22 ? String(n.name).slice(0, 21) + "…" : String(n.name || "?");
      titleText.textContent = shortName;
      g.appendChild(titleText);

      const subText = document.createElementNS(ns, "text");
      subText.setAttribute("x", String(p.x + 10));
      subText.setAttribute("y", String(p.y + 36));
      subText.setAttribute("class", "cg-node-sub");
      const fileBase = String(n.file || "").split(/[\\/]/).pop() || "";
      const subLabel = `${fileBase}${n.line ? ":" + n.line : ""}`;
      subText.textContent = subLabel.length > 26 ? subLabel.slice(0, 25) + "…" : subLabel;
      g.appendChild(subText);

      const bugCount = Number(n.bug_count || 0);
      if (bugCount > 0) {
        const pill = document.createElementNS(ns, "rect");
        pill.setAttribute("x", String(p.x + nodeW - 22));
        pill.setAttribute("y", String(p.y + 6));
        pill.setAttribute("width", "16");
        pill.setAttribute("height", "14");
        pill.setAttribute("rx", "7");
        pill.setAttribute("class", "cg-bug-pill");
        g.appendChild(pill);

        const pt = document.createElementNS(ns, "text");
        pt.setAttribute("x", String(p.x + nodeW - 14));
        pt.setAttribute("y", String(p.y + 16));
        pt.setAttribute("text-anchor", "middle");
        pt.setAttribute("class", "cg-bug-pill-text");
        pt.textContent = bugCount > 9 ? "9+" : String(bugCount);
        g.appendChild(pt);
      }

      const tip = document.createElementNS(ns, "title");
      tip.textContent = `${n.file || ""}:${n.line || 0} — ${n.name}`;
      g.appendChild(tip);

      g.addEventListener("click", () => selectNode(n));
      g.addEventListener("keydown", (ev) => {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          selectNode(n);
        }
      });

      nodeLayer.appendChild(g);
      nodeEls.set(nid, g);
    }
    svg.appendChild(nodeLayer);

    if (nodes.length > maxRender) {
      const note = document.createElementNS(ns, "text");
      note.setAttribute("x", String(padX));
      note.setAttribute("y", String(height - 5));
      note.setAttribute("class", "cg-node-sub");
      note.textContent = `Hiển thị ${maxRender}/${nodes.length} nút ưu tiên (ưu tiên nguồn, đích và hàm có cảnh báo).`;
      svg.appendChild(note);
    }
  }

  private renderSelectedCallGraphNode(node: CallGraphNodeData, edges: CallGraphEdgeData[]): void {
    const box = $("secNodeDetail");
    if (!box) return;
    const nid = String(node.id);
    const roles: string[] = [];
    if (node.is_source) roles.push("Nguồn taint");
    if (node.is_sanitizer) roles.push("Khử bẩn");
    if (node.has_sink) roles.push("Đích Sink");
    if (!roles.length) roles.push("Trung gian");
    const inCount = edges.filter((e) => String(e.to) === nid).length;
    const outCount = edges.filter((e) => String(e.from) === nid).length;
    const taintedParams = Array.isArray(node.tainted_params) && node.tainted_params.length
      ? node.tainted_params.join(", ")
      : "không có";
    box.textContent = [
      `Hàm: ${node.name} (${node.language || "?"}) | Vai trò: ${roles.join(", ")}`,
      `Vị trí: ${node.file}:${node.line || 0} | Gọi vào: ${inCount} | Gọi ra: ${outCount} | Lỗi: ${node.bug_count || 0}`,
      `Tham số nhiễm bẩn: ${taintedParams} | Trả về nhiễm bẩn: ${node.tainted_return ? "có" : "không"}`,
    ].join("\n");
  }

  private renderSecFindingsTable(findings: SecurityFindingData[]): void {
    const table = document.getElementById("secFindingsTable") as HTMLTableElement | null;
    if (!table) return;
    const tbody = table.querySelector("tbody");
    if (!tbody) return;
    tbody.innerHTML = "";

    if (!findings.length) {
      const tr = document.createElement("tr");
      tr.innerHTML = '<td colspan="4" class="empty-msg">Không phát hiện cảnh báo bảo mật nào.</td>';
      tbody.appendChild(tr);
      return;
    }

    for (const f of findings.slice(0, 80)) {
      const tr = document.createElement("tr");
      const sev = String(f.severity || "LOW").toUpperCase();
      const sevClass = sev === "HIGH" || sev === "MEDIUM" || sev === "LOW" ? sev : "LOW";
      const chain = Array.isArray(f.call_chain) ? f.call_chain : [];
      const chainHtml = chain.length
        ? `<div class="chain-wrap">${chain.map((hop, idx) =>
            `${idx > 0 ? '<span class="chain-arrow">→</span>' : ""}<span class="chain-pill">${this.escapeHtml(String(hop))}</span>`
          ).join("")}</div>`
        : "";
      const loc = `${f.file || "?"}:${f.line ?? 0}`;
      tr.innerHTML = `
        <td>
          <span class="rule-badge">${this.escapeHtml(String(f.rule_id || f.kind || "HYP"))}</span><br/>
          <span class="cwe-badge">${this.escapeHtml(String(f.cwe || "CWE"))}</span>
        </td>
        <td><span class="sev-pill sev-${sevClass}">${this.escapeHtml(sev)}</span></td>
        <td><code>${this.escapeHtml(loc)}</code></td>
        <td>
          <div>${this.escapeHtml(String(f.message || ""))}</div>
          ${chainHtml}
        </td>
      `;
      tbody.appendChild(tr);
    }
  }

  private escapeHtml(s: string): string {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }
}

window.addEventListener("DOMContentLoaded", () => {
  new HyperionStudio();
});
