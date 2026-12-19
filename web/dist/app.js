// language: TypeScript, file: web/src/app.ts, target: Browser ES Module
// Giao diện Web Studio HYPERION (100% tiếng Việt): SSE Telemetry, Đồ thị CFG/UNSAT/Tua vết, Sinh Unit Test, Kiểm chứng Tương đương & Diệt Mutant SMT

                          
             
                
                     
                         
                    
                   
                          
                   
                    
                      
               
                    
                       
             
             
 

                          
                 
                 
               
                    
 

                           
                   
                   
                                
                     
                   
                   
                                                  
                                                               
 

                            
               
                   
                      
               
                      
                                
                                    
                
 

                        
             
                    
                        
 

                             
                      
               
               
                    
                
                      
                         
                     
                            
                           
                     
 

                             
                        
                      
                
                    
                       
 

                                 
                  
                              
                             
                              
                                
                       
 

                         
                             
                    
                 
                     
                        
                        
                                            
 

                               
              
                   
               
                
                    
                
                    
                
                   
                        
                
 

                         
               
                        
                       
                  
 

                               
               
                
                 
                                       
                          
                              
                    
 

                               
                   
                
                          
                                     
                                
                             
 

                          
                 
                              
                
                 
                 
                
                  
                
                
                   
                  
                
                   
                     
                   
                       
                
                                   
                      
                    
                   
                    
                     
 

                          
             
                 
                    
                   
                  
                     
                      
                     
                      
                  
                             
                        
                         
                            
                       
                               
 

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

const SAMPLE_ULTRA_FUZZ_PY = `def kiem_thu_concolic_octagon(x, y, i):
    arr = [10, 20, 30, 40]
    v = 0
    if 0 <= i and i < 4:
        v = arr[i]
    if x * 7 + y == 91:
        return v + (100 // (x - 10))
    return v + x + y
`;

const SAMPLE_ULTRA_FUZZ_TS = `export function kiemThuConcolicOctagon(x: number, y: number, i: number): number {
    let arr: number[] = [10, 20, 30, 40];
    let v: number = 0;
    if (i >= 0 && i < 4) {
        v = arr[i];
    }
    if (x * 7 + y == 91) {
        return v + (100 / (x - 10));
    }
    return v + x + y;
}
`;

const SAMPLE_ULTRA_FUZZ_C = `int kiem_thu_concolic_octagon(int x, int y, int i) {
    int arr[4] = {10, 20, 30, 40};
    int v = 0;
    if (i >= 0 && i < 4) {
        v = arr[i];
    }
    if (x * 7 + y == 91) {
        return v + (100 / (x - 10));
    }
    return v + x + y;
}
`;

const SAMPLE_CROSS_OVERFLOW_PY = `def tinh_tong_chuyen_khoan(a, b):
    tong = a + b
    if b == 0:
        return tong
    return tong // b
`;

const SAMPLE_CROSS_OVERFLOW_C = `int tinh_tong_chuyen_khoan(int a, int b) {
    int tong = a + b;
    if (b == 0) {
        return tong;
    }
    return tong / b;
}
`;

const SAMPLE_CROSS_NEGDIV_PY = `def chia_so_nguyen(a, b):
    if b == 0:
        return 0
    return a // b
`;

const SAMPLE_CROSS_NEGDIV_C = `int chia_so_nguyen(int a, int b) {
    if (b == 0) {
        return 0;
    }
    return a / b;
}
`;

const SAMPLE_CROSS_EQUIV_PY = `def kep_gia_tri(x):
    if x < 0:
        return 0
    if x > 100:
        return 100
    return x + 1
`;

const SAMPLE_CROSS_EQUIV_C = `int kep_gia_tri(int x) {
    if (x < 0) {
        return 0;
    }
    if (x > 100) {
        return 100;
    }
    return x + 1;
}
`;

const SAMPLE_PCP_PY = `def xu_ly_goi_pcp(idx, factor):
    bang = [10, 20, 30, 40]
    tong = 0
    if idx >= 4:
        tong = bang[idx]
    denom = factor - 5
    ket_qua = 100 // denom
    return tong + ket_qua
`;

const SAMPLE_PCP_TS = `export function xuLyGoiPcp(idx: number, factor: number): number {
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

const SAMPLE_ARENA_PY = `def cong_thanh_toan(slot, rate):
    han_muc = [100, 200, 300, 400]
    phu_phi = 0
    if slot >= 4:
        phu_phi = han_muc[slot]
    mau = rate - 7
    ty_le = 500 // mau
    return phu_phi + ty_le
`;

const SAMPLE_ARENA_TS = `export function congThanhToan(slot: number, rate: number): number {
    let hanMuc: number[] = [100, 200, 300, 400];
    let phuPhi: number = 0;
    if (slot >= 4) {
        phuPhi = hanMuc[slot];
    }
    let mau = rate - 7;
    let tyLe = 500 / mau;
    return phuPhi + tyLe;
}
`;

const SAMPLE_ARENA_C = `int cong_thanh_toan(int slot, int rate) {
    int han_muc[4] = {100, 200, 300, 400};
    int phu_phi = 0;
    if (slot >= 4) {
        phu_phi = han_muc[slot];
    }
    int mau = rate - 7;
    int ty_le = 500 / mau;
    return phu_phi + ty_le;
}
`;

const $ =                        (id        )    => document.getElementById(id)     ;

                         
               
                    
              
              
              
              
                         
                      
                       
                      
                      
                     
                     
                    
                        
                        
                            
                         
                             
                        
                            
                        
                            
                        
                            
                          
                              
                                
                  
                     
                         
 

function getCanvasPalette()                {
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
          canvas                   ;
          ctx                          ;
          graph                  = null;
          selectedId                = null;
          activeReplayBlockId                = null;
          dragNode                 = null;
          panning = false;
          panX = 40;
          panY = 30;
          zoom = 1.0;
          lastMouse = { x: 0, y: 0 };
         showDead = true;
         showDom = true;
         showDfg = true;

          animFrameId                = null;

  constructor(canvas                   ) {
    this.canvas = canvas;
    this.ctx = canvas.getContext("2d") ;
    this.bindEvents();
  }

         setGraph(g                 )       {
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

          startLoop()       {
    if (this.animFrameId === null) {
      this.animFrameId = requestAnimationFrame(this.animate);
    }
  }

         setActiveReplayBlock(blockId               )       {
    this.activeReplayBlockId = blockId;
    this.drawFrame();
  }

         redraw()       {
    this.drawFrame();
  }

         resetLayout()       {
    if (!this.graph) return;
    this.panX = 40;
    this.panY = 30;
    this.zoom = 1.0;
    this.layoutGraph(this.graph);
    this.drawFrame();
  }

          layoutGraph(g          )       {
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

          toWorld(sx        , sy        )                           {
    return { x: (sx - this.panX) / this.zoom, y: (sy - this.panY) / this.zoom };
  }

          bindEvents()       {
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

          updateOverlay(n         )       {
    const box = $("cfgBlockOverlay");
    const deadTxt = n.is_dead ? `\n[NHÁNH CODE CHẾT UNSAT]: ${n.dead_reason || "Không thể đạt tới"}` : "";
    const lines = [
      `${n.label} (idom=B${n.idom}, số lệnh=${n.inst_count})${deadTxt}`,
      "----------------------------------------",
      ...n.instructions,
    ];
    box.textContent = lines.join("\n");
  }

          drawArrow(x1        , y1        , x2        , y2        , color        , dashed = false)       {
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

          animate = ()       => {
    this.drawFrame();
    if (this.graph && this.graph.nodes.length > 0) {
      this.animFrameId = requestAnimationFrame(this.animate);
    } else {
      this.animFrameId = null;
    }
  };

          drawFrame()       {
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
      const nodeMap = new Map                 ();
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
          cfgRenderer             ;
          jsWorkers           = [];
          jsStats = new Map                      ();
          catalog        = [];
          activeFnDetail      = null;
          traceSteps              = [];
          traceIndex = 0;
          sse                     = null;
          lastTelemetryHistory        = [];
          mcpInfo      = null;
          lastPatchedCode = "";
          lastPatchLang = "python";
          selectedCgNodeId                = null;
          lastCallGraph                                                             = { nodes: [], edges: [] };
          lastCoverageCurve                  = [];
          uploadedWasmBase64 = "";
          uploadedWasmName = "";
          wasmDemosLoaded = false;
          solverTraceSteps                        = [];
          solverTraceIndex = 0;
          solverTraceTimer                = null;
          lastPcpBundle      = null;
          activeArenaMatchId                = null;
          arenaMatches                   = [];
          ultraArenaLoaded = false;

  constructor() {
    this.cfgRenderer = new CfgRenderer($                   ("cfgCanvas"));
    this.bindUI();
    this.initTheme();
    this.drawTelemetryChart([]);
    this.loadSampleCode();
    this.loadEquivalenceSamples();
    this.loadPatchSample();
    this.loadUltraDefaults();
    this.refreshStatusOnce();
    this.refreshLeaderboard();
    this.refreshMcpInfo();
    setTimeout(() => this.connectSSE(), 3500);
  }

          initTheme()       {
    let saved                = null;
    try {
      saved = localStorage.getItem("hyperion-theme");
    } catch {
      saved = null;
    }
    const theme                   = saved === "light" ? "light" : "dark";
    this.applyTheme(theme);
  }

          applyTheme(theme                  )       {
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
    if (this.lastCoverageCurve.length > 0) {
      this.renderUltraCoverageChart(this.lastCoverageCurve);
    }
    if (this.lastCallGraph.nodes.length > 0) {
      const prevId = this.selectedCgNodeId;
      this.renderCallGraphSvg(this.lastCallGraph.nodes, this.lastCallGraph.edges);
      if (prevId) {
        const el = document.querySelector(`#secCallGraphSvg .cg-node[data-node-id="${prevId.replace(/\\/g, "\\\\").replace(/"/g, '\\"')}"]`)                      ;
        el?.dispatchEvent(new Event("click"));
      }
    }
  }

          toggleTheme()       {
    const current = document.documentElement.dataset.theme === "light" ? "light" : "dark";
    this.applyTheme(current === "light" ? "dark" : "light");
  }

          async refreshStatusOnce()                {
    try {
      const res = await fetch("/api/status");
      if (res.ok) {
        this.applySnapshot(await res.json());
      }
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

          bindUI()       {
    document.querySelectorAll(".tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const tab = (btn               ).dataset.tab ;
        document.querySelectorAll(".tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".tab-view").forEach((v) => v.classList.remove("active"));
        btn.classList.add("active");
        $(`view-${tab}`).classList.add("active");
        if (tab === "cfg") {
          requestAnimationFrame(() => this.cfgRenderer.redraw());
        } else if (tab === "ultra") {
          if (!this.wasmDemosLoaded) {
            this.loadWasmDemos();
          }
          if (!this.ultraArenaLoaded) {
            this.refreshArenaAll();
          }
          if (this.lastCoverageCurve.length > 0) {
            requestAnimationFrame(() => this.renderUltraCoverageChart(this.lastCoverageCurve));
          }
        }
      });
    });

    document.querySelectorAll(".side-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const paneId = (btn               ).dataset.sidePane ;
        document.querySelectorAll(".side-tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".side-pane").forEach((p) => p.classList.remove("active"));
        btn.classList.add("active");
        $(paneId).classList.add("active");
      });
    });

    document.querySelectorAll(".sub-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const subId = (btn               ).dataset.subTab ;
        document.querySelectorAll(".sub-tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".sub-view").forEach((v) => v.classList.remove("active"));
        btn.classList.add("active");
        $(subId).classList.add("active");
      });
    });

    $("btnThemeToggle").addEventListener("click", () => this.toggleTheme());

    const syncRange = (inputId        , labelId        ) => {
      const inp = $                  (inputId);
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

    $                   ("cfgCorpus").addEventListener("change", (e) => {
      const val = (e.target                     ).value;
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
      const mode = (e.target                     ).value;
      $("gitRangeWrap")?.classList.toggle("hidden", mode !== "range");
    });

    $("btnUsePlaygroundCode")?.addEventListener("click", () => this.usePlaygroundCodeForPatch());
    $("patchLangSelect")?.addEventListener("change", () => this.onPatchLangChange());
    $("btnRunAutoPatch")?.addEventListener("click", () => this.runAutoPatchUI());
    $("btnApplyPatch")?.addEventListener("click", () => this.applyPatchedCode());
    $("btnCopyPatch")?.addEventListener("click", () => this.copyPatchedCode());
    $("btnRunSecScan")?.addEventListener("click", () => this.runSecurityScanUI());
    $("btnDownloadSarif")?.addEventListener("click", () => this.downloadSarifUI());

    // Tab 5: Xưởng Ultra & Đấu trường
    document.querySelectorAll(".ultra-sub-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        const subId = (btn               ).dataset.ultraTab ;
        document.querySelectorAll(".ultra-sub-tab").forEach((b) => b.classList.remove("active"));
        document.querySelectorAll(".ultra-sub-view").forEach((v) => v.classList.remove("active"));
        btn.classList.add("active");
        $(subId)?.classList.add("active");
        if (subId === "ultra-polyglot" && !this.wasmDemosLoaded) {
          this.loadWasmDemos();
        } else if (subId === "ultra-arena") {
          this.refreshArenaAll();
        } else if (subId === "ultra-fuzz" && this.lastCoverageCurve.length > 0) {
          requestAnimationFrame(() => this.renderUltraCoverageChart(this.lastCoverageCurve));
        }
      });
    });

    $("ultraFuzzLang")?.addEventListener("change", () => this.onUltraFuzzLangChange());
    $("btnLoadUltraFuzzSample")?.addEventListener("click", () => this.loadUltraFuzzSample(true));
    $("btnRunConcolicFuzz")?.addEventListener("click", () => this.runConcolicFuzzUI());
    $("btnRunOctagon")?.addEventListener("click", () => this.runOctagonUI());

    this.bindWasmDropZone();
    $("btnInspectWasm")?.addEventListener("click", () => this.inspectWasmUI());
    $("btnClearWasmFile")?.addEventListener("click", () => this.clearWasmUpload());
    $("btnCrossPresetOverflow")?.addEventListener("click", () => this.applyCrossPreset("overflow"));
    $("btnCrossPresetNegDiv")?.addEventListener("click", () => this.applyCrossPreset("negdiv"));
    $("btnCrossPresetEquiv")?.addEventListener("click", () => this.applyCrossPreset("equiv"));
    $("btnRunCrossEquiv")?.addEventListener("click", () => this.runCrossEquivUI());

    $("btnRunSolverTrace")?.addEventListener("click", () => this.runSolverTraceUI());
    $("btnSolverTracePrev")?.addEventListener("click", () => this.stepSolverTrace(-1));
    $("btnSolverTraceNext")?.addEventListener("click", () => this.stepSolverTrace(1));
    $("btnTracePlay")?.addEventListener("click", () => this.toggleSolverTracePlay());
    $("traceStepSlider")?.addEventListener("input", (e) => {
      const idx = Number((e.target                    ).value || 0);
      this.stopSolverTracePlay();
      this.renderSolverTraceStep(idx);
    });

    $("pcpLangSelect")?.addEventListener("change", () => this.onPcpLangChange());
    $("btnBuildPcp")?.addEventListener("click", () => this.buildPcpUI());
    $("btnVerifyPcp")?.addEventListener("click", () => this.verifyPcpUI(false));
    $("btnTamperTestPcp")?.addEventListener("click", () => this.verifyPcpUI(true));
    $("btnDownloadPcp")?.addEventListener("click", () => this.downloadPcpUI());

    $("arenaLangSelect")?.addEventListener("change", () => this.onArenaLangChange());
    $("btnArenaCreate")?.addEventListener("click", () => this.createArenaMatchUI());
    $("btnArenaAutoRound")?.addEventListener("click", () => this.runArenaActionUI("auto-round"));
    $("btnArenaRedAttack")?.addEventListener("click", () => this.runArenaActionUI("attack"));
    $("btnArenaBlueDefend")?.addEventListener("click", () => this.runArenaActionUI("defend"));
    $("btnArenaRefresh")?.addEventListener("click", () => this.refreshArenaAll());

    $                   ("testFrameworkSelect").addEventListener("change", () => this.renderGeneratedTestsView());
    $                  ("chkShowDead").addEventListener("change", (e) => {
      this.cfgRenderer.showDead = (e.target                    ).checked;
      this.cfgRenderer.redraw();
    });
    $                  ("chkShowDom").addEventListener("change", (e) => {
      this.cfgRenderer.showDom = (e.target                    ).checked;
      this.cfgRenderer.redraw();
    });
    $                  ("chkShowDfg").addEventListener("change", (e) => {
      this.cfgRenderer.showDfg = (e.target                    ).checked;
      this.cfgRenderer.redraw();
    });
  }

          loadSampleCode()       {
    const lang = $                   ("pgLang").value;
    $                     ("srcEditor").value = lang === "python" ? SAMPLE_PY : SAMPLE_TS;
  }

          loadEquivalenceSamples()       {
    $                     ("equivOldEditor").value = SAMPLE_EQUIV_OLD_PY;
    $                     ("equivNewEditor").value = SAMPLE_EQUIV_NEW_PY;
  }

          loadPatchSample()       {
    const input = $                     ("patchSourceInput");
    const sel = $                   ("patchLangSelect");
    if (!input || !sel) return;
    input.value = sel.value === "typescript" ? SAMPLE_PATCH_TS : SAMPLE_PATCH_PY;
  }

          onPatchLangChange()       {
    const input = $                     ("patchSourceInput");
    const sel = $                   ("patchLangSelect");
    if (!input || !sel) return;
    const val = input.value.trim();
    if (!val || val === SAMPLE_PATCH_PY.trim() || val === SAMPLE_PATCH_TS.trim()) {
      input.value = sel.value === "typescript" ? SAMPLE_PATCH_TS : SAMPLE_PATCH_PY;
    }
  }

          usePlaygroundCodeForPatch()       {
    const src = $                     ("srcEditor");
    const dst = $                     ("patchSourceInput");
    const pgLang = $                   ("pgLang");
    const patchLang = $                   ("patchLangSelect");
    if (!src || !dst) return;
    dst.value = src.value;
    if (pgLang && patchLang) {
      patchLang.value = pgLang.value === "typescript" ? "typescript" : "python";
    }
  }

          connectSSE()       {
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
    this.sse.addEventListener("arena_update", () => {
      if ($("ultra-arena")?.classList.contains("active")) {
        this.refreshArenaAll();
      }
    });
  }

          startWebWorkers(count        )       {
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

          stopWebWorkers()       {
    for (const w of this.jsWorkers) {
      w.postMessage({ type: "stop" });
      w.terminate();
    }
    this.jsWorkers = [];
    this.jsStats.clear();
    $("gWebWorkers").textContent = "0";
  }

          async startRun()                {
    const payload = {
      mode: $                   ("cfgMode").value,
      corpus_source: $                   ("cfgCorpus").value,
      custom_path: $                  ("cfgCustomPath").value,
      intensity: $                   ("cfgIntensity").value,
      scale_factor: Number($                  ("cfgScale").value),
      enable_optimizer: $                  ("chkOpt").checked,
      enable_abstract_interp: $                  ("chkAi").checked,
      enable_symbolic: $                  ("chkSym").checked,
      enable_mutation: $                  ("chkMut").checked,
      safety: {
        max_workers: Number($                  ("cfgWorkers").value),
        max_process_ram_mb: Number($                  ("cfgMaxRam").value),
        ram_arena_mb: Number($                  ("cfgRamArena").value),
        min_free_system_ram_pct: Number($                  ("cfgFreeFloor").value),
        max_duration_sec: Number($                  ("cfgTimeout").value),
        below_normal_priority: true,
      },
    };

    const res = await fetch("/api/run", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(payload),
    });
    const out = await res.json();
    if (out.ok && $                  ("chkWebWorkerStress").checked) {
      this.startWebWorkers(Number($                  ("cfgJsWorkers").value));
    }
  }

          async emergencyStop()                {
    this.stopWebWorkers();
    await fetch("/api/stop", { method: "POST" });
  }

          async analyzeSnippet()                {
    const code = $                     ("srcEditor").value;
    const language = $                   ("pgLang").value;
    const kill_mutants = $                  ("chkAnalyzeKillMutants").checked;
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

          async generateUnitTests()                {
    const code = $                     ("srcEditor").value;
    const language = $                   ("pgLang").value;
    const framework = $                   ("testFrameworkSelect").value;
    const include_mutant_killers = $                  ("chkAnalyzeKillMutants").checked;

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

          renderGeneratedTestsView()       {
    const fw = $                   ("testFrameworkSelect").value;
    const gt = this.activeFnDetail?.generated_tests;
    if (!gt) return;
    $("testGenViewer").textContent = gt[fw] || gt.pytest || "// Chưa có dữ liệu unit test.";
  }

          async copyGeneratedTests()                {
    const txt = $("testGenViewer").textContent || "";
    try {
      await navigator.clipboard.writeText(txt);
    } catch {
      // Bỏ qua nếu môi trường không hỗ trợ clipboard
    }
  }

          async proveEquivalenceUI()                {
    const old_code = $                     ("equivOldEditor").value;
    const new_code = $                     ("equivNewEditor").value;
    const language = $                   ("pgLang").value;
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

          async killMutantsUI()                {
    const code = $                     ("srcEditor").value;
    const language = $                   ("pgLang").value;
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

          async runTraceReplayUI()                {
    const rawInputs = $                  ("traceInputsInput").value.trim() || "{}";
    let inputs                         ;
    try {
      inputs = JSON.parse(rawInputs);
    } catch {
      $("traceStepDetailBox").textContent = "Lỗi: Chuỗi JSON tham số đầu vào không hợp lệ.";
      return;
    }

    const code = $                     ("srcEditor").value;
    const language = $                   ("pgLang").value;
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

          loadTraceSteps(steps             )       {
    this.traceSteps = steps || [];
    this.setTraceStep(0);
  }

          stepTrace(delta        )       {
    if (!this.traceSteps.length) return;
    const next = Math.max(0, Math.min(this.traceSteps.length - 1, this.traceIndex + delta));
    this.setTraceStep(next);
  }

          setTraceStep(idx        )       {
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

          async selectFunction(fnId        )                {
    const res = await fetch(`/api/function/${fnId}`);
    if (!res.ok) return;
    const detail = await res.json();
    this.inspectFunctionObject(detail);
  }

          inspectFunctionObject(fn     )       {
    this.activeFnDetail = fn;
    $("cfgFnName").textContent = `${fn.name} (${fn.language})`;
    $("cfgFnMeta").textContent = `Khối: ${fn.blocks} | Độ phức tạp: ${fn.cyclomatic_complexity} | Vòng lặp: ${fn.loop_count} | Diệt đột biến: ${fn.mutation?.score_pct ?? 0}%`;

    this.cfgRenderer.setGraph(fn.cfg_graph || null);
    $                     ("srcEditor").value = fn.source_code || "";
    $("ssaViewer").textContent = fn.ssa_dump || "";

    const ivLines = Object.entries(fn.intervals || {}).map(([k, v]) => `${k.padEnd(20)} : ${v}`);
    const taintLine = fn.tainted_vars?.length ? `\nBiến SSA nhiễm bẩn: ${fn.tainted_vars.join(", ")}` : "\nBiến SSA nhiễm bẩn: không có";
    const aiLines = (fn.ai_findings || []).map((f     ) => `[${f.severity}] Dòng ${f.line}: ${f.kind} — ${f.message}`);
    $("aiIntervalsBox").textContent = [...ivLines, taintLine, "", ...aiLines].join("\n") || "Không có dữ liệu khoảng giá trị.";

    const cxLines = (fn.counterexamples || []).map(
      (c     ) => `[${c.severity}] ${c.kind} @ Dòng ${c.line} (B${c.block_id})\n  ${c.description}\n  Đầu vào: ${JSON.stringify(c.inputs)}\n  Đường chạy: ${c.path_blocks.map((b        ) => "B" + b).join(" -> ")}`
    );
    $("cxDetailBox").textContent = cxLines.join("\n\n") || "Không phát hiện phản ví dụ lỗi trên các đường chạy đã duyệt.";

    const deadLines = (fn.dead_branches || []).map(
      (d     ) => `[UNSAT] Khối B${d.block_id} -> B${d.target_block_id} (Dòng ${d.line}): ${d.reason}`
    );
    $("deadBranchesBox").textContent = deadLines.join("\n") || "Không phát hiện nhánh code chết UNSAT nào.";

    const firstCxWithTrace = (fn.counterexamples || []).find((c     ) => Array.isArray(c.trace_steps) && c.trace_steps.length > 0);
    if (firstCxWithTrace) {
      $                  ("traceInputsInput").value = JSON.stringify(firstCxWithTrace.inputs || {});
      this.loadTraceSteps(firstCxWithTrace.trace_steps);
    } else {
      this.loadTraceSteps([]);
    }

    if (fn.generated_tests) {
      this.renderGeneratedTestsView();
    }
    this.renderMutationTable(fn.mutation?.records || []);
  }

          renderMutationTable(records       )       {
    const statusMap                         = {
      KILLED: "KILLED",
      SURVIVED: "SURVIVED",
      TIMEOUT: "TIMEOUT",
    };
    const tbody = $                         ("mutationTable").querySelector("tbody") ;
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

          applySnapshot(snap     )       {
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

          renderWorkers(pyWorkers       )       {
    const grid = $("workerGrid");
    const cards           = [];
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

          renderFindings(findings       )       {
    const box = $("findingsFeed");
    if (!findings.length) {
      box.innerHTML = '<div class="empty-msg">Chưa ghi nhận phát hiện lỗi nào.</div>';
      return;
    }
    const sevLabels                         = {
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

          renderFunctionCatalog()       {
    const q = $                  ("fnSearch").value.toLowerCase();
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

          drawTelemetryChart(hist       )       {
    const canvas = $                   ("telemetryCanvas");
    const ctx = canvas.getContext("2d") ;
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

    const plotLine = (vals          , maxVal        , color        ) => {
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

          async refreshLeaderboard()                {
    const res = await fetch("/api/leaderboard");
    if (!res.ok) return;
    const data = await res.json();
    const tbody = $                         ("leaderboardTable").querySelector("tbody") ;
    tbody.innerHTML = "";
    (data.runs || []).forEach((r     , idx        ) => {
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

          async refreshMcpInfo()                {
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
              (c     ) =>
                `[${c.timestamp}] (${c.transport}) ${c.tool} — ${c.ok ? "THÀNH CÔNG" : "LỖI"} (${c.duration_ms}ms)\n  ${c.summary}`
            )
            .join("\n\n");
        }
      }
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

          renderMcpConfig()       {
    const viewer = $("mcpConfigViewer");
    const sel = $                   ("mcpClientSelect");
    if (!viewer || !sel || !this.mcpInfo?.configs) return;
    const key = sel.value || "antigravity";
    const entry = this.mcpInfo.configs[key] || this.mcpInfo.configs.antigravity;
    if (entry) {
      viewer.textContent = `# ${entry.title}\n${entry.snippet}`;
    }
  }

          async copyMcpConfig()                {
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

          async runGitDiffUI()                {
    const box = $("gitDiffResultBox");
    if (!box) return;
    box.textContent = "Đang quét thay đổi Git và chạy bộ giải DPLL(T)...";
    const payload = {
      repo_path: ($                  ("gitRepoInput")?.value || ".").trim(),
      mode: $                   ("gitDiffMode")?.value || "working",
      base_ref: ($                  ("gitBaseRef")?.value || "HEAD~1").trim(),
      head_ref: ($                  ("gitHeadRef")?.value || "HEAD").trim(),
      strict: Boolean($                  ("chkGitStrict")?.checked),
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

          setPatchBadge(text        , variant                                                   )       {
    const badge = $("patchProofBadge");
    if (!badge) return;
    badge.textContent = text;
    badge.className = variant ? `badge shield-badge ${variant}` : "badge shield-badge";
  }

          renderPatchDiff(diffText        )       {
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

          async runAutoPatchUI()                {
    const code = $                     ("patchSourceInput")?.value || "";
    const language = $                   ("patchLangSelect")?.value || "python";
    const summaryBox = $("patchSummaryBox");
    const btnRun = $                   ("btnRunAutoPatch");
    const btnApply = $                   ("btnApplyPatch");
    const btnCopy = $                   ("btnCopyPatch");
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
      const best                       = data.best_patch || null;
      const cert                        = best?.proof_certificate || {};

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
          lines.push("Lỗi ban đầu: " + origBugs.map((b     ) => `${b.kind}@D${b.line}`).join(", "));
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

          applyPatchedCode()       {
    if (!this.lastPatchedCode) return;
    const editor = $                     ("srcEditor");
    const pgLang = $                   ("pgLang");
    const btn = $("btnApplyPatch");
    if (editor) editor.value = this.lastPatchedCode;
    if (pgLang) pgLang.value = this.lastPatchLang === "typescript" ? "typescript" : "python";
    if (btn) {
      const oldTxt = btn.textContent || "Áp dụng vào trình soạn thảo";
      btn.textContent = "Đã áp dụng";
      setTimeout(() => { btn.textContent = oldTxt; }, 1400);
    }
  }

          async copyPatchedCode()                {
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

          async runSecurityScanUI()                {
    const target_path = ($                  ("secTargetInput")?.value || ".").trim() || ".";
    const rawMax = Number($                  ("secMaxFiles")?.value || 60);
    const max_files = Math.max(10, Math.min(200, Number.isFinite(rawMax) ? Math.round(rawMax) : 60));
    const include_tests = Boolean($                  ("chkSecIncludeTests")?.checked);
    const statusBadge = $("secScanStatusBadge");
    const nodeDetail = $("secNodeDetail");
    const btn = $                   ("btnRunSecScan");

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

          async downloadSarifUI()                {
    const target_path = ($                  ("secTargetInput")?.value || ".").trim() || ".";
    const rawMax = Number($                  ("secMaxFiles")?.value || 60);
    const max_files = Math.max(10, Math.min(200, Number.isFinite(rawMax) ? Math.round(rawMax) : 60));
    const include_tests = Boolean($                  ("chkSecIncludeTests")?.checked);
    const statusBadge = $("secScanStatusBadge");
    const nodeDetail = $("secNodeDetail");
    const btn = $                   ("btnDownloadSarif");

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

          renderCallGraphSvg(nodes                     , edges                     )       {
    const svg = document.getElementById("secCallGraphSvg")                        ;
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
      const score = (n                   ) =>
        (n.has_sink ? 4 : 0) + (n.is_source ? 3 : 0) + ((n.bug_count || 0) > 0 ? 3 : 0) +
        (n.is_sanitizer ? 2 : 0) + ((n.tainted_params || []).length > 0 ? 2 : 0) + (n.tainted_return ? 1 : 0);
      return score(b) - score(a);
    });
    const visibleNodes = sorted.slice(0, maxRender);
    const idSet = new Set(visibleNodes.map((n) => String(n.id)));
    const visibleEdges = edges.filter((e) => idSet.has(String(e.from)) && idSet.has(String(e.to)));

    // Phân tầng 3 cột: Nguồn (0) -> Trung gian / Khử bẩn (1) -> Đích / Sink (2)
    const cols                        = [[], [], []];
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
    const makeMarker = (id        , color        ) => {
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

    const pos = new Map                                               ();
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

    const edgeEls                                                     = [];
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

    const nodeEls = new Map                     ();
    const nodeLayer = document.createElementNS(ns, "g");
    const selectNode = (node                   ) => {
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

          renderSelectedCallGraphNode(node                   , edges                     )       {
    const box = $("secNodeDetail");
    if (!box) return;
    const nid = String(node.id);
    const roles           = [];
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

          renderSecFindingsTable(findings                       )       {
    const table = document.getElementById("secFindingsTable")                           ;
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

          escapeHtml(s        )         {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  // ---------------------------------------------------------------------------
  // Tab 5: Xưởng Ultra & Đấu trường đối kháng
  // ---------------------------------------------------------------------------

          loadUltraDefaults()       {
    this.loadUltraFuzzSample(true);
    this.applyCrossPreset("overflow");
    const pcpInput = $                     ("pcpSourceInput");
    if (pcpInput) pcpInput.value = SAMPLE_PCP_PY;
    const arenaInput = $                     ("arenaCodeInput");
    if (arenaInput) arenaInput.value = SAMPLE_ARENA_PY;
  }

          getUltraFuzzSample(lang        )         {
    if (lang === "typescript") return SAMPLE_ULTRA_FUZZ_TS;
    if (lang === "c") return SAMPLE_ULTRA_FUZZ_C;
    return SAMPLE_ULTRA_FUZZ_PY;
  }

          loadUltraFuzzSample(force         )       {
    const editor = $                     ("ultraFuzzCode");
    const sel = $                   ("ultraFuzzLang");
    if (!editor || !sel) return;
    const val = editor.value.trim();
    const isDefault =
      !val ||
      val === SAMPLE_ULTRA_FUZZ_PY.trim() ||
      val === SAMPLE_ULTRA_FUZZ_TS.trim() ||
      val === SAMPLE_ULTRA_FUZZ_C.trim();
    if (force || isDefault) {
      editor.value = this.getUltraFuzzSample(sel.value);
    }
  }

          onUltraFuzzLangChange()       {
    this.loadUltraFuzzSample(false);
  }

          onPcpLangChange()       {
    const editor = $                     ("pcpSourceInput");
    const sel = $                   ("pcpLangSelect");
    if (!editor || !sel) return;
    const val = editor.value.trim();
    if (!val || val === SAMPLE_PCP_PY.trim() || val === SAMPLE_PCP_TS.trim()) {
      editor.value = sel.value === "typescript" ? SAMPLE_PCP_TS : SAMPLE_PCP_PY;
    }
  }

          onArenaLangChange()       {
    const editor = $                     ("arenaCodeInput");
    const sel = $                   ("arenaLangSelect");
    if (!editor || !sel) return;
    const val = editor.value.trim();
    const isDefault =
      !val ||
      val === SAMPLE_ARENA_PY.trim() ||
      val === SAMPLE_ARENA_TS.trim() ||
      val === SAMPLE_ARENA_C.trim();
    if (isDefault) {
      editor.value =
        sel.value === "typescript"
          ? SAMPLE_ARENA_TS
          : sel.value === "c"
            ? SAMPLE_ARENA_C
            : SAMPLE_ARENA_PY;
    }
  }

          async runConcolicFuzzUI()                {
    const code = $                     ("ultraFuzzCode")?.value || "";
    const language = $                   ("ultraFuzzLang")?.value || "python";
    const rawIter = Number($                  ("ultraFuzzIter")?.value || 100);
    const max_iterations = Math.max(10, Math.min(1000, Number.isFinite(rawIter) ? Math.round(rawIter) : 100));
    const badge = $("ultraFuzzStatusBadge");
    const btn = $                   ("btnRunConcolicFuzz");

    if (btn) btn.disabled = true;
    if (badge) badge.textContent = "Đang chạy Fuzzer...";

    try {
      const res = await fetch("/api/concolic-fuzz", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ code, language, max_iterations, smt_budget: 32, seed: 42 }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (badge) badge.textContent = "Lỗi Fuzzer";
        this.renderUltraCrashTable([], [], data.error || data.summary || "Không thể chạy Concolic Fuzzer.");
        return;
      }

      const covPct = Number(data.coverage_pct ?? 0);
      const smtSolved = Number(data.smt_solved ?? 0);
      const smtQueries = Number(data.smt_queries ?? 0);
      const crashes = Array.isArray(data.crashes) ? data.crashes : [];
      const corpus = Array.isArray(data.corpus) ? data.corpus : [];
      const curve                  = Array.isArray(data.coverage_curve) ? data.coverage_curve : [];

      const elCov = $("ultraFuzzCov");
      const elSmt = $("ultraFuzzSmt");
      const elCrash = $("ultraFuzzCrashes");
      if (elCov) elCov.textContent = `${covPct.toFixed(1)}%`;
      if (elSmt) elSmt.textContent = `${smtSolved} / ${smtQueries}`;
      if (elCrash) {
        elCrash.textContent = String(crashes.length);
        elCrash.className = crashes.length > 0 ? "kpi-val kpi-accent" : "kpi-val";
      }
      if (badge) {
        badge.textContent = `${data.covered_edges ?? 0}/${data.total_edges ?? 0} cạnh | ${data.iterations ?? max_iterations} vòng`;
      }

      this.lastCoverageCurve = curve;
      this.renderUltraCoverageChart(curve);
      this.renderUltraCrashTable(crashes, corpus, "");
    } catch (err) {
      if (badge) badge.textContent = "Lỗi kết nối";
      this.renderUltraCrashTable([], [], `Lỗi kết nối khi gọi /api/concolic-fuzz: ${String(err)}`);
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          async runOctagonUI()                {
    const code = $                     ("ultraFuzzCode")?.value || "";
    const language = $                   ("ultraFuzzLang")?.value || "python";
    const box = $("ultraOctagonBox");
    const badge = $("ultraFuzzStatusBadge");
    const btn = $                   ("btnRunOctagon");

    if (btn) btn.disabled = true;
    if (badge) badge.textContent = "Đang tính Octagon DBM...";
    if (box) box.textContent = "Đang thực thi miền quan hệ Octagon DBM (Floyd-Warshall) và đối chiếu Interval...";

    try {
      const res = await fetch("/api/octagon", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ code, language }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (badge) badge.textContent = "Lỗi Octagon";
        if (box) box.textContent = `Lỗi phân tích Octagon DBM: ${data.error || data.summary || "Không thể phân tích mã nguồn."}`;
        return;
      }

      const cmp = data.interval_vs_octagon || {};
      const eliminated = Number(cmp.false_positives_eliminated ?? 0);
      const elOct = $("ultraOctEliminated");
      if (elOct) elOct.textContent = String(eliminated);
      if (badge) {
        badge.textContent = `Octagon: ${Array.isArray(data.invariants) ? data.invariants.length : 0} bất biến | Loại ${eliminated} cảnh báo giả`;
      }

      const lines           = [
        `Hàm: ${data.function || "?"} (${data.language || language})`,
        `Kết luận: ${data.summary || "Hoàn tất phân tích miền quan hệ Octagon DBM."}`,
        `So sánh Interval vs Octagon: Cảnh báo OOB (Interval) = ${cmp.interval_oob_alerts ?? 0} | Octagon chứng minh an toàn = ${cmp.octagon_proven_safe ?? 0} | Cảnh báo giả đã loại = ${eliminated}`,
      ];

      const safeList = Array.isArray(data.proven_safe_accesses) ? data.proven_safe_accesses : [];
      if (safeList.length > 0) {
        lines.push("", "=== Truy cập mảng được chứng minh an toàn bởi Octagon ===");
        for (const s of safeList) {
          lines.push(`• Dòng ${s.line ?? "?"} (B${s.block_id ?? "?"}): ${s.expression || s.array || "mảng"}[${s.index ?? "?"}] — ${s.reason || "0 <= idx < len"}`);
        }
      }

      const alerts = Array.isArray(data.relational_alerts) ? data.relational_alerts : [];
      if (alerts.length > 0) {
        lines.push("", "=== Cảnh báo quan hệ còn lại ===");
        for (const a of alerts) {
          lines.push(`• [${a.severity || "HIGH"}] Dòng ${a.line ?? "?"}: ${a.kind || "ALERT"} — ${a.message || a.reason || ""}`);
        }
      }

      const invs = Array.isArray(data.invariants) ? data.invariants : [];
      lines.push("", "=== Bất biến quan hệ Octagon (±x ± y <= c) ===");
      if (invs.length > 0) {
        for (const inv of invs.slice(0, 40)) {
          lines.push(`  ${inv}`);
        }
      } else {
        lines.push("  (Không có bất biến hữu hạn nào được rút ra)");
      }

      const blockStates = data.block_states && typeof data.block_states === "object" ? data.block_states : {};
      const blockKeys = Object.keys(blockStates);
      if (blockKeys.length > 0) {
        lines.push("", "=== Trạng thái Octagon theo khối CFG ===");
        for (const bk of blockKeys.slice(0, 16)) {
          const bInvs = Array.isArray(blockStates[bk]) ? blockStates[bk] : [];
          lines.push(`  B${bk}: ${bInvs.length ? bInvs.slice(0, 6).join(" ; ") : "trống"}`);
        }
      }

      if (box) box.textContent = lines.join("\n");
    } catch (err) {
      if (badge) badge.textContent = "Lỗi kết nối";
      if (box) box.textContent = `Lỗi kết nối khi gọi /api/octagon: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          renderUltraCoverageChart(curve                 )       {
    const svg = document.getElementById("ultraCovChartSvg")                        ;
    if (!svg) return;
    const ns = "http://www.w3.org/2000/svg";
    while (svg.firstChild) svg.removeChild(svg.firstChild);

    const width = 860;
    const height = 220;
    svg.setAttribute("viewBox", `0 0 ${width} ${height}`);

    if (!curve || curve.length === 0) {
      const t = document.createElementNS(ns, "text");
      t.setAttribute("x", String(width / 2));
      t.setAttribute("y", String(height / 2));
      t.setAttribute("text-anchor", "middle");
      t.setAttribute("dominant-baseline", "middle");
      t.setAttribute("class", "cg-empty-text");
      t.textContent = 'Chưa có đường cong độ phủ. Bấm "Chạy Concolic Fuzzer" để vẽ biểu đồ.';
      svg.appendChild(t);
      return;
    }

    const isLight = document.documentElement.dataset.theme === "light";
    const gridCol = isLight ? "#dedad0" : "#2c2a26";
    const axisCol = isLight ? "#5e5c54" : "#9c9a91";
    const covCol = isLight ? "#c96442" : "#d97757";
    const smtCol = isLight ? "#4e7ca8" : "#6a9bcc";
    const crashCol = isLight ? "#c04134" : "#d95d4e";

    const padL = 48;
    const padR = 20;
    const padT = 18;
    const padB = 30;
    const plotW = width - padL - padR;
    const plotH = height - padT - padB;

    const defs = document.createElementNS(ns, "defs");
    const grad = document.createElementNS(ns, "linearGradient");
    grad.setAttribute("id", "ultraFlameGrad");
    grad.setAttribute("x1", "0");
    grad.setAttribute("y1", "0");
    grad.setAttribute("x2", "0");
    grad.setAttribute("y2", "1");
    const stop1 = document.createElementNS(ns, "stop");
    stop1.setAttribute("offset", "0%");
    stop1.setAttribute("stop-color", covCol);
    stop1.setAttribute("stop-opacity", isLight ? "0.34" : "0.42");
    const stop2 = document.createElementNS(ns, "stop");
    stop2.setAttribute("offset", "100%");
    stop2.setAttribute("stop-color", covCol);
    stop2.setAttribute("stop-opacity", "0.02");
    grad.appendChild(stop1);
    grad.appendChild(stop2);
    defs.appendChild(grad);
    svg.appendChild(defs);

    // Lưới ngang theo tỷ lệ 0% - 100%
    for (const pct of [0, 25, 50, 75, 100]) {
      const y = padT + plotH - (pct / 100) * plotH;
      const ln = document.createElementNS(ns, "line");
      ln.setAttribute("x1", String(padL));
      ln.setAttribute("y1", String(y));
      ln.setAttribute("x2", String(width - padR));
      ln.setAttribute("y2", String(y));
      ln.setAttribute("stroke", gridCol);
      ln.setAttribute("stroke-width", "1");
      if (pct > 0 && pct < 100) ln.setAttribute("stroke-dasharray", "3 3");
      svg.appendChild(ln);

      const lbl = document.createElementNS(ns, "text");
      lbl.setAttribute("x", String(padL - 8));
      lbl.setAttribute("y", String(y + 3));
      lbl.setAttribute("text-anchor", "end");
      lbl.setAttribute("fill", axisCol);
      lbl.setAttribute("font-size", "10");
      lbl.textContent = `${pct}%`;
      svg.appendChild(lbl);
    }

    const maxIter = Math.max(1, ...curve.map((p) => Number(p.iter || 0)));
    const xAt = (iter        , idx        )         => {
      if (curve.length === 1) return padL + plotW / 2;
      const ratio = maxIter > 0 ? iter / maxIter : idx / Math.max(1, curve.length - 1);
      return padL + Math.max(0, Math.min(1, ratio)) * plotW;
    };
    const yAt = (pct        )         => padT + plotH - (Math.max(0, Math.min(100, pct)) / 100) * plotH;

    // Nhãn trục X (vòng lặp)
    const tickCount = Math.min(5, curve.length);
    for (let t = 0; t <= tickCount; t++) {
      const iterVal = Math.round((maxIter * t) / Math.max(1, tickCount));
      const tx = padL + (plotW * t) / Math.max(1, tickCount);
      const xl = document.createElementNS(ns, "text");
      xl.setAttribute("x", String(tx));
      xl.setAttribute("y", String(height - 8));
      xl.setAttribute("text-anchor", "middle");
      xl.setAttribute("fill", axisCol);
      xl.setAttribute("font-size", "10");
      xl.textContent = `Vòng ${iterVal}`;
      svg.appendChild(xl);
    }

    // Dựng vùng phủ flame & đường cong độ phủ
    const pts = curve.map((p, idx) => ({
      x: xAt(Number(p.iter ?? idx), idx),
      y: yAt(Number(p.coverage_pct ?? 0)),
      raw: p,
    }));

    const lineD = pts.map((p, i) => `${i === 0 ? "M" : "L"} ${p.x.toFixed(1)} ${p.y.toFixed(1)}`).join(" ");
    const baseY = (padT + plotH).toFixed(1);
    const areaD = `${lineD} L ${pts[pts.length - 1].x.toFixed(1)} ${baseY} L ${pts[0].x.toFixed(1)} ${baseY} Z`;

    const area = document.createElementNS(ns, "path");
    area.setAttribute("d", areaD);
    area.setAttribute("fill", "url(#ultraFlameGrad)");
    svg.appendChild(area);

    const line = document.createElementNS(ns, "path");
    line.setAttribute("d", lineD);
    line.setAttribute("fill", "none");
    line.setAttribute("stroke", covCol);
    line.setAttribute("stroke-width", "2.4");
    line.setAttribute("stroke-linejoin", "round");
    svg.appendChild(line);

    // Đánh dấu bước nhảy nhánh SMT & mốc phát hiện Crash
    let prevEdges = -1;
    let prevCrashes = 0;
    for (const pt of pts) {
      const curEdges = Number(pt.raw.covered_edges ?? 0);
      const curCrashes = Number(pt.raw.crashes ?? 0);

      if (prevEdges >= 0 && curEdges > prevEdges) {
        const spike = document.createElementNS(ns, "line");
        spike.setAttribute("x1", pt.x.toFixed(1));
        spike.setAttribute("y1", baseY);
        spike.setAttribute("x2", pt.x.toFixed(1));
        spike.setAttribute("y2", pt.y.toFixed(1));
        spike.setAttribute("stroke", smtCol);
        spike.setAttribute("stroke-width", "1.4");
        spike.setAttribute("stroke-opacity", "0.7");
        spike.setAttribute("stroke-dasharray", "2 2");
        svg.appendChild(spike);

        const dot = document.createElementNS(ns, "circle");
        dot.setAttribute("cx", pt.x.toFixed(1));
        dot.setAttribute("cy", pt.y.toFixed(1));
        dot.setAttribute("r", "3.4");
        dot.setAttribute("fill", smtCol);
        const tip = document.createElementNS(ns, "title");
        tip.textContent = `Vòng ${pt.raw.iter}: độ phủ ${Number(pt.raw.coverage_pct).toFixed(1)}% (${curEdges} cạnh)`;
        dot.appendChild(tip);
        svg.appendChild(dot);
      }

      if (curCrashes > prevCrashes) {
        const marker = document.createElementNS(ns, "polygon");
        const cx = pt.x;
        const cy = pt.y;
        marker.setAttribute(
          "points",
          `${cx.toFixed(1)},${(cy - 6).toFixed(1)} ${(cx + 5).toFixed(1)},${cy.toFixed(1)} ${cx.toFixed(1)},${(cy + 6).toFixed(1)} ${(cx - 5).toFixed(1)},${cy.toFixed(1)}`
        );
        marker.setAttribute("fill", crashCol);
        marker.setAttribute("stroke", isLight ? "#faf9f5" : "#141413");
        marker.setAttribute("stroke-width", "1.2");
        const tip = document.createElementNS(ns, "title");
        tip.textContent = `Vòng ${pt.raw.iter}: phát hiện ${curCrashes} lỗi Crash (độ phủ ${Number(pt.raw.coverage_pct).toFixed(1)}%)`;
        marker.appendChild(tip);
        svg.appendChild(marker);
      }

      prevEdges = curEdges;
      prevCrashes = curCrashes;
    }
  }

          renderUltraCrashTable(crashes       , corpus       , errMsg        )       {
    const table = document.getElementById("ultraCrashTable")                           ;
    if (!table) return;
    const tbody = table.querySelector("tbody");
    if (!tbody) return;
    tbody.innerHTML = "";

    if (errMsg) {
      const tr = document.createElement("tr");
      tr.innerHTML = `<td colspan="4" class="empty-msg">${this.escapeHtml(errMsg)}</td>`;
      tbody.appendChild(tr);
      return;
    }

    if (!crashes.length && !corpus.length) {
      const tr = document.createElement("tr");
      tr.innerHTML = '<td colspan="4" class="empty-msg">Không tìm thấy lỗi Crash hoặc mẫu đầu vào mới nào.</td>';
      tbody.appendChild(tr);
      return;
    }

    for (const c of crashes.slice(0, 30)) {
      const tr = document.createElement("tr");
      const blocks = Array.isArray(c.trace_blocks) ? c.trace_blocks.map((b        ) => `B${b}`).join(" → ") : "";
      const detail = [c.error || "", blocks ? `Đường đi: ${blocks}` : ""].filter(Boolean).join(" | ");
      tr.innerHTML = `
        <td><span class="sev-pill sev-HIGH">${this.escapeHtml(String(c.kind || "CRASH"))}</span></td>
        <td><code>D${this.escapeHtml(String(c.line ?? "?"))}</code></td>
        <td><code>${this.escapeHtml(JSON.stringify(c.inputs || {}))}</code></td>
        <td>${this.escapeHtml(detail)}</td>
      `;
      tbody.appendChild(tr);
    }

    for (const item of corpus.slice(0, 20)) {
      const tr = document.createElement("tr");
      const srcTag = String(item.source || "seed");
      const st = String(item.status || "ok");
      const newEdges = Number(item.new_edges ?? 0);
      tr.innerHTML = `
        <td><span class="sev-pill sev-MEDIUM">${this.escapeHtml(srcTag)}</span></td>
        <td><code>+${newEdges} cạnh</code></td>
        <td><code>${this.escapeHtml(JSON.stringify(item.inputs || {}))}</code></td>
        <td><code>${this.escapeHtml(st)}</code> | kết quả=${this.escapeHtml(JSON.stringify(item.return_value))}</td>
      `;
      tbody.appendChild(tr);
    }
  }

          bindWasmDropZone()       {
    const zone = $("wasmDropZone");
    const fileInput = $                  ("wasmFileInput");
    if (!zone || !fileInput) return;

    zone.addEventListener("click", () => fileInput.click());
    zone.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        fileInput.click();
      }
    });

    const prevent = (ev       ) => {
      ev.preventDefault();
      ev.stopPropagation();
    };
    ["dragenter", "dragover"].forEach((evt) => {
      zone.addEventListener(evt, (ev) => {
        prevent(ev);
        zone.classList.add("drag-over");
      });
    });
    ["dragleave", "drop"].forEach((evt) => {
      zone.addEventListener(evt, (ev) => {
        prevent(ev);
        zone.classList.remove("drag-over");
      });
    });

    zone.addEventListener("drop", (ev           ) => {
      const file = ev.dataTransfer?.files?.[0];
      if (file) this.loadLocalWasmFile(file);
    });

    fileInput.addEventListener("change", () => {
      const file = fileInput.files?.[0];
      if (file) this.loadLocalWasmFile(file);
    });
  }

          bytesToBase64(bytes            )         {
    let binary = "";
    const chunk = 0x8000;
    for (let i = 0; i < bytes.length; i += chunk) {
      const slice = bytes.subarray(i, Math.min(i + chunk, bytes.length));
      let part = "";
      for (let j = 0; j < slice.length; j++) {
        part += String.fromCharCode(slice[j]);
      }
      binary += part;
    }
    return btoa(binary);
  }

          loadLocalWasmFile(file      )       {
    const status = $("wasmFileStatus");
    if (status) status.textContent = `Đang đọc tệp "${file.name}" (${file.size} byte)...`;
    const reader = new FileReader();
    reader.onload = () => {
      const buf = reader.result;
      if (buf instanceof ArrayBuffer) {
        this.uploadedWasmBase64 = this.bytesToBase64(new Uint8Array(buf));
        this.uploadedWasmName = file.name;
        if (status) {
          status.textContent = `Đã nạp tệp cục bộ: ${file.name} (${buf.byteLength} byte). Bấm "Phân tích tệp .wasm" để chạy.`;
        }
      }
    };
    reader.onerror = () => {
      this.uploadedWasmBase64 = "";
      this.uploadedWasmName = "";
      if (status) status.textContent = `Không thể đọc tệp "${file.name}".`;
    };
    reader.readAsArrayBuffer(file);
  }

          clearWasmUpload()       {
    this.uploadedWasmBase64 = "";
    this.uploadedWasmName = "";
    const fileInput = $                  ("wasmFileInput");
    if (fileInput) fileInput.value = "";
    const status = $("wasmFileStatus");
    if (status) {
      status.textContent = "Đã chuyển về chế độ mô-đun mẫu. Chọn mô-đun bên dưới rồi bấm Phân tích tệp .wasm.";
    }
  }

          async loadWasmDemos()                {
    const sel = $                   ("wasmDemoSelect");
    if (!sel) return;
    try {
      const res = await fetch("/api/wasm-demos");
      if (!res.ok) return;
      const raw = await res.json();
      const demosObj = raw && typeof raw.demos === "object" && !Array.isArray(raw.demos) ? raw.demos : raw;
      if (!demosObj || typeof demosObj !== "object") return;

      const entries = Object.entries(demosObj).filter(([k, v]) => k !== "ok" && v && typeof v === "object");
      if (!entries.length) return;

      const prev = sel.value;
      sel.innerHTML = "";
      for (const [name, meta] of entries) {
        const opt = document.createElement("option");
        opt.value = name;
        const desc = String((meta       ).description || (meta       ).title || name);
        opt.textContent = `${name} — ${desc}`;
        sel.appendChild(opt);
      }
      if (prev && Array.from(sel.options).some((o) => o.value === prev)) {
        sel.value = prev;
      }
      this.wasmDemosLoaded = true;
    } catch {
      // Giữ danh sách mẫu mặc định nếu API chưa sẵn sàng
    }
  }

          async inspectWasmUI()                {
    const badge = $("wasmInspectBadge");
    const metaBox = $("wasmMetaBox");
    const ssaViewer = $("wasmSsaViewer");
    const bugsBox = $("wasmBugsBox");
    const btn = $                   ("btnInspectWasm");
    const demoSel = $                   ("wasmDemoSelect");

    const payload                          = this.uploadedWasmBase64
      ? { wasm_base64: this.uploadedWasmBase64, module_name: this.uploadedWasmName || "upload.wasm" }
      : { demo_name: demoSel?.value || "mem_oob_and_div" };

    if (btn) btn.disabled = true;
    if (badge) badge.textContent = "Đang giải mã .wasm...";
    if (metaBox) metaBox.textContent = "Đang phân tích header nhị phân WASM, nâng stack bytecode lên Unified SSA IR và chạy DPLL(T)...";

    try {
      const res = await fetch("/api/wasm-inspect", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (badge) badge.textContent = "Lỗi .wasm";
        const errTxt = data.error || data.summary || (data.parse_errors || []).join("\n") || "Tệp .wasm không hợp lệ.";
        if (metaBox) metaBox.textContent = `Lỗi phân tích WebAssembly: ${errTxt}`;
        if (ssaViewer) ssaViewer.textContent = "// Không thể nâng SSA IR từ mô-đun này.";
        if (bugsBox) bugsBox.textContent = errTxt;
        return;
      }

      const secs = Array.isArray(data.sections)
        ? data.sections.map((s     ) => (typeof s === "string" ? s : `${s.name || s.id}(${s.size ?? "?"}B)`)).join(", ")
        : "";
      const exps = Array.isArray(data.exports)
        ? data.exports.map((e     ) => (typeof e === "string" ? e : `${e.name}(${e.kind || "fn"})`)).join(", ")
        : "";
      const funcs = Array.isArray(data.functions) ? data.functions : [];
      const totalBugs = Number(data.total_bugs ?? 0);

      if (badge) badge.textContent = `${data.byte_size ?? 0}B | ${funcs.length} hàm | ${totalBugs} lỗi`;
      if (metaBox) {
        metaBox.textContent = [
          `Mô-đun   : ${data.module_name || "?"} | Phiên bản WASM: v${data.wasm_version ?? 1} | Kích thước: ${data.byte_size ?? 0} byte | Bộ nhớ: ${data.memory_pages ?? 0} trang`,
          `Phân đoạn: ${secs || "không có"}`,
          `Xuất khẩu: ${exps || "không có"}`,
          `Tóm tắt  : ${data.summary || ""}`,
        ].join("\n");
      }

      const ssaChunks           = [];
      const bugLines           = [];
      for (const fn of funcs) {
        ssaChunks.push(
          `; === Hàm WASM: ${fn.name} (${Array.isArray(fn.params) ? fn.params.join(", ") : ""}) | Khối: ${fn.blocks ?? "?"} | Lệnh: ${fn.instructions ?? "?"} ===\n${fn.ssa_text || ""}`
        );
        const cxList = Array.isArray(fn.counterexamples) ? fn.counterexamples : [];
        const findList = Array.isArray(fn.findings) ? fn.findings : [];
        if (cxList.length > 0) {
          for (const c of cxList) {
            bugLines.push(
              `[${c.severity || "CRITICAL"}] ${fn.name} :: ${c.kind} (Dòng ${c.line ?? "?"})\n  Đầu vào gây lỗi: ${JSON.stringify(c.inputs || {})}\n  Mô tả: ${c.description || ""}`
            );
          }
        }
        for (const f of findList) {
          bugLines.push(`[Tĩnh/${f.severity || "HIGH"}] ${fn.name} :: ${f.kind} — ${f.message || ""}`);
        }
      }

      if (ssaViewer) {
        ssaViewer.textContent = ssaChunks.join("\n\n") || "// Mô-đun không chứa thân hàm nào.";
      }
      if (bugsBox) {
        bugsBox.textContent = bugLines.join("\n\n") || "Không phát hiện lỗi tràn bộ nhớ hay chia cho 0 trên mô-đun WASM này.";
      }
    } catch (err) {
      if (badge) badge.textContent = "Lỗi kết nối";
      if (metaBox) metaBox.textContent = `Lỗi kết nối khi gọi /api/wasm-inspect: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          applyCrossPreset(preset                                 )       {
    const oldCode = $                     ("crossOldCode");
    const newCode = $                     ("crossNewCode");
    const oldLang = $                   ("crossOldLang");
    const newLang = $                   ("crossNewLang");
    if (!oldCode || !newCode || !oldLang || !newLang) return;

    oldLang.value = "python";
    newLang.value = "c";
    if (preset === "overflow") {
      oldCode.value = SAMPLE_CROSS_OVERFLOW_PY;
      newCode.value = SAMPLE_CROSS_OVERFLOW_C;
    } else if (preset === "negdiv") {
      oldCode.value = SAMPLE_CROSS_NEGDIV_PY;
      newCode.value = SAMPLE_CROSS_NEGDIV_C;
    } else {
      oldCode.value = SAMPLE_CROSS_EQUIV_PY;
      newCode.value = SAMPLE_CROSS_EQUIV_C;
    }
  }

          setCrossEquivBadge(text        , variant                                                   )       {
    const badge = $("crossEquivBadge");
    if (!badge) return;
    badge.textContent = text;
    badge.className = variant ? `badge shield-badge ${variant}` : "badge shield-badge";
  }

          async runCrossEquivUI()                {
    const old_code = $                     ("crossOldCode")?.value || "";
    const new_code = $                     ("crossNewCode")?.value || "";
    const old_lang = $                   ("crossOldLang")?.value || "python";
    const new_lang = $                   ("crossNewLang")?.value || "c";
    const resBox = $("crossEquivResult");
    const btn = $                   ("btnRunCrossEquiv");

    if (btn) btn.disabled = true;
    this.setCrossEquivBadge("Đang kiểm chứng...", "");
    if (resBox) resBox.textContent = `Đang so sánh ngữ nghĩa xuyên ngôn ngữ (${old_lang} ↔ ${new_lang}) bằng Unified SSA IR & DPLL(T)...`;

    try {
      const res = await fetch("/api/cross-equiv", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ old_code, new_code, old_lang, new_lang }),
      });
      const data = await res.json();
      const status = String(data.status || "ERROR");
      const divKind = String(data.divergence_kind || "");

      if (!res.ok || status === "ERROR") {
        this.setCrossEquivBadge("ERROR", "status-fail");
        if (resBox) resBox.textContent = `Lỗi kiểm chứng xuyên ngôn ngữ: ${data.error || data.summary || "Không thể phân tích mã nguồn."}`;
        return;
      }

      if (data.equivalent || status === "EQUIVALENT") {
        this.setCrossEquivBadge("EQUIVALENT", "status-ok");
      } else {
        this.setCrossEquivBadge(divKind || status, "status-fail");
      }

      const lines = [
        `Trạng thái : ${status} ${divKind ? `| Loại sai khác: ${divKind}` : "(Không sai khác ngữ nghĩa)"}`,
        `So sánh    : ${data.old_function || "?"} (${data.old_language || old_lang})  ↔  ${data.new_function || "?"} (${data.new_language || new_lang})`,
        `Kết luận   : ${data.summary || ""}`,
        `Thống kê   : ${data.paths_checked ?? 0} cặp đường chạy | ${data.smt_queries ?? 0} truy vấn DPLL(T)`,
      ];
      if (data.counterexample) {
        const cx = data.counterexample;
        lines.push("", "=== Phản ví dụ sai khác xuyên ngôn ngữ ===");
        lines.push(`Đầu vào cụ thể       : ${JSON.stringify(cx.inputs || {})}`);
        lines.push(`Kết quả ngôn ngữ 1   : ${JSON.stringify(cx.old_result ?? cx.old_output)}`);
        lines.push(`Kết quả ngôn ngữ 2   : ${JSON.stringify(cx.new_result ?? cx.new_output)}`);
        if (cx.reason) lines.push(`Nguyên nhân kỹ thuật : ${cx.reason}`);
      }
      if (resBox) resBox.textContent = lines.join("\n");
    } catch (err) {
      this.setCrossEquivBadge("ERROR", "status-fail");
      if (resBox) resBox.textContent = `Lỗi kết nối khi gọi /api/cross-equiv: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          async runSolverTraceUI()                {
    this.stopSolverTracePlay();
    const srcSel = $                   ("solverTraceSourceSelect")?.value || "ultraFuzz";
    const code =
      srcSel === "pcpSource"
        ? $                     ("pcpSourceInput")?.value || ""
        : $                     ("ultraFuzzCode")?.value || "";
    const language =
      srcSel === "pcpSource"
        ? $                   ("pcpLangSelect")?.value || "python"
        : $                   ("ultraFuzzLang")?.value || "python";

    const detail = $("traceStepDetail");
    const btn = $                   ("btnRunSolverTrace");
    if (btn) btn.disabled = true;
    if (detail) detail.textContent = "Đang ghi vết từng bước quyết định, lan truyền và xung đột của bộ giải DPLL(T)...";

    try {
      const res = await fetch("/api/solver-trace", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ code, language, max_paths: 32 }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        this.solverTraceSteps = [];
        this.renderSolverTraceStep(0);
        if (detail) detail.textContent = `Lỗi ghi vết DPLL(T): ${data.error || data.summary || "Không thể phân tích mã nguồn."}`;
        return;
      }

      this.solverTraceSteps = Array.isArray(data.solver_steps) ? data.solver_steps : [];
      const slider = $                  ("traceStepSlider");
      if (slider) {
        slider.min = "0";
        slider.max = String(Math.max(0, this.solverTraceSteps.length - 1));
        slider.value = "0";
      }

      const st = data.stats || {};
      const statsRow = $("traceStatsRow");
      if (statsRow) {
        statsRow.innerHTML = [
          `<span class="badge">Truy vấn: ${Number(st.queries ?? 0)}</span>`,
          `<span class="badge">Quyết định: ${Number(st.decisions ?? 0)}</span>`,
          `<span class="badge">Lan truyền: ${Number(st.propagations ?? 0)}</span>`,
          `<span class="badge">Xung đột: ${Number(st.conflicts ?? 0)}</span>`,
          `<span class="badge">Mệnh đề học: ${Number(st.learned_clauses ?? 0)}</span>`,
          `<span class="badge">SAT / UNSAT: ${Number(st.sat ?? 0)} / ${Number(st.unsat ?? 0)}</span>`,
        ].join("");
      }

      this.renderSolverTraceStep(0);
      this.renderIrTimelineTable(Array.isArray(data.ir_timeline) ? data.ir_timeline : []);
    } catch (err) {
      if (detail) detail.textContent = `Lỗi kết nối khi gọi /api/solver-trace: ${String(err)}`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          stepSolverTrace(delta        )       {
    if (!this.solverTraceSteps.length) return;
    this.stopSolverTracePlay();
    const next = Math.max(0, Math.min(this.solverTraceSteps.length - 1, this.solverTraceIndex + delta));
    this.renderSolverTraceStep(next);
  }

          toggleSolverTracePlay()       {
    const btn = $("btnTracePlay");
    if (this.solverTraceTimer !== null) {
      this.stopSolverTracePlay();
      return;
    }
    if (!this.solverTraceSteps.length) return;
    if (this.solverTraceIndex >= this.solverTraceSteps.length - 1) {
      this.renderSolverTraceStep(0);
    }
    if (btn) btn.textContent = "Tạm dừng";
    this.solverTraceTimer = window.setInterval(() => {
      if (this.solverTraceIndex >= this.solverTraceSteps.length - 1) {
        this.stopSolverTracePlay();
        return;
      }
      this.renderSolverTraceStep(this.solverTraceIndex + 1);
    }, 450);
  }

          stopSolverTracePlay()       {
    if (this.solverTraceTimer !== null) {
      clearInterval(this.solverTraceTimer);
      this.solverTraceTimer = null;
    }
    const btn = $("btnTracePlay");
    if (btn) btn.textContent = "Tự động chạy";
  }

          renderSolverTraceStep(idx        )       {
    const badge = $("traceStepBadge");
    const slider = $                  ("traceStepSlider");
    const detailBox = $("traceStepDetail");

    if (!this.solverTraceSteps.length) {
      this.solverTraceIndex = 0;
      if (badge) badge.textContent = "Bước 0/0";
      if (slider) {
        slider.max = "0";
        slider.value = "0";
      }
      if (detailBox) detailBox.textContent = "Chưa có bước ghi vết DPLL(T) nào.";
      return;
    }

    this.solverTraceIndex = Math.max(0, Math.min(this.solverTraceSteps.length - 1, idx));
    const st = this.solverTraceSteps[this.solverTraceIndex];
    const phase = String(st.phase || "QUERY_START").toUpperCase();
    const safePhase = phase.replace(/[^A-Z0-9_]/g, "");

    if (badge) badge.textContent = `Bước ${this.solverTraceIndex + 1}/${this.solverTraceSteps.length} (${phase})`;
    if (slider) slider.value = String(this.solverTraceIndex);

    if (detailBox) {
      const assignStr = st.assignment && Object.keys(st.assignment).length > 0
        ? JSON.stringify(st.assignment)
        : "{}";
      const learnedHtml = st.learned_clause
        ? `<div><strong>Mệnh đề học được:</strong> <code>${this.escapeHtml(String(st.learned_clause))}</code></div>`
        : "";
      const conflictHtml = st.conflict
        ? `<div><strong>Xung đột:</strong> <code>${this.escapeHtml(String(st.conflict))}</code></div>`
        : "";

      detailBox.innerHTML = `
        <div class="trace-step-head">
          <span class="phase-pill phase-${safePhase}">${this.escapeHtml(phase)}</span>
          <span class="badge">Bước #${this.escapeHtml(String(st.step ?? this.solverTraceIndex + 1))}</span>
          <span class="badge">Truy vấn #${this.escapeHtml(String(st.query_id ?? 1))}</span>
        </div>
        <div><strong>Chi tiết:</strong> ${this.escapeHtml(String(st.detail || ""))}</div>
        <div><strong>Phép gán hiện tại:</strong> <code>${this.escapeHtml(assignStr)}</code></div>
        ${learnedHtml}
        ${conflictHtml}
      `;
    }
  }

          renderIrTimelineTable(blocks                       )       {
    const table = document.getElementById("traceIrTimeline")                           ;
    if (!table) return;
    const tbody = table.querySelector("tbody");
    if (!tbody) return;
    tbody.innerHTML = "";

    if (!blocks.length) {
      const tr = document.createElement("tr");
      tr.innerHTML = '<td colspan="5" class="empty-msg">Không có khối SSA IR nào trong dòng thời gian.</td>';
      tbody.appendChild(tr);
      return;
    }

    for (const b of blocks.slice(0, 40)) {
      const insts = Array.isArray(b.instructions) ? b.instructions.slice(0, 6).join("\n") : "";
      const ivEntries = b.intervals && typeof b.intervals === "object"
        ? Object.entries(b.intervals).slice(0, 6).map(([k, v]) => `${k}: ${v}`).join("\n")
        : "";
      const octInvs = Array.isArray(b.octagon_invariants) ? b.octagon_invariants.slice(0, 6).join("\n") : "";
      const edges = Array.isArray(b.outgoing_edges)
        ? b.outgoing_edges.map((e     ) => (typeof e === "object" ? `B${e.target ?? "?"}(${e.kind || ""})` : String(e))).join(", ")
        : "";

      const tr = document.createElement("tr");
      tr.innerHTML = `
        <td><strong>B${this.escapeHtml(String(b.block_id))}</strong><br/><small>${this.escapeHtml(String(b.label || ""))}</small></td>
        <td><code style="white-space:pre-wrap">${this.escapeHtml(insts || "(trống)")}</code></td>
        <td><code style="white-space:pre-wrap">${this.escapeHtml(ivEntries || "—")}</code></td>
        <td><code style="white-space:pre-wrap">${this.escapeHtml(octInvs || "—")}</code></td>
        <td><code>${this.escapeHtml(edges || "EXIT")}</code></td>
      `;
      tbody.appendChild(tr);
    }
  }

          setPcpBadge(text        , variant                                                   )       {
    const badge = $("pcpStatusBadge");
    if (!badge) return;
    badge.textContent = text;
    badge.className = variant ? `badge shield-badge ${variant}` : "badge shield-badge";
  }

          async buildPcpUI()                {
    const code = $                     ("pcpSourceInput")?.value || "";
    const language = $                   ("pcpLangSelect")?.value || "python";
    const hashBox = $("pcpHashesBox");
    const pocViewer = $("pcpPocViewer");
    const verifyBox = $("pcpVerifyBox");
    const btnBuild = $                   ("btnBuildPcp");
    const btnVerify = $                   ("btnVerifyPcp");
    const btnTamper = $                   ("btnTamperTestPcp");
    const btnDownload = $                   ("btnDownloadPcp");

    this.lastPcpBundle = null;
    if (btnVerify) btnVerify.disabled = true;
    if (btnTamper) btnTamper.disabled = true;
    if (btnDownload) btnDownload.disabled = true;
    if (btnBuild) btnBuild.disabled = true;
    this.setPcpBadge("Đang tạo PCP...", "");
    if (hashBox) hashBox.textContent = "Đang tổng hợp bản vá CEGIS, sinh PoC chạy ngay và tính chuỗi băm SHA-256...";

    try {
      const res = await fetch("/api/pcp/build", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ code, language, max_iterations: 8 }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false || data.status === "ERROR") {
        this.setPcpBadge("ERROR", "status-fail");
        if (hashBox) hashBox.textContent = `Lỗi tạo gói PCP: ${data.error || data.summary || "Không thể đóng gói chứng chỉ PCP."}`;
        if (pocViewer) pocViewer.textContent = "// Không tạo được PoC do lỗi phân tích.";
        return;
      }

      this.lastPcpBundle = data;
      if (btnVerify) btnVerify.disabled = false;
      if (btnTamper) btnTamper.disabled = false;
      if (btnDownload) btnDownload.disabled = false;

      const status = String(data.status || "VERIFIED_PCP");
      this.setPcpBadge(
        status,
        status === "VERIFIED_PCP" ? "status-ok" : status === "ALREADY_CLEAN" ? "status-clean" : "status-fail"
      );

      const h = data.hashes || {};
      const pr = data.proof || {};
      if (hashBox) {
        hashBox.textContent = [
          `Gói PCP  : ${data.schema_version || "hyperion.pcp/1.0"} | Hàm: ${data.function || "?"} (${data.language || language})`,
          `Bằng chứng: Lỗi ${pr.bugs_before ?? 0} → ${pr.bugs_after ?? 0} | Ca an toàn: ${pr.safe_cases_preserved ?? 0}/${pr.safe_cases_checked ?? 0} | Điểm đột biến: ${pr.mutation_score_before ?? 0}% → ${pr.mutation_score_after ?? 0}%`,
          `source_sha256       : ${h.source_sha256 || "?"}`,
          `patched_sha256      : ${h.patched_sha256 || "?"}`,
          `diff_sha256         : ${h.diff_sha256 || "?"}`,
          `proof_payload_sha256: ${h.proof_payload_sha256 || "?"}`,
          `bundle_sha256       : ${h.bundle_sha256 || "?"}`,
        ].join("\n");
      }

      const pocs = Array.isArray(data.pocs) ? data.pocs : [];
      if (pocViewer) {
        if (pocs.length > 0) {
          const p0 = pocs[0];
          pocViewer.textContent = [
            `# PoC #1: ${p0.bug_kind || "BUG"} (Dòng ${p0.line ?? "?"}) | Lệnh chạy: ${p0.run_command || p0.filename || ""}`,
            `# Đầu vào kích hoạt: ${JSON.stringify(p0.inputs || {})}`,
            "",
            String(p0.poc_code || ""),
          ].join("\n");
        } else {
          pocViewer.textContent = "// Không có lỗi ban đầu nên không cần sinh kịch bản PoC tái hiện.";
        }
      }

      if (verifyBox) {
        verifyBox.textContent = `${data.summary || "Đã tạo gói PCP thành công."}\nBấm "Kiểm tra chữ ký PCP" để kiểm chứng độc lập hoặc "Thử giả mạo bản vá" để kiểm thử chống giả mạo.`;
      }
    } catch (err) {
      this.setPcpBadge("ERROR", "status-fail");
      if (hashBox) hashBox.textContent = `Lỗi kết nối khi gọi /api/pcp/build: ${String(err)}`;
    } finally {
      if (btnBuild) btnBuild.disabled = false;
    }
  }

          async verifyPcpUI(simulateTamper         )                {
    if (!this.lastPcpBundle) return;
    const verifyBox = $("pcpVerifyBox");
    const btnVerify = $                   ("btnVerifyPcp");
    const btnTamper = $                   ("btnTamperTestPcp");

    const bundleToSend = JSON.parse(JSON.stringify(this.lastPcpBundle));
    if (simulateTamper) {
      const origPatched = String(bundleToSend.patched_code || "");
      bundleToSend.patched_code = `${origPatched}\n# GIA_MAO_BAN_VA_TRAI_PHEP\n`;
    }

    if (btnVerify) btnVerify.disabled = true;
    if (btnTamper) btnTamper.disabled = true;
    if (verifyBox) {
      verifyBox.textContent = simulateTamper
        ? "Đang gửi bản sao PCP bị giả mạo patched_code tới bộ thẩm định độc lập..."
        : "Đang thẩm định độc lập 5 mã băm SHA-256 và chạy lại DPLL(T) trên mã đã vá...";
    }

    try {
      const res = await fetch("/api/pcp/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ bundle: bundleToSend }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (verifyBox) verifyBox.textContent = `Lỗi kiểm tra chữ ký PCP: ${data.error || data.summary || "Không thể xác minh."}`;
        return;
      }

      const isValid = Boolean(data.valid);
      const tampered = Array.isArray(data.tampered_fields) ? data.tampered_fields : [];
      const checks = Array.isArray(data.checks) ? data.checks : [];

      this.setPcpBadge(
        isValid ? "CHỮ KÝ HỢP LỆ" : "PHÁT HIỆN GIẢ MẠO",
        isValid ? "status-ok" : "status-fail"
      );

      const lines = [
        `Chế độ kiểm tra  : ${simulateTamper ? "Mô phỏng giả mạo bản vá (Tamper Test)" : "Thẩm định gói PCP nguyên bản"}`,
        `Kết quả xác minh : ${isValid ? "HỢP LỆ (TOÀN VẸN 100%)" : "KHÔNG HỢP LỆ / BỊ GIẢ MẠO"}`,
        `Lỗi sau tái kiểm : ${data.reverify_bugs_after ?? 0}`,
        `Trường bị sửa đổi: ${tampered.length ? tampered.join(", ") : "không có"}`,
        `Tóm tắt          : ${data.summary || ""}`,
      ];
      if (checks.length > 0) {
        lines.push("", "=== Nhật ký kiểm tra chi tiết ===");
        for (const ck of checks) {
          lines.push(`  [${ck.passed ? "ĐẠT" : "LỖI"}] ${ck.name || "check"}: ${ck.detail || ""}`);
        }
      }
      if (verifyBox) verifyBox.textContent = lines.join("\n");
    } catch (err) {
      if (verifyBox) verifyBox.textContent = `Lỗi kết nối khi gọi /api/pcp/verify: ${String(err)}`;
    } finally {
      if (btnVerify) btnVerify.disabled = false;
      if (btnTamper) btnTamper.disabled = false;
    }
  }

          downloadPcpUI()       {
    if (!this.lastPcpBundle) return;
    const fnName = String(this.lastPcpBundle.function || "bundle").replace(/[^a-zA-Z0-9_-]/g, "_");
    const blob = new Blob([JSON.stringify(this.lastPcpBundle, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `hyperion-pcp-${fnName}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }

          async refreshArenaAll()                {
    this.ultraArenaLoaded = true;
    await Promise.all([this.refreshArenaMatches(), this.refreshArenaLeaderboard()]);
  }

          parseArenaEvents(m                )                   {
    if (Array.isArray(m.events)) return m.events;
    if (typeof m.events_json === "string" && m.events_json.trim()) {
      try {
        const parsed = JSON.parse(m.events_json);
        return Array.isArray(parsed) ? parsed : [];
      } catch {
        return [];
      }
    }
    return [];
  }

          async refreshArenaMatches()                {
    try {
      const res = await fetch("/api/arena/matches");
      if (!res.ok) return;
      const data = await res.json();
      const matches                   = Array.isArray(data.matches) ? data.matches : Array.isArray(data) ? data : [];
      this.arenaMatches = matches;

      if (this.activeArenaMatchId === null && matches.length > 0) {
        this.activeArenaMatchId = matches[0].id;
      }
      const active = matches.find((m) => m.id === this.activeArenaMatchId) || matches[0] || null;
      if (active) {
        this.activeArenaMatchId = active.id;
        this.renderActiveArenaMatch(active);
      }
      this.renderArenaMatchList(matches);
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

          async refreshArenaLeaderboard()                {
    try {
      const res = await fetch("/api/arena/leaderboard");
      if (!res.ok) return;
      const data = await res.json();
      const rows = Array.isArray(data.leaderboard) ? data.leaderboard : Array.isArray(data) ? data : [];
      const table = document.getElementById("arenaLeaderboardTable")                           ;
      if (!table) return;
      const tbody = table.querySelector("tbody");
      if (!tbody) return;
      tbody.innerHTML = "";

      if (!rows.length) {
        const tr = document.createElement("tr");
        tr.innerHTML = '<td colspan="6" class="empty-msg">Chưa có đặc vụ nào thi đấu trên bảng xếp hạng ELO.</td>';
        tbody.appendChild(tr);
        return;
      }

      rows.forEach((a     , idx        ) => {
        const role = String(a.role || "unknown").toUpperCase();
        const roleCls = role.includes("RED") ? "role-pill-red" : "role-pill-blue";
        const tr = document.createElement("tr");
        tr.innerHTML = `
          <td>#${idx + 1}</td>
          <td><strong>${this.escapeHtml(String(a.agent_name || a.agent || "?"))}</strong></td>
          <td><span class="sev-pill ${roleCls}">${this.escapeHtml(role)}</span></td>
          <td><code>${Math.round(Number(a.elo ?? 1200))}</code></td>
          <td><code>${Number(a.wins ?? 0)}/${Number(a.losses ?? 0)}/${Number(a.draws ?? 0)}</code></td>
          <td><code>${Number(a.attacks_landed ?? 0)} / ${Number(a.patches_verified ?? 0)}</code></td>
        `;
        tbody.appendChild(tr);
      });
    } catch {
      // Bỏ qua lỗi mạng tạm thời
    }
  }

          renderArenaMatchList(matches                  )       {
    const list = $("arenaMatchList");
    if (!list) return;
    if (!matches.length) {
      list.innerHTML = '<div class="empty-msg">Chưa có trận đấu nào được lưu trong SQLite.</div>';
      return;
    }
    list.innerHTML = "";
    for (const m of matches.slice(0, 20)) {
      const item = document.createElement("div");
      item.className = `arena-match-item ${m.id === this.activeArenaMatchId ? "active" : ""}`;
      item.innerHTML = `
        <div>
          <div class="arena-match-title">#${this.escapeHtml(String(m.id))} — ${this.escapeHtml(String(m.title || m.fn_name || "Trận đấu"))}</div>
          <div class="arena-match-sub">${this.escapeHtml(String(m.language || "python"))} | Vòng ${Number(m.rounds ?? 0)} | ${this.escapeHtml(String(m.status || "OPEN"))}</div>
        </div>
        <span class="badge">R ${Number(m.red_score ?? 0)} — ${Number(m.blue_score ?? 0)} B</span>
      `;
      item.addEventListener("click", () => {
        this.activeArenaMatchId = m.id;
        this.renderActiveArenaMatch(m);
        this.renderArenaMatchList(this.arenaMatches);
      });
      list.appendChild(item);
    }
  }

          renderActiveArenaMatch(m                )       {
    const stBadge = $("arenaMatchStatus");
    const scorePill = $("arenaScorePill");
    const box = $("arenaTimelineBox");

    if (stBadge) {
      stBadge.textContent = `#${m.id} • ${m.status || "OPEN"}${m.verified_release ? " (ĐÃ KIỂM CHỨNG)" : ""}`;
    }
    if (scorePill) {
      scorePill.textContent = `Red ${Number(m.red_score ?? 0)} — ${Number(m.blue_score ?? 0)} Blue`;
    }
    if (!box) return;

    const events = this.parseArenaEvents(m);
    const cards           = [
      `<div class="arena-event arena-event-referee">
        <div class="arena-event-head">
          <strong>Trận #${this.escapeHtml(String(m.id))}: ${this.escapeHtml(String(m.title || ""))}</strong>
          <span class="badge">${this.escapeHtml(String(m.fn_name || "?"))} (${this.escapeHtml(String(m.language || "python"))})</span>
        </div>
        <div class="arena-event-meta">Red: ${this.escapeHtml(String(m.red_agent || "Red-Auto"))} | Blue: ${this.escapeHtml(String(m.blue_agent || "Blue-CEGIS"))} | Số vòng: ${Number(m.rounds ?? 0)}</div>
      </div>`,
    ];

    for (const ev of events) {
      const roleRaw = String(ev.side || ev.role || ev.action || ev.kind || ev.type || "referee").toLowerCase();
      const cls = roleRaw.includes("red") || roleRaw.includes("attack")
        ? "arena-event-red"
        : roleRaw.includes("blue") || roleRaw.includes("defen") || roleRaw.includes("patch")
          ? "arena-event-blue"
          : "arena-event-referee";
      const actor = String(ev.agent || ev.actor || ev.side || ev.role || "Trọng tài");
      const title = [ev.action || ev.kind || ev.type || "SỰ KIỆN", ev.verdict || ""].filter(Boolean).join(" • ");
      const desc = String(ev.detail || ev.summary || ev.note || ev.verdict || "");
      const extras           = [];
      if (ev.round !== undefined) extras.push(`Vòng ${ev.round}`);
      if (ev.defect_kind) extras.push(`${ev.defect_kind}${ev.line ? `@D${ev.line}` : ""}`);
      if (ev.inputs) extras.push(`Đầu vào: ${JSON.stringify(ev.inputs)}`);
      const pcpHash = ev.pcp_sha256 || ev.pcp_hash || "";
      if (pcpHash) extras.push(`PCP: ${String(pcpHash).slice(0, 16)}…`);
      if (ev.red_elo !== undefined && ev.blue_elo !== undefined) {
        extras.push(`ELO R:${Math.round(Number(ev.red_elo))} / B:${Math.round(Number(ev.blue_elo))}`);
      } else if (ev.elo_delta !== undefined) {
        extras.push(`ELO: ${Number(ev.elo_delta) >= 0 ? "+" : ""}${ev.elo_delta}`);
      }

      cards.push(`
        <div class="arena-event ${cls}">
          <div class="arena-event-head">
            <strong>${this.escapeHtml(actor)}</strong>
            <span class="badge">${this.escapeHtml(title)}</span>
          </div>
          <div>${this.escapeHtml(desc)}</div>
          ${extras.length ? `<div class="arena-event-meta">${this.escapeHtml(extras.join(" | "))}</div>` : ""}
        </div>
      `);
    }

    if (events.length === 0) {
      cards.push('<div class="empty-msg">Trận đấu mới mở. Bấm "Chạy 1 vòng tự động Red vs Blue" hoặc điều khiển từng phe ở trên.</div>');
    }

    box.innerHTML = cards.join("");
  }

          async createArenaMatchUI()                {
    const title = ($                  ("arenaTitleInput")?.value || "Trận đấu HYPERION").trim();
    const code = $                     ("arenaCodeInput")?.value || "";
    const language = $                   ("arenaLangSelect")?.value || "python";
    const btn = $                   ("btnArenaCreate");
    const box = $("arenaTimelineBox");

    if (btn) btn.disabled = true;
    try {
      const res = await fetch("/api/arena/create", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ title, code, language }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (box) box.innerHTML = `<div class="empty-msg">Lỗi khởi tạo trận đấu: ${this.escapeHtml(String(data.error || data.summary || "Không thể tạo trận."))}</div>`;
        return;
      }
      const match                 = data.match || data;
      if (match && typeof match.id === "number") {
        this.activeArenaMatchId = match.id;
        this.renderActiveArenaMatch(match);
      }
      await this.refreshArenaAll();
    } catch (err) {
      if (box) box.innerHTML = `<div class="empty-msg">Lỗi kết nối khi gọi /api/arena/create: ${this.escapeHtml(String(err))}</div>`;
    } finally {
      if (btn) btn.disabled = false;
    }
  }

          async runArenaActionUI(action                                    )                {
    if (this.activeArenaMatchId === null) {
      await this.createArenaMatchUI();
      if (this.activeArenaMatchId === null) return;
    }

    const btnMap                         = {
      attack: "btnArenaRedAttack",
      defend: "btnArenaBlueDefend",
      "auto-round": "btnArenaAutoRound",
    };
    const btn = $                   (btnMap[action]);
    const box = $("arenaTimelineBox");
    if (btn) btn.disabled = true;

    try {
      const res = await fetch(`/api/arena/${action}`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ match_id: this.activeArenaMatchId }),
      });
      const data = await res.json();
      if (!res.ok || data.ok === false) {
        if (box) {
          const note = document.createElement("div");
          note.className = "arena-event arena-event-red";
          note.textContent = `Lỗi thao tác đấu trường (${action}): ${data.error || data.summary || "Không thực thi được."}`;
          box.prepend(note);
        }
        return;
      }
      const match                        = data.match || (typeof data.id === "number" ? data : null);
      if (match) {
        this.activeArenaMatchId = match.id;
        this.renderActiveArenaMatch(match);
      }
      await this.refreshArenaAll();
    } catch (err) {
      if (box) {
        const note = document.createElement("div");
        note.className = "arena-event arena-event-red";
        note.textContent = `Lỗi kết nối khi gọi /api/arena/${action}: ${String(err)}`;
        box.prepend(note);
      }
    } finally {
      if (btn) btn.disabled = false;
    }
  }
}

window.addEventListener("DOMContentLoaded", () => {
  new HyperionStudio();
});
