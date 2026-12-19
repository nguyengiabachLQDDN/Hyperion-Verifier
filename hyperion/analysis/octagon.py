"""Octagon Difference-Bound Matrix (DBM) relational abstract domain over Unified SSA IR."""

from __future__ import annotations

import importlib
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.ir.cfg import CFGAnalysisResult, compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import (
    ArrayLoadOp,
    ArrayStoreOp,
    AssertOp,
    AssignOp,
    BinaryOp,
    CallOp,
    CondBranchOp,
    Const,
    IRFunction,
    IRModule,
    IRType,
    IRValue,
    JumpOp,
    PhiOp,
    ReturnOp,
    SSAVar,
    UnaryOp,
)

OCT_INF = 10 ** 12
_MAX_OCT_VARS = 28
_CMP_OPS = {"==", "!=", "<", "<=", ">", ">="}
_FLIP_CMP = {"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}
_NEG_CMP = {"==": "!=", "!=": "==", "<": ">=", ">=": "<", "<=": ">", ">": "<="}
_BOOL_TEMP_PREFIXES = ("cmp_", "and_", "or_", "b_", "for_cond_")


def _bar(idx: int) -> int:
    """Involution mapping +x_i (2i) <-> -x_i (2i+1)."""
    return idx ^ 1


def _add_bound(a: int, b: int) -> int:
    if a >= OCT_INF or b >= OCT_INF:
        return OCT_INF
    s = a + b
    if s >= OCT_INF:
        return OCT_INF
    if s <= -OCT_INF:
        return -OCT_INF
    return s


def _const_int(val: IRValue) -> Optional[int]:
    if isinstance(val, Const):
        if isinstance(val.value, bool):
            return 1 if val.value else 0
        if isinstance(val.value, int):
            return val.value
        if isinstance(val.value, float) and val.value == int(val.value):
            return int(val.value)
    return None


def _fmt_bound(v: int) -> str:
    if v >= OCT_INF:
        return "+∞"
    if v <= -OCT_INF:
        return "-∞"
    return str(v)


def _display_var(var_key: str) -> str:
    """Keep SSA key readable (e.g. i_1)."""
    return var_key


def lift_function_from_source(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
) -> Tuple[Optional[IRFunction], str, Optional[str]]:
    """Lift Python, TypeScript/JS, or C source string to a target IRFunction."""
    lang = (language or "python").strip().lower()
    mod: Optional[IRModule] = None

    if lang in ("python", "py"):
        from hyperion.frontends.python_lifter import lift_python_source

        norm_lang = "python"
        mod = lift_python_source(code, module_name="hyperion_unit", source_file="<memory>")
    elif lang in ("typescript", "ts", "js", "javascript", "dsl"):
        from hyperion.frontends.ts_dsl_parser import parse_ts_dsl_source

        norm_lang = "typescript"
        try:
            mod = parse_ts_dsl_source(code, module_name="hyperion_unit", source_file="<memory>")
        except Exception as exc:
            return None, norm_lang, f"Lỗi phân tích cú pháp TypeScript/JS: {exc}"
    elif lang in ("c", "cpp", "h"):
        norm_lang = "c"
        try:
            c_mod = importlib.import_module("hyperion.frontends.c_lifter")
            lift_c = getattr(c_mod, "lift_c_source")
            mod = lift_c(code, module_name="hyperion_unit", source_file="<memory>")
        except ModuleNotFoundError:
            return None, norm_lang, "Chưa có frontend c_lifter cho ngôn ngữ C."
        except Exception as exc:
            return None, norm_lang, f"Lỗi phân tích cú pháp C: {exc}"
    else:
        return None, lang, f"Ngôn ngữ không được hỗ trợ: {language}"

    if mod.parse_errors and not mod.functions:
        return None, norm_lang, "; ".join(mod.parse_errors)
    if not mod.functions:
        return None, norm_lang, "Không tìm thấy hàm nào trong mã nguồn."

    if fn_name:
        for fn in mod.functions:
            if fn.name == fn_name or fn.name.endswith(f".{fn_name}"):
                return fn, norm_lang, None
        return None, norm_lang, f"Không tìm thấy hàm '{fn_name}' trong mã nguồn."

    return mod.functions[0], norm_lang, None


class OctagonDBM:
    """2n x 2n Difference-Bound Matrix storing integer invariants ±x ± y <= c.

    Convention (Miné 2006):
      variable index i maps to:
        pos(i) = 2*i     (+x_i)
        neg(i) = 2*i + 1 (-x_i)
      entry M[a][b] = c encodes:  v_b - v_a <= c
        - M[2i+1][2i]   <= c  <=>  2*x_i <= c   <=>  x_i <= c // 2
        - M[2i][2i+1]   <= c  <=> -2*x_i <= c   <=>  x_i >= -(c // 2)
        - M[2j][2i]     <= c  <=>  x_i - x_j <= c
        - M[2j+1][2i]   <= c  <=>  x_i + x_j <= c
        - M[2j][2i+1]   <= c  <=> -x_i - x_j <= c
    Coherence invariant: M[a][b] == M[bar(b)][bar(a)].
    """

    def __init__(self, variables: List[str], *, bottom: bool = False) -> None:
        self.variables: List[str] = list(variables)
        self.var_index: Dict[str, int] = {v: i for i, v in enumerate(self.variables)}
        self.dim: int = 2 * len(self.variables)
        self._bottom: bool = bottom
        self.matrix: List[List[int]] = [
            [0 if a == b else OCT_INF for b in range(self.dim)]
            for a in range(self.dim)
        ]

    @classmethod
    def top(cls, variables: List[str]) -> "OctagonDBM":
        return cls(variables, bottom=False)

    @classmethod
    def bottom(cls, variables: List[str]) -> "OctagonDBM":
        return cls(variables, bottom=True)

    def is_bottom(self) -> bool:
        if self._bottom:
            return True
        for a in range(self.dim):
            if self.matrix[a][a] < 0:
                self._bottom = True
                return True
        return False

    def copy(self) -> "OctagonDBM":
        dup = OctagonDBM(self.variables, bottom=self._bottom)
        if not self._bottom:
            dup.matrix = [row[:] for row in self.matrix]
        return dup

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, OctagonDBM):
            return False
        if self.is_bottom() and other.is_bottom():
            return True
        if self.is_bottom() != other.is_bottom():
            return False
        return self.variables == other.variables and self.matrix == other.matrix

    def _set_min(self, a: int, b: int, c: int) -> None:
        if c >= OCT_INF:
            return
        ba, bb = _bar(a), _bar(b)
        if c < self.matrix[a][b]:
            self.matrix[a][b] = c
        if c < self.matrix[bb][ba]:
            self.matrix[bb][ba] = c

    def _tighten_and_check(self) -> bool:
        """Integer Z-tightening on unary diagonal cells."""
        m = self.matrix
        for a in range(self.dim):
            if m[a][a] < 0:
                self._bottom = True
                return False
            ba = _bar(a)
            v = m[a][ba]
            if v < OCT_INF:
                tight = 2 * (v // 2)
                m[a][ba] = tight
            if m[a][ba] < OCT_INF and m[ba][a] < OCT_INF:
                if m[a][ba] + m[ba][a] < 0:
                    self._bottom = True
                    return False
        return True

    def close(self) -> "OctagonDBM":
        """Floyd-Warshall shortest-path closure with integer Z-tightening (Miné strong closure)."""
        if self._bottom:
            return self
        dim = self.dim
        m = self.matrix

        for k in range(dim):
            row_k = m[k]
            for a in range(dim):
                mak = m[a][k]
                if mak >= OCT_INF:
                    continue
                row_a = m[a]
                for b in range(dim):
                    mkb = row_k[b]
                    if mkb >= OCT_INF:
                        continue
                    cand = mak + mkb
                    if cand < row_a[b]:
                        row_a[b] = cand

        if not self._tighten_and_check():
            return self

        # Strong closure S-step: M[a][b] = min(M[a][b], (M[a][bar(a)] + M[bar(b)][b]) // 2)
        for a in range(dim):
            ba = _bar(a)
            unary_a = m[a][ba]
            if unary_a >= OCT_INF:
                continue
            row_a = m[a]
            for b in range(dim):
                bb = _bar(b)
                unary_b = m[bb][b]
                if unary_b >= OCT_INF:
                    continue
                cand = (unary_a + unary_b) // 2
                if cand < row_a[b]:
                    row_a[b] = cand

        # Restore exact coherence M[a][b] == M[bar(b)][bar(a)]
        for a in range(dim):
            ba = _bar(a)
            for b in range(dim):
                bb = _bar(b)
                if m[bb][ba] < m[a][b]:
                    m[a][b] = m[bb][ba]

        self._tighten_and_check()
        return self

    def join(self, other: "OctagonDBM") -> "OctagonDBM":
        if self.is_bottom():
            return other.copy()
        if other.is_bottom():
            return self.copy()
        out = OctagonDBM(self.variables, bottom=False)
        dim = self.dim
        for a in range(dim):
            ra = self.matrix[a]
            rb = other.matrix[a]
            ro = out.matrix[a]
            for b in range(dim):
                va = ra[b]
                vb = rb[b]
                ro[b] = va if va >= vb else vb
        return out

    def widen(self, other: "OctagonDBM") -> "OctagonDBM":
        """Standard octagon widening: relax bounds that grow beyond self to +∞."""
        if self.is_bottom():
            return other.copy()
        if other.is_bottom():
            return self.copy()
        out = OctagonDBM(self.variables, bottom=False)
        dim = self.dim
        for a in range(dim):
            ra = self.matrix[a]
            rb = other.matrix[a]
            ro = out.matrix[a]
            for b in range(dim):
                va = ra[b]
                vb = rb[b]
                ro[b] = va if vb <= va else OCT_INF
        return out

    def forget(self, var: str) -> None:
        if self._bottom or var not in self.var_index:
            return
        i = self.var_index[var]
        p, n = 2 * i, 2 * i + 1
        m = self.matrix
        for k in range(self.dim):
            if k != p:
                m[p][k] = OCT_INF
                m[k][p] = OCT_INF
            if k != n:
                m[n][k] = OCT_INF
                m[k][n] = OCT_INF
        m[p][p] = 0
        m[n][n] = 0

    def get_bounds(self, var: str) -> Tuple[int, int]:
        """Return closed integer interval (lo, hi) for variable var."""
        if self._bottom:
            return (1, 0)
        if var not in self.var_index:
            return (-OCT_INF, OCT_INF)
        i = self.var_index[var]
        p, n = 2 * i, 2 * i + 1
        hi_cell = self.matrix[n][p]
        lo_cell = self.matrix[p][n]
        hi = OCT_INF if hi_cell >= OCT_INF else (hi_cell // 2)
        lo = -OCT_INF if lo_cell >= OCT_INF else -(lo_cell // 2)
        return (lo, hi)

    def get_diff_upper(self, x: str, y: str) -> int:
        """Return upper bound c such that x - y <= c (or OCT_INF)."""
        if self._bottom or x not in self.var_index or y not in self.var_index:
            return OCT_INF
        ix = self.var_index[x]
        iy = self.var_index[y]
        return self.matrix[2 * iy][2 * ix]

    def get_sum_upper(self, x: str, y: str) -> int:
        """Return upper bound c such that x + y <= c (or OCT_INF)."""
        if self._bottom or x not in self.var_index or y not in self.var_index:
            return OCT_INF
        ix = self.var_index[x]
        iy = self.var_index[y]
        return self.matrix[2 * iy + 1][2 * ix]

    def add_le_const(self, var: str, c: int) -> None:
        if self._bottom or var not in self.var_index:
            return
        i = self.var_index[var]
        self._set_min(2 * i + 1, 2 * i, 2 * c)

    def add_ge_const(self, var: str, c: int) -> None:
        if self._bottom or var not in self.var_index:
            return
        i = self.var_index[var]
        self._set_min(2 * i, 2 * i + 1, -2 * c)

    def add_diff_le(self, x: str, y: str, c: int) -> None:
        """Constrain x - y <= c."""
        if self._bottom or x not in self.var_index or y not in self.var_index:
            return
        if x == y:
            if c < 0:
                self._bottom = True
            return
        ix, iy = self.var_index[x], self.var_index[y]
        self._set_min(2 * iy, 2 * ix, c)

    def add_sum_le(self, x: str, y: str, c: int) -> None:
        """Constrain x + y <= c."""
        if self._bottom or x not in self.var_index or y not in self.var_index:
            return
        ix, iy = self.var_index[x], self.var_index[y]
        self._set_min(2 * iy + 1, 2 * ix, c)

    def add_neg_sum_le(self, x: str, y: str, c: int) -> None:
        """Constrain -x - y <= c (i.e. x + y >= -c)."""
        if self._bottom or x not in self.var_index or y not in self.var_index:
            return
        ix, iy = self.var_index[x], self.var_index[y]
        self._set_min(2 * iy, 2 * ix + 1, c)

    def assign_const(self, dest: str, c: int) -> None:
        if self._bottom or dest not in self.var_index:
            return
        self.forget(dest)
        self.add_le_const(dest, c)
        self.add_ge_const(dest, c)
        self.close()

    def assign_interval(self, dest: str, lo: int, hi: int) -> None:
        if self._bottom or dest not in self.var_index:
            return
        self.forget(dest)
        if lo > -OCT_INF:
            self.add_ge_const(dest, lo)
        if hi < OCT_INF:
            self.add_le_const(dest, hi)
        self.close()

    def assign_affine(self, dest: str, src: str, offset: int = 0) -> None:
        """Transfer dest = src + offset (handles dest == src and dest != src)."""
        if self._bottom or dest not in self.var_index:
            return
        if src not in self.var_index:
            self.forget(dest)
            return

        if dest == src:
            if offset == 0:
                return
            i = self.var_index[dest]
            p, n = 2 * i, 2 * i + 1
            m = self.matrix
            for k in range(self.dim):
                if k == p or k == n:
                    continue
                if m[k][p] < OCT_INF:
                    m[k][p] = _add_bound(m[k][p], offset)
                if m[p][k] < OCT_INF:
                    m[p][k] = _add_bound(m[p][k], -offset)
                if m[k][n] < OCT_INF:
                    m[k][n] = _add_bound(m[k][n], -offset)
                if m[n][k] < OCT_INF:
                    m[n][k] = _add_bound(m[n][k], offset)
            if m[n][p] < OCT_INF:
                m[n][p] = _add_bound(m[n][p], 2 * offset)
            if m[p][n] < OCT_INF:
                m[p][n] = _add_bound(m[p][n], -2 * offset)
            self.close()
            return

        self.forget(dest)
        self.add_diff_le(dest, src, offset)
        self.add_diff_le(src, dest, -offset)
        self.close()

    def assign_neg(self, dest: str, src: str) -> None:
        """Transfer dest = -src (handles dest == src and dest != src)."""
        if self._bottom or dest not in self.var_index:
            return
        if src not in self.var_index:
            self.forget(dest)
            return

        if dest == src:
            i = self.var_index[dest]
            p, n = 2 * i, 2 * i + 1
            m = self.matrix
            # Swap row p <-> n, then col p <-> n
            m[p], m[n] = m[n], m[p]
            for r in range(self.dim):
                m[r][p], m[r][n] = m[r][n], m[r][p]
            self.close()
            return

        self.forget(dest)
        # dest = -src <=> dest + src <= 0 and -dest - src <= 0
        self.add_sum_le(dest, src, 0)
        self.add_neg_sum_le(dest, src, 0)
        self.close()

    def parallel_copy(self, pairs: List[Tuple[str, Optional[str], Optional[int]]]) -> None:
        """Parallel assignment for Phi nodes: each item is (dest, src_var, const_val).

        Preserves cross-variable relations across simultaneous SSA phi merges.
        """
        if self._bottom or not pairs:
            return

        # Snapshot current bounds & pairwise relations of destination sources
        valid_pairs = [(d, s, c) for d, s, c in pairs if d in self.var_index]
        if not valid_pairs:
            return

        # Build a temporary expanded snapshot for source variables
        dest_set = {d for d, _, _ in valid_pairs}
        keep_vars = [v for v in self.variables if v not in dest_set]

        unary_snap: Dict[str, Tuple[int, int]] = {}
        diff_snap: Dict[Tuple[str, str], int] = {}
        sum_snap: Dict[Tuple[str, str], int] = {}
        neg_sum_snap: Dict[Tuple[str, str], int] = {}

        for d, s, c in valid_pairs:
            if s is not None and s in self.var_index:
                unary_snap[d] = self.get_bounds(s)
            elif c is not None:
                unary_snap[d] = (c, c)
            else:
                unary_snap[d] = (-OCT_INF, OCT_INF)

        # Capture relations between new dests and kept variables
        for d, s, c in valid_pairs:
            if s is not None and s in self.var_index:
                si = self.var_index[s]
                for kv in keep_vars:
                    ki = self.var_index[kv]
                    diff_snap[(d, kv)] = self.matrix[2 * ki][2 * si]
                    diff_snap[(kv, d)] = self.matrix[2 * si][2 * ki]
                    sum_snap[(d, kv)] = self.matrix[2 * ki + 1][2 * si]
                    neg_sum_snap[(d, kv)] = self.matrix[2 * ki][2 * si + 1]
            elif c is not None:
                for kv in keep_vars:
                    lo_k, hi_k = self.get_bounds(kv)
                    if lo_k > -OCT_INF:
                        diff_snap[(d, kv)] = c - lo_k
                        neg_sum_snap[(d, kv)] = -c - lo_k
                    if hi_k < OCT_INF:
                        diff_snap[(kv, d)] = hi_k - c
                        sum_snap[(d, kv)] = c + hi_k

        # Capture pairwise relations among the new dests themselves
        for i1, (d1, s1, c1) in enumerate(valid_pairs):
            if s1 is None or s1 not in self.var_index:
                continue
            si1 = self.var_index[s1]
            for i2 in range(i1 + 1, len(valid_pairs)):
                d2, s2, _ = valid_pairs[i2]
                if s2 is None or s2 not in self.var_index:
                    continue
                si2 = self.var_index[s2]
                if si1 == si2:
                    diff_snap[(d1, d2)] = 0
                    diff_snap[(d2, d1)] = 0
                else:
                    diff_snap[(d1, d2)] = self.matrix[2 * si2][2 * si1]
                    diff_snap[(d2, d1)] = self.matrix[2 * si1][2 * si2]
                    sum_snap[(d1, d2)] = self.matrix[2 * si2 + 1][2 * si1]
                    neg_sum_snap[(d1, d2)] = self.matrix[2 * si2][2 * si1 + 1]

        for d in dest_set:
            self.forget(d)

        for d, (lo, hi) in unary_snap.items():
            if lo > -OCT_INF:
                self.add_ge_const(d, lo)
            if hi < OCT_INF:
                self.add_le_const(d, hi)

        for (x, y), val in diff_snap.items():
            if val < OCT_INF:
                self.add_diff_le(x, y, val)
        for (x, y), val in sum_snap.items():
            if val < OCT_INF:
                self.add_sum_le(x, y, val)
        for (x, y), val in neg_sum_snap.items():
            if val < OCT_INF:
                self.add_neg_sum_le(x, y, val)

        self.close()

    def assume_cmp(
        self,
        lhs: str | int,
        op: str,
        rhs: str | int,
        offset: int = 0,
    ) -> "OctagonDBM":
        """Refine DBM in-place under constraint `lhs op (rhs + offset)`."""
        if self._bottom or op not in _CMP_OPS:
            return self

        if isinstance(lhs, int) and isinstance(rhs, int):
            target = rhs + offset
            ok = {
                "==": lhs == target,
                "!=": lhs != target,
                "<": lhs < target,
                "<=": lhs <= target,
                ">": lhs > target,
                ">=": lhs >= target,
            }[op]
            if not ok:
                self._bottom = True
            return self

        if isinstance(lhs, int) and isinstance(rhs, str):
            # c op (rhs + offset) <=> rhs flip(op) (c - offset)
            return self.assume_cmp(rhs, _FLIP_CMP[op], lhs - offset, 0)

        if isinstance(lhs, str) and isinstance(rhs, int):
            if lhs not in self.var_index:
                return self
            c = rhs + offset
            if op == "==":
                self.add_le_const(lhs, c)
                self.add_ge_const(lhs, c)
            elif op == "<":
                self.add_le_const(lhs, c - 1)
            elif op == "<=":
                self.add_le_const(lhs, c)
            elif op == ">":
                self.add_ge_const(lhs, c + 1)
            elif op == ">=":
                self.add_ge_const(lhs, c)
            elif op == "!=":
                lo, hi = self.get_bounds(lhs)
                if lo == c and hi == c:
                    self._bottom = True
                elif lo == c:
                    self.add_ge_const(lhs, c + 1)
                elif hi == c:
                    self.add_le_const(lhs, c - 1)
            self.close()
            return self

        # Both lhs and rhs are variable names: lhs op (rhs + offset)
        if lhs not in self.var_index or rhs not in self.var_index:
            return self
        if lhs == rhs:
            return self.assume_cmp(0, op, offset, 0)

        if op == "==":
            self.add_diff_le(lhs, rhs, offset)
            self.add_diff_le(rhs, lhs, -offset)
        elif op == "<":
            self.add_diff_le(lhs, rhs, offset - 1)
        elif op == "<=":
            self.add_diff_le(lhs, rhs, offset)
        elif op == ">":
            self.add_diff_le(rhs, lhs, -offset - 1)
        elif op == ">=":
            self.add_diff_le(rhs, lhs, -offset)
        elif op == "!=":
            d_hi = self.get_diff_upper(lhs, rhs)
            d_lo = self.get_diff_upper(rhs, lhs)
            if d_hi <= offset and d_lo <= -offset:
                self._bottom = True
            elif d_hi == offset:
                self.add_diff_le(lhs, rhs, offset - 1)
            elif d_lo == -offset:
                self.add_diff_le(rhs, lhs, -offset - 1)
        self.close()
        return self

    def format_invariants(self, limit: int = 24) -> List[str]:
        """Format non-trivial unary and relational invariants."""
        if self._bottom:
            return ["⊥ (trạng thái rỗng / bất khả thi)"]
        out: List[str] = []
        n = len(self.variables)
        m = self.matrix

        for i, v in enumerate(self.variables):
            lo, hi = self.get_bounds(v)
            dv = _display_var(v)
            if lo > -OCT_INF and hi < OCT_INF:
                if lo == hi:
                    out.append(f"{dv} = {lo}")
                else:
                    out.append(f"{lo} <= {dv} <= {hi}")
            elif lo > -OCT_INF:
                out.append(f"{dv} >= {lo}")
            elif hi < OCT_INF:
                out.append(f"{dv} <= {hi}")

        for i in range(n):
            vi = self.variables[i]
            pi, ni = 2 * i, 2 * i + 1
            for j in range(i + 1, n):
                vj = self.variables[j]
                pj, nj = 2 * j, 2 * j + 1
                di, dj = _display_var(vi), _display_var(vj)
                # x_i - x_j <= c1 and x_j - x_i <= c2
                c1 = m[pj][pi]
                c2 = m[pi][pj]
                if c1 < OCT_INF and c2 < OCT_INF and c1 == -c2:
                    if c1 == 0:
                        out.append(f"{di} = {dj}")
                    elif c1 > 0:
                        out.append(f"{di} = {dj} + {c1}")
                    else:
                        out.append(f"{di} = {dj} - {-c1}")
                else:
                    if c1 < OCT_INF:
                        if c1 == 0:
                            out.append(f"{di} <= {dj}")
                        elif c1 == -1:
                            out.append(f"{di} < {dj}")
                        elif c1 > 0:
                            out.append(f"{di} - {dj} <= {c1}")
                        else:
                            out.append(f"{di} <= {dj} - {-c1}")
                    if c2 < OCT_INF:
                        if c2 == 0:
                            out.append(f"{dj} <= {di}")
                        elif c2 == -1:
                            out.append(f"{dj} < {di}")
                        elif c2 > 0:
                            out.append(f"{dj} - {di} <= {c2}")
                        else:
                            out.append(f"{dj} <= {di} - {-c2}")

                s_hi = m[nj][pi]
                s_lo = m[pj][ni]
                if s_hi < OCT_INF and s_lo < OCT_INF and s_hi == -s_lo:
                    out.append(f"{di} + {dj} = {s_hi}")
                else:
                    if s_hi < OCT_INF:
                        out.append(f"{di} + {dj} <= {s_hi}")
                    if s_lo < OCT_INF:
                        out.append(f"{di} + {dj} >= {-s_lo}")

                if len(out) >= limit:
                    return out[:limit]

        return out[:limit]


def _collect_tracked_vars(fn: IRFunction) -> List[str]:
    """Select numeric/index/relational SSA variables for the 2n x 2n DBM."""
    priority: List[str] = []
    seen: Set[str] = set()

    def add(v: SSAVar) -> None:
        k = v.key()
        if k in seen:
            return
        if k.startswith(_BOOL_TEMP_PREFIXES):
            return
        if v.ir_type in (IRType.ARRAY, IRType.BOOL, IRType.STRING, IRType.MAP, IRType.VOID):
            return
        seen.add(k)
        priority.append(k)

    # First pass: parameters, array indices, phi nodes, and named non-temp assignments
    for p in fn.params:
        add(p)
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if isinstance(ins, (ArrayLoadOp, ArrayStoreOp)) and isinstance(ins.index, SSAVar):
                add(ins.index)
            elif isinstance(ins, PhiOp) and ins.dest is not None:
                add(ins.dest)
            elif isinstance(ins, CallOp) and ins.callee == "len" and ins.dest is not None:
                add(ins.dest)
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if ins.dest is not None and ins.dest.name not in ("t", "u", "ret", "arr", "attr"):
                add(ins.dest)
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if ins.dest is not None:
                add(ins.dest)

    return priority[:_MAX_OCT_VARS]


def _build_expr_defs(fn: IRFunction) -> Tuple[Dict[str, Any], Dict[str, Tuple[str, int]]]:
    """Map SSA keys to boolean/comparison/affine definitions for branch refinement."""
    defs: Dict[str, Any] = {}
    affine_defs: Dict[str, Tuple[str, int]] = {}
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if ins.dest is None:
                continue
            dk = ins.dest.key()
            if isinstance(ins, BinaryOp):
                if ins.op in _CMP_OPS or ins.op in ("and", "or"):
                    defs[dk] = ("bin", ins.op, ins.left, ins.right)
                elif ins.op in ("+", "-"):
                    rk = _const_int(ins.right)
                    lk = _const_int(ins.left)
                    if isinstance(ins.left, SSAVar) and rk is not None:
                        affine_defs[dk] = (ins.left.key(), rk if ins.op == "+" else -rk)
                    elif ins.op == "+" and isinstance(ins.right, SSAVar) and lk is not None:
                        affine_defs[dk] = (ins.right.key(), lk)
            elif isinstance(ins, UnaryOp) and ins.op in ("not", "!"):
                defs[dk] = ("not", ins.operand)
            elif isinstance(ins, AssignOp):
                defs[dk] = ("alias", ins.src)
                if isinstance(ins.src, SSAVar) and ins.src.key() in affine_defs:
                    affine_defs[dk] = affine_defs[ins.src.key()]
    return defs, affine_defs


def _extract_array_lengths(fn: IRFunction) -> Dict[str, int]:
    """Track known static array lengths across SSA copies and alloc_array calls."""
    lengths: Dict[str, int] = dict(fn.array_lengths)
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if isinstance(ins, CallOp) and ins.callee == "alloc_array" and ins.dest is not None and ins.args:
                sz = _const_int(ins.args[0])
                if sz is not None and sz >= 0:
                    lengths[ins.dest.key()] = sz
                    lengths[ins.dest.name] = sz
            elif isinstance(ins, AssignOp) and ins.dest is not None and isinstance(ins.src, SSAVar):
                src_len = lengths.get(ins.src.key(), lengths.get(ins.src.name))
                if src_len is not None:
                    lengths[ins.dest.key()] = src_len
                    lengths[ins.dest.name] = src_len
    return lengths


def _resolve_operand(
    val: IRValue,
    affine_defs: Dict[str, Tuple[str, int]],
    array_lengths: Dict[str, int],
    len_vars: Dict[str, int],
) -> Tuple[Optional[str], Optional[int], int]:
    """Return (var_key, const_int, offset) such that val == var_key + offset or const_int."""
    c = _const_int(val)
    if c is not None:
        return (None, c, 0)
    if isinstance(val, SSAVar):
        k = val.key()
        if k in len_vars:
            return (None, len_vars[k], 0)
        if k in affine_defs:
            base, off = affine_defs[k]
            return (base, None, off)
        return (k, None, 0)
    return (None, None, 0)


def _refine_cond(
    state: OctagonDBM,
    cond: IRValue,
    truth: bool,
    expr_defs: Dict[str, Any],
    affine_defs: Dict[str, Tuple[str, int]],
    array_lengths: Dict[str, int],
    len_vars: Dict[str, int],
    depth: int = 0,
) -> OctagonDBM:
    if state.is_bottom() or depth > 6:
        return state

    cval = _const_int(cond)
    if cval is not None:
        holds = (cval != 0) if truth else (cval == 0)
        if not holds:
            return OctagonDBM.bottom(state.variables)
        return state

    if not isinstance(cond, SSAVar):
        return state

    dk = cond.key()
    node = expr_defs.get(dk)
    if node is None:
        if dk in state.var_index:
            return state.assume_cmp(dk, "!=" if truth else "==", 0)
        return state

    tag = node[0]
    if tag == "alias":
        return _refine_cond(
            state, node[1], truth, expr_defs, affine_defs, array_lengths, len_vars, depth + 1
        )
    if tag == "not":
        return _refine_cond(
            state, node[1], not truth, expr_defs, affine_defs, array_lengths, len_vars, depth + 1
        )
    if tag == "bin":
        op, lhs, rhs = node[1], node[2], node[3]
        if op == "and":
            if truth:
                s = _refine_cond(state, lhs, True, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
                return _refine_cond(s, rhs, True, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
            s1 = _refine_cond(state.copy(), lhs, False, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
            s2 = _refine_cond(state.copy(), rhs, False, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
            return s1.join(s2)
        if op == "or":
            if truth:
                s1 = _refine_cond(state.copy(), lhs, True, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
                s2 = _refine_cond(state.copy(), rhs, True, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
                return s1.join(s2)
            s = _refine_cond(state, lhs, False, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
            return _refine_cond(s, rhs, False, expr_defs, affine_defs, array_lengths, len_vars, depth + 1)
        if op in _CMP_OPS:
            eff_op = op if truth else _NEG_CMP[op]
            # Try direct comparison between lhs and rhs (expanding affine var + c on either side)
            lv, lc, loff = _resolve_operand(lhs, affine_defs, array_lengths, len_vars)
            rv, rc, roff = _resolve_operand(rhs, affine_defs, array_lengths, len_vars)

            # Use the raw variable key directly when present in DBM so tighter local bounds apply
            if isinstance(lhs, SSAVar) and lhs.key() in state.var_index and loff != 0:
                lv_use, loff_use = lhs.key(), 0
            else:
                lv_use, loff_use = lv, loff
            if isinstance(rhs, SSAVar) and rhs.key() in state.var_index and roff != 0:
                rv_use, roff_use = rhs.key(), 0
            else:
                rv_use, roff_use = rv, roff

            if lc is not None and rc is not None:
                return state.assume_cmp(lc, eff_op, rc, 0)
            if lv_use is not None and rc is not None:
                return state.assume_cmp(lv_use, eff_op, rc - loff_use, 0)
            if lc is not None and rv_use is not None:
                return state.assume_cmp(lc - roff_use, eff_op, rv_use, 0)
            if lv_use is not None and rv_use is not None:
                # Apply using direct DBM keys if both tracked
                res_s = state.assume_cmp(lv_use, eff_op, rv_use, roff_use - loff_use)
                # Also refine using underlying affine base when distinct (captures x = y + 1; x < 4)
                if lv is not None and (lv != lv_use or loff != loff_use) and lv in state.var_index and rv is not None and rv in state.var_index:
                    res_s.assume_cmp(lv, eff_op, rv, roff - loff)
                return res_s

    return state


def _transfer_inst(
    state: OctagonDBM,
    ins: Any,
    array_lengths: Dict[str, int],
    len_vars: Dict[str, int],
    nonzero_vars: Set[str],
) -> OctagonDBM:
    if state.is_bottom() or isinstance(ins, PhiOp):
        return state

    if isinstance(ins, AssignOp) and ins.dest is not None:
        dk = ins.dest.key()
        if isinstance(ins.src, SSAVar) and ins.src.key() in nonzero_vars:
            nonzero_vars.add(dk)
        else:
            nonzero_vars.discard(dk)
        if isinstance(ins.src, SSAVar) and ins.src.key() in len_vars:
            len_vars[dk] = len_vars[ins.src.key()]
        if dk not in state.var_index:
            return state
        c = _const_int(ins.src)
        if c is not None:
            state.assign_const(dk, c)
            if c != 0:
                nonzero_vars.add(dk)
        elif isinstance(ins.src, SSAVar):
            if ins.src.key() in len_vars:
                state.assign_const(dk, len_vars[ins.src.key()])
            else:
                state.assign_affine(dk, ins.src.key(), 0)
        else:
            state.forget(dk)
        return state

    if isinstance(ins, UnaryOp) and ins.dest is not None:
        dk = ins.dest.key()
        if dk not in state.var_index:
            return state
        if ins.op == "-":
            c = _const_int(ins.operand)
            if c is not None:
                state.assign_const(dk, -c)
            elif isinstance(ins.operand, SSAVar):
                state.assign_neg(dk, ins.operand.key())
            else:
                state.forget(dk)
        elif ins.op in ("not", "!"):
            state.assign_interval(dk, 0, 1)
        else:
            state.forget(dk)
        return state

    if isinstance(ins, BinaryOp) and ins.dest is not None:
        dk = ins.dest.key()
        if dk not in state.var_index:
            return state
        lc = _const_int(ins.left)
        rc = _const_int(ins.right)
        lv = ins.left.key() if isinstance(ins.left, SSAVar) else None
        rv = ins.right.key() if isinstance(ins.right, SSAVar) else None

        if ins.op == "+":
            if lc is not None and rc is not None:
                state.assign_const(dk, lc + rc)
            elif lv is not None and rc is not None:
                state.assign_affine(dk, lv, rc)
            elif lc is not None and rv is not None:
                state.assign_affine(dk, rv, lc)
            elif lv is not None and rv is not None:
                lo_l, hi_l = state.get_bounds(lv)
                lo_r, hi_r = state.get_bounds(rv)
                nlo = _add_bound(lo_l, lo_r) if lo_l > -OCT_INF and lo_r > -OCT_INF else -OCT_INF
                nhi = _add_bound(hi_l, hi_r) if hi_l < OCT_INF and hi_r < OCT_INF else OCT_INF
                state.assign_interval(dk, nlo, nhi)
            else:
                state.forget(dk)
        elif ins.op == "-":
            if lc is not None and rc is not None:
                state.assign_const(dk, lc - rc)
            elif lv is not None and rc is not None:
                state.assign_affine(dk, lv, -rc)
            elif lv is not None and rv is not None:
                lo_d = -state.get_diff_upper(rv, lv) if state.get_diff_upper(rv, lv) < OCT_INF else -OCT_INF
                hi_d = state.get_diff_upper(lv, rv)
                state.assign_interval(dk, lo_d, hi_d)
            else:
                state.forget(dk)
        elif ins.op in ("*", "//", "/", "%"):
            if ins.op == "*" and lc is not None and rc is not None:
                state.assign_const(dk, lc * rc)
            elif ins.op == "*" and lv is not None and rc == 1:
                state.assign_affine(dk, lv, 0)
            elif ins.op == "*" and rv is not None and lc == 1:
                state.assign_affine(dk, rv, 0)
            elif ins.op == "*" and (lc == 0 or rc == 0):
                state.assign_const(dk, 0)
            elif ins.op == "%" and rc is not None and rc > 0:
                state.assign_interval(dk, 0, rc - 1)
            else:
                # Try interval bounding from unary bounds
                lo_l, hi_l = (lc, lc) if lc is not None else (state.get_bounds(lv) if lv else (-OCT_INF, OCT_INF))
                lo_r, hi_r = (rc, rc) if rc is not None else (state.get_bounds(rv) if rv else (-OCT_INF, OCT_INF))
                if ins.op == "*" and all(abs(x) < OCT_INF for x in (lo_l, hi_l, lo_r, hi_r)):
                    prods = [lo_l * lo_r, lo_l * hi_r, hi_l * lo_r, hi_l * hi_r]
                    state.assign_interval(dk, max(-OCT_INF, min(prods)), min(OCT_INF, max(prods)))
                else:
                    state.forget(dk)
        elif ins.op in _CMP_OPS or ins.op in ("and", "or"):
            state.assign_interval(dk, 0, 1)
        else:
            state.forget(dk)
        return state

    if isinstance(ins, CallOp) and ins.dest is not None:
        dk = ins.dest.key()
        if ins.callee == "len" and ins.args and isinstance(ins.args[0], SSAVar):
            ak = ins.args[0].key()
            an = ins.args[0].name
            known_len = array_lengths.get(ak, array_lengths.get(an))
            if known_len is not None:
                len_vars[dk] = known_len
                if dk in state.var_index:
                    state.assign_const(dk, known_len)
                return state
        if dk in state.var_index:
            state.forget(dk)
        return state

    if isinstance(ins, ArrayLoadOp) and ins.dest is not None:
        if ins.dest.key() in state.var_index:
            state.forget(ins.dest.key())
        return state

    return state


def _get_nonzero_refined(
    cond: IRValue,
    truth: bool,
    expr_defs: Dict[str, Any],
    base_nz: Set[str],
) -> Set[str]:
    nz = set(base_nz)
    if not isinstance(cond, SSAVar):
        return nz
    node = expr_defs.get(cond.key())
    if node is None:
        return nz
    if node[0] == "alias":
        return _get_nonzero_refined(node[1], truth, expr_defs, nz)
    if node[0] == "not":
        return _get_nonzero_refined(node[1], not truth, expr_defs, nz)
    if node[0] == "bin":
        op, lhs, rhs = node[1], node[2], node[3]
        if op == "and" and truth:
            nz = _get_nonzero_refined(lhs, True, expr_defs, nz)
            nz = _get_nonzero_refined(rhs, True, expr_defs, nz)
        elif op == "!=" and truth:
            if isinstance(lhs, SSAVar) and _const_int(rhs) == 0:
                nz.add(lhs.key())
            elif isinstance(rhs, SSAVar) and _const_int(lhs) == 0:
                nz.add(rhs.key())
        elif op == "==" and not truth:
            if isinstance(lhs, SSAVar) and _const_int(rhs) == 0:
                nz.add(lhs.key())
            elif isinstance(rhs, SSAVar) and _const_int(lhs) == 0:
                nz.add(rhs.key())
    return nz


def _apply_edge_phis(state: OctagonDBM, pred_id: int, target_blk: Any) -> OctagonDBM:
    pairs: List[Tuple[str, Optional[str], Optional[int]]] = []
    for ins in target_blk.instructions:
        if not isinstance(ins, PhiOp):
            break
        if ins.dest is None:
            continue
        chosen: Optional[IRValue] = None
        for pb, pv in ins.incomings:
            if pb == pred_id:
                chosen = pv
                break
        if chosen is None and ins.incomings:
            chosen = ins.incomings[0][1]
        if chosen is None:
            pairs.append((ins.dest.key(), None, None))
        else:
            c = _const_int(chosen)
            if c is not None:
                pairs.append((ins.dest.key(), None, c))
            elif isinstance(chosen, SSAVar):
                pairs.append((ins.dest.key(), chosen.key(), None))
            else:
                pairs.append((ins.dest.key(), None, None))
    if pairs:
        state.parallel_copy(pairs)
    return state


def run_octagon_analysis(
    fn: IRFunction,
    cfg: Optional[CFGAnalysisResult] = None,
    max_iterations: int = 320,
) -> Dict[str, Any]:
    """Run Octagon DBM worklist fixed-point over IRFunction and compare against Interval analysis."""
    if cfg is None:
        cfg = compute_cfg_analysis(fn)

    if not fn.blocks or fn.entry_id not in fn.blocks:
        return {
            "ok": False,
            "function": fn.name,
            "language": fn.source_lang,
            "variables": [],
            "invariants": [],
            "block_states": {},
            "proven_safe_accesses": [],
            "relational_alerts": [],
            "interval_vs_octagon": {
                "interval_oob_alerts": 0,
                "octagon_proven_safe": 0,
                "false_positives_eliminated": 0,
            },
            "summary": "Hàm rỗng hoặc không có khối lệnh hợp lệ.",
        }

    # Baseline interval analysis on the same CFG
    iv_res = run_abstract_interpretation(fn, cfg)
    iv_oob_sites: Set[Tuple[int, int]] = {
        (f.block_id, f.line) for f in iv_res.findings if f.kind == "BUFFER_INDEX_OOB"
    }

    variables = _collect_tracked_vars(fn)
    expr_defs, affine_defs = _build_expr_defs(fn)
    array_lengths = _extract_array_lengths(fn)

    # Pre-seed len_vars from all blocks for branch refinement of `i < len(arr)`
    len_vars_global: Dict[str, int] = {}
    for bid in sorted(fn.blocks.keys()):
        for ins in fn.blocks[bid].instructions:
            if isinstance(ins, CallOp) and ins.callee == "len" and ins.dest is not None and ins.args:
                arg0 = ins.args[0]
                if isinstance(arg0, SSAVar):
                    kl = array_lengths.get(arg0.key(), array_lengths.get(arg0.name))
                    if kl is not None:
                        len_vars_global[ins.dest.key()] = kl
            elif isinstance(ins, AssignOp) and ins.dest is not None and isinstance(ins.src, SSAVar):
                if ins.src.key() in len_vars_global:
                    len_vars_global[ins.dest.key()] = len_vars_global[ins.src.key()]

    in_states: Dict[int, OctagonDBM] = {
        bid: OctagonDBM.bottom(variables) for bid in fn.blocks
    }
    out_states: Dict[int, OctagonDBM] = {
        bid: OctagonDBM.bottom(variables) for bid in fn.blocks
    }
    in_nz: Dict[int, Set[str]] = {bid: set() for bid in fn.blocks}
    in_states[fn.entry_id] = OctagonDBM.top(variables)

    rpo = cfg.rpo_order or sorted(fn.blocks.keys())
    loop_headers = set(cfg.natural_loops.keys())
    worklist: List[int] = list(rpo)
    in_wl: Set[int] = set(worklist)
    visits: Dict[int, int] = {}

    iters = 0
    while worklist and iters < max_iterations:
        iters += 1
        bid = worklist.pop(0)
        in_wl.discard(bid)
        visits[bid] = visits.get(bid, 0) + 1

        st = in_states[bid].copy()
        if st.is_bottom():
            continue

        blk = fn.blocks[bid]
        nz = set(in_nz[bid])
        len_vars = dict(len_vars_global)

        for ins in blk.instructions:
            if isinstance(ins, AssertOp):
                st = _refine_cond(st, ins.cond, True, expr_defs, affine_defs, array_lengths, len_vars)
                nz = _get_nonzero_refined(ins.cond, True, expr_defs, nz)
            else:
                st = _transfer_inst(st, ins, array_lengths, len_vars, nz)

        out_states[bid] = st

        # Propagate along outgoing CFG edges with branch refinement + Phi transfer
        last = blk.instructions[-1] if blk.instructions else None
        for succ in blk.succs:
            if succ not in fn.blocks:
                continue
            edge_st = st.copy()
            edge_nz = set(nz)
            if isinstance(last, CondBranchOp):
                if last.true_target == last.false_target:
                    pass
                elif succ == last.true_target:
                    edge_st = _refine_cond(edge_st, last.cond, True, expr_defs, affine_defs, array_lengths, len_vars)
                    edge_nz = _get_nonzero_refined(last.cond, True, expr_defs, edge_nz)
                elif succ == last.false_target:
                    edge_st = _refine_cond(edge_st, last.cond, False, expr_defs, affine_defs, array_lengths, len_vars)
                    edge_nz = _get_nonzero_refined(last.cond, False, expr_defs, edge_nz)

            if edge_st.is_bottom():
                continue

            edge_st = _apply_edge_phis(edge_st, bid, fn.blocks[succ])
            old_in = in_states[succ]
            if old_in.is_bottom():
                new_in = edge_st
                new_nz = edge_nz
            elif succ in loop_headers and visits.get(succ, 0) >= 2:
                joined = old_in.join(edge_st)
                new_in = old_in.widen(joined)
                new_nz = in_nz[succ] & edge_nz
            else:
                new_in = old_in.join(edge_st)
                new_nz = in_nz[succ] & edge_nz

            if new_in != old_in or new_nz != in_nz[succ]:
                in_states[succ] = new_in
                in_nz[succ] = new_nz
                if succ not in in_wl:
                    worklist.append(succ)
                    in_wl.add(succ)

    # Final verification sweep over each block to verify array accesses & division safety
    proven_safe_accesses: List[Dict[str, Any]] = []
    relational_alerts: List[Dict[str, Any]] = []
    proven_sites: Set[Tuple[int, int]] = set()
    block_states: Dict[str, List[str]] = {}
    all_invariants: List[str] = []
    seen_inv: Set[str] = set()
    seen_alerts: Set[Tuple[str, int, int]] = set()

    for bid in rpo:
        st = in_states[bid].copy()
        nz = set(in_nz[bid])
        len_vars = dict(len_vars_global)
        blk = fn.blocks[bid]

        if st.is_bottom():
            block_states[str(bid)] = ["⊥ (khối bất khả thi)"]
            continue

        # Capture block invariants after propagating through block statements
        for ins in blk.instructions:
            if isinstance(ins, (ArrayLoadOp, ArrayStoreOp)):
                arr_name = ins.array.name if isinstance(ins.array, SSAVar) else ins.array.format()
                arr_key = ins.array.key() if isinstance(ins.array, SSAVar) else ""
                known_len = ins.known_length
                if known_len is None:
                    known_len = array_lengths.get(arr_key, array_lengths.get(arr_name))

                idx_c = _const_int(ins.index)
                if idx_c is not None:
                    lo, hi = idx_c, idx_c
                elif isinstance(ins.index, SSAVar):
                    lo, hi = st.get_bounds(ins.index.key())
                else:
                    lo, hi = -OCT_INF, OCT_INF

                idx_str = ins.index.format()
                bounds_str = f"[{_fmt_bound(lo)}, {_fmt_bound(hi)}]"

                if known_len is not None and lo >= 0 and hi < known_len:
                    proven_sites.add((bid, ins.line))
                    proven_safe_accesses.append(
                        {
                            "block_id": bid,
                            "line": ins.line,
                            "array": arr_name,
                            "index": idx_str,
                            "known_length": known_len,
                            "index_bounds": bounds_str,
                            "expression": ins.format(),
                            "reason": f"Octagon chứng minh 0 <= {idx_str} <= {hi} < {known_len}",
                        }
                    )
                else:
                    akey = ("BUFFER_OOB_RISK", bid, ins.line)
                    if akey not in seen_alerts:
                        seen_alerts.add(akey)
                        len_desc = str(known_len) if known_len is not None else "?"
                        relational_alerts.append(
                            {
                                "kind": "BUFFER_OOB_RISK",
                                "severity": "HIGH",
                                "block_id": bid,
                                "line": ins.line,
                                "bounds": bounds_str,
                                "message": (
                                    f"Chưa chứng minh được an toàn biên mảng cho {arr_name}[{idx_str}] "
                                    f"(miền={bounds_str}, độ dài={len_desc})"
                                ),
                            }
                        )

            elif isinstance(ins, BinaryOp) and ins.op in ("/", "//", "%"):
                rc = _const_int(ins.right)
                if rc is not None:
                    if rc == 0:
                        akey = ("DIV_BY_ZERO_CERTAIN", bid, ins.line)
                        if akey not in seen_alerts:
                            seen_alerts.add(akey)
                            relational_alerts.append(
                                {
                                    "kind": "DIV_BY_ZERO_CERTAIN",
                                    "severity": "CRITICAL",
                                    "block_id": bid,
                                    "line": ins.line,
                                    "bounds": "[0, 0]",
                                    "message": f"Phép chia cho hằng số 0 tại dòng {ins.line}.",
                                }
                            )
                elif isinstance(ins.right, SSAVar):
                    rk = ins.right.key()
                    lo, hi = st.get_bounds(rk)
                    if rk not in nz and lo <= 0 <= hi:
                        akey = ("DIV_BY_ZERO_RISK", bid, ins.line)
                        if akey not in seen_alerts:
                            seen_alerts.add(akey)
                            bstr = f"[{_fmt_bound(lo)}, {_fmt_bound(hi)}]"
                            relational_alerts.append(
                                {
                                    "kind": "DIV_BY_ZERO_RISK",
                                    "severity": "HIGH",
                                    "block_id": bid,
                                    "line": ins.line,
                                    "bounds": bstr,
                                    "message": (
                                        f"Số chia {ins.right.format()} có miền {bstr} chứa 0 "
                                        f"và chưa có ràng buộc loại trừ."
                                    ),
                                }
                            )

            if isinstance(ins, AssertOp):
                st = _refine_cond(st, ins.cond, True, expr_defs, affine_defs, array_lengths, len_vars)
                nz = _get_nonzero_refined(ins.cond, True, expr_defs, nz)
            else:
                st = _transfer_inst(st, ins, array_lengths, len_vars, nz)

        invs = st.format_invariants(limit=24)
        # Prefer showing entry/refined invariants if block exit is unchanged
        if not invs and not in_states[bid].is_bottom():
            invs = in_states[bid].format_invariants(limit=24)
        block_states[str(bid)] = invs
        for item in invs:
            if item not in seen_inv and len(all_invariants) < 32:
                seen_inv.add(item)
                all_invariants.append(item)

    false_positives_eliminated = len(iv_oob_sites & proven_sites)
    summary = (
        f"Phân tích Octagon DBM ({len(variables)} biến, {iters} vòng lặp worklist) trên hàm '{fn.name}': "
        f"chứng minh {len(proven_safe_accesses)} truy cập mảng an toàn, "
        f"loại bỏ {false_positives_eliminated}/{len(iv_oob_sites)} cảnh báo giả từ phân tích Interval, "
        f"ghi nhận {len(relational_alerts)} cảnh báo quan hệ."
    )

    return {
        "ok": True,
        "function": fn.name,
        "language": fn.source_lang,
        "variables": variables,
        "invariants": all_invariants,
        "block_states": block_states,
        "proven_safe_accesses": proven_safe_accesses,
        "relational_alerts": relational_alerts,
        "interval_vs_octagon": {
            "interval_oob_alerts": len(iv_oob_sites),
            "octagon_proven_safe": len(proven_safe_accesses),
            "false_positives_eliminated": false_positives_eliminated,
        },
        "summary": summary,
    }


def analyze_octagon_source(
    code: str,
    language: str = "python",
    fn_name: Optional[str] = None,
) -> Dict[str, Any]:
    """Lift source code (python, typescript, c), optimize SSA, compute CFG, and run Octagon DBM."""
    fn, norm_lang, err = lift_function_from_source(code, language=language, fn_name=fn_name)
    if fn is None:
        return {
            "ok": False,
            "function": fn_name or "",
            "language": norm_lang,
            "variables": [],
            "invariants": [],
            "block_states": {},
            "proven_safe_accesses": [],
            "relational_alerts": [],
            "interval_vs_octagon": {
                "interval_oob_alerts": 0,
                "octagon_proven_safe": 0,
                "false_positives_eliminated": 0,
            },
            "summary": err or "Không thể phân tích Octagon.",
        }

    optimize_function_ssa(fn)
    cfg = compute_cfg_analysis(fn)
    return run_octagon_analysis(fn, cfg)
