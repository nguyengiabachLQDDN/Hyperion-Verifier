"""Zero-Dependency WebAssembly (.wasm) Binary Decoder, Encoder, and Stack-to-SSA Lifter."""

import base64
import binascii
from dataclasses import dataclass, field
import struct
from typing import Any, Dict, List, Optional, Set, Tuple

from hyperion.analysis.abstract_interp import run_abstract_interpretation
from hyperion.ir.cfg import compute_cfg_analysis
from hyperion.ir.optimizer import optimize_function_ssa
from hyperion.ir.ssa import (
    ArrayLoadOp,
    ArrayStoreOp,
    AssertOp,
    AssignOp,
    BasicBlock,
    BinaryOp,
    CallOp,
    CondBranchOp,
    Const,
    IRFunction,
    IRModule,
    IRType,
    IRValue,
    Instruction,
    JumpOp,
    PhiOp,
    ReturnOp,
    SSAVar,
    SinkOp,
    UnaryOp,
)
from hyperion.symbolic.engine import run_symbolic_execution


WASM_MAGIC = b"\x00asm"
WASM_VERSION_1 = 1

SECTION_NAMES: Dict[int, str] = {
    0: "custom",
    1: "type",
    2: "import",
    3: "function",
    4: "table",
    5: "memory",
    6: "global",
    7: "export",
    8: "start",
    9: "element",
    10: "code",
    11: "data",
    12: "datacount",
}

EXPORT_KIND_NAMES: Dict[int, str] = {
    0x00: "func",
    0x01: "table",
    0x02: "memory",
    0x03: "global",
}

VALTYPE_NAMES: Dict[int, str] = {
    0x7F: "i32",
    0x7E: "i64",
    0x7D: "f32",
    0x7C: "f64",
    0x70: "funcref",
    0x6F: "externref",
}


class WasmDecodeError(ValueError):
    """Raised when a WebAssembly binary violates format or LEB128 constraints."""


# ---------------------------------------------------------------------------
# LEB128 Binary Reader & Writer
# ---------------------------------------------------------------------------


class _ByteReader:
    def __init__(self, data: bytes) -> None:
        self.data = data
        self.pos = 0
        self.length = len(data)

    def remaining(self) -> int:
        return self.length - self.pos

    def read_byte(self) -> int:
        if self.pos >= self.length:
            raise WasmDecodeError(f"Unexpected EOF at offset {self.pos}")
        b = self.data[self.pos]
        self.pos += 1
        return b

    def read_bytes(self, n: int) -> bytes:
        if n < 0 or self.pos + n > self.length:
            raise WasmDecodeError(
                f"Unexpected EOF reading {n} bytes at offset {self.pos} (len={self.length})"
            )
        out = self.data[self.pos : self.pos + n]
        self.pos += n
        return out

    def read_u32_leb128(self) -> int:
        result = 0
        shift = 0
        for _ in range(5):
            b = self.read_byte()
            result |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                if shift == 28 and (b & 0xF0) != 0:
                    raise WasmDecodeError("u32 LEB128 integer overflow")
                return result
            shift += 7
        raise WasmDecodeError("u32 LEB128 exceeds 5 bytes")

    def read_s32_leb128(self) -> int:
        return self._read_signed_leb128(32, 5)

    def read_s64_leb128(self) -> int:
        return self._read_signed_leb128(64, 10)

    def read_s33_leb128(self) -> int:
        return self._read_signed_leb128(33, 5)

    def _read_signed_leb128(self, bits: int, max_bytes: int) -> int:
        result = 0
        shift = 0
        last_byte = 0
        for _ in range(max_bytes):
            last_byte = self.read_byte()
            result |= (last_byte & 0x7F) << shift
            shift += 7
            if (last_byte & 0x80) == 0:
                if shift < bits and (last_byte & 0x40) != 0:
                    result |= -(1 << shift)
                else:
                    # Mask and sign-extend to exact bit width
                    mask = (1 << bits) - 1
                    result &= mask
                    if result & (1 << (bits - 1)):
                        result -= 1 << bits
                return result
        raise WasmDecodeError(f"s{bits} LEB128 exceeds {max_bytes} bytes")

    def read_utf8_name(self) -> str:
        n = self.read_u32_leb128()
        raw = self.read_bytes(n)
        try:
            return raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise WasmDecodeError(f"Invalid UTF-8 name: {exc}") from exc


def encode_u32_leb128(val: int) -> bytes:
    if val < 0:
        raise ValueError(f"Unsigned LEB128 cannot encode negative integer: {val}")
    out = bytearray()
    while True:
        byte = val & 0x7F
        val >>= 7
        if val != 0:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            break
    return bytes(out)


def encode_s32_leb128(val: int) -> bytes:
    out = bytearray()
    more = True
    while more:
        byte = val & 0x7F
        val >>= 7
        if (val == 0 and (byte & 0x40) == 0) or (val == -1 and (byte & 0x40) != 0):
            more = False
        else:
            byte |= 0x80
        out.append(byte)
    return bytes(out)


def encode_s64_leb128(val: int) -> bytes:
    return encode_s32_leb128(val)


def _encode_vec(items: List[bytes]) -> bytes:
    return encode_u32_leb128(len(items)) + b"".join(items)


def _encode_section(section_id: int, payload: bytes) -> bytes:
    return bytes([section_id]) + encode_u32_leb128(len(payload)) + payload


def _encode_name(name: str) -> bytes:
    raw = name.encode("utf-8")
    return encode_u32_leb128(len(raw)) + raw


# ---------------------------------------------------------------------------
# Parsed WASM Module Structures
# ---------------------------------------------------------------------------


@dataclass
class WasmFuncType:
    params: List[int] = field(default_factory=list)
    results: List[int] = field(default_factory=list)


@dataclass
class WasmInst:
    pc: int
    opcode: int
    name: str
    immediates: Tuple[Any, ...] = ()


@dataclass
class WasmFuncBody:
    func_index: int
    type_index: int
    name: str
    params: List[int]
    results: List[int]
    locals_extra: List[int]
    instructions: List[WasmInst]


@dataclass
class ParsedWasmModule:
    wasm_version: int = 1
    byte_size: int = 0
    sections: List[Dict[str, Any]] = field(default_factory=list)
    types: List[WasmFuncType] = field(default_factory=list)
    imported_func_count: int = 0
    imported_func_names: Dict[int, str] = field(default_factory=dict)
    imported_func_types: Dict[int, int] = field(default_factory=dict)
    func_type_indices: List[int] = field(default_factory=list)
    memory_pages: int = 0
    memory_max_pages: Optional[int] = None
    exports: List[Dict[str, Any]] = field(default_factory=list)
    func_export_names: Dict[int, str] = field(default_factory=dict)
    bodies: List[WasmFuncBody] = field(default_factory=list)
    parse_errors: List[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Bytecode Instruction Decoder
# ---------------------------------------------------------------------------

_SIMPLE_OPCODES: Dict[int, str] = {
    0x00: "unreachable",
    0x01: "nop",
    0x05: "else",
    0x0B: "end",
    0x0F: "return",
    0x1A: "drop",
    0x1B: "select",
    0x45: "i32.eqz",
    0x46: "i32.eq",
    0x47: "i32.ne",
    0x48: "i32.lt_s",
    0x49: "i32.lt_u",
    0x4A: "i32.gt_s",
    0x4B: "i32.gt_u",
    0x4C: "i32.le_s",
    0x4D: "i32.le_u",
    0x4E: "i32.ge_s",
    0x4F: "i32.ge_u",
    0x50: "i64.eqz",
    0x51: "i64.eq",
    0x52: "i64.ne",
    0x53: "i64.lt_s",
    0x54: "i64.lt_u",
    0x55: "i64.gt_s",
    0x56: "i64.gt_u",
    0x57: "i64.le_s",
    0x58: "i64.le_u",
    0x59: "i64.ge_s",
    0x5A: "i64.ge_u",
    0x6A: "i32.add",
    0x6B: "i32.sub",
    0x6C: "i32.mul",
    0x6D: "i32.div_s",
    0x6E: "i32.div_u",
    0x6F: "i32.rem_s",
    0x70: "i32.rem_u",
    0x71: "i32.and",
    0x72: "i32.or",
    0x73: "i32.xor",
    0x74: "i32.shl",
    0x75: "i32.shr_s",
    0x76: "i32.shr_u",
    0x77: "i32.rotl",
    0x78: "i32.rotr",
    0x7C: "i64.add",
    0x7D: "i64.sub",
    0x7E: "i64.mul",
    0x7F: "i64.div_s",
    0x80: "i64.div_u",
    0x81: "i64.rem_s",
    0x82: "i64.rem_u",
    0x83: "i64.and",
    0x84: "i64.or",
    0x85: "i64.xor",
    0x86: "i64.shl",
    0x87: "i64.shr_s",
    0x88: "i64.shr_u",
    0xA7: "i32.wrap_i64",
    0xAC: "i64.extend_i32_s",
    0xAD: "i64.extend_i32_u",
}


def _decode_blocktype(reader: _ByteReader) -> Tuple[int, int]:
    """Decode WASM blocktype, returning (param_count, result_count)."""
    b = reader.data[reader.pos] if reader.pos < reader.length else 0x40
    if b == 0x40:
        reader.read_byte()
        return (0, 0)
    if b in (0x7F, 0x7E, 0x7D, 0x7C, 0x70, 0x6F):
        reader.read_byte()
        return (0, 1)
    # Multi-value type index encoded as s33
    _ = reader.read_s33_leb128()
    return (0, 0)


def _decode_instructions(reader: _ByteReader) -> List[WasmInst]:
    insts: List[WasmInst] = []
    idx = 0
    while reader.remaining() > 0:
        idx += 1
        op = reader.read_byte()
        if op in _SIMPLE_OPCODES:
            insts.append(WasmInst(pc=idx, opcode=op, name=_SIMPLE_OPCODES[op]))
        elif op in (0x02, 0x03, 0x04):
            bt = _decode_blocktype(reader)
            nm = {0x02: "block", 0x03: "loop", 0x04: "if"}[op]
            insts.append(WasmInst(pc=idx, opcode=op, name=nm, immediates=bt))
        elif op in (0x0C, 0x0D):
            depth = reader.read_u32_leb128()
            nm = "br" if op == 0x0C else "br_if"
            insts.append(WasmInst(pc=idx, opcode=op, name=nm, immediates=(depth,)))
        elif op == 0x0E:
            cnt = reader.read_u32_leb128()
            targets = tuple(reader.read_u32_leb128() for _ in range(cnt))
            default_t = reader.read_u32_leb128()
            insts.append(WasmInst(pc=idx, opcode=op, name="br_table", immediates=(targets, default_t)))
        elif op == 0x10:
            fidx = reader.read_u32_leb128()
            insts.append(WasmInst(pc=idx, opcode=op, name="call", immediates=(fidx,)))
        elif op == 0x11:
            tidx = reader.read_u32_leb128()
            tbl = reader.read_u32_leb128()
            insts.append(WasmInst(pc=idx, opcode=op, name="call_indirect", immediates=(tidx, tbl)))
        elif op in (0x20, 0x21, 0x22, 0x23, 0x24):
            lidx = reader.read_u32_leb128()
            nm = {
                0x20: "local.get",
                0x21: "local.set",
                0x22: "local.tee",
                0x23: "global.get",
                0x24: "global.set",
            }[op]
            insts.append(WasmInst(pc=idx, opcode=op, name=nm, immediates=(lidx,)))
        elif op in (0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F, 0x36, 0x37, 0x3A, 0x3B):
            align = reader.read_u32_leb128()
            offset = reader.read_u32_leb128()
            nm = "i32.load" if op < 0x36 else "i32.store"
            insts.append(WasmInst(pc=idx, opcode=op, name=nm, immediates=(align, offset)))
        elif op in (0x3F, 0x40):
            mem_idx = reader.read_byte()
            nm = "memory.size" if op == 0x3F else "memory.grow"
            insts.append(WasmInst(pc=idx, opcode=op, name=nm, immediates=(mem_idx,)))
        elif op == 0x41:
            val = reader.read_s32_leb128()
            insts.append(WasmInst(pc=idx, opcode=op, name="i32.const", immediates=(val,)))
        elif op == 0x42:
            val = reader.read_s64_leb128()
            insts.append(WasmInst(pc=idx, opcode=op, name="i64.const", immediates=(val,)))
        elif op == 0x43:
            raw = reader.read_bytes(4)
            fval = struct.unpack("<f", raw)[0]
            insts.append(WasmInst(pc=idx, opcode=op, name="f32.const", immediates=(fval,)))
        elif op == 0x44:
            raw = reader.read_bytes(8)
            dval = struct.unpack("<d", raw)[0]
            insts.append(WasmInst(pc=idx, opcode=op, name="f64.const", immediates=(dval,)))
        else:
            raise WasmDecodeError(f"Unsupported WASM opcode 0x{op:02x} at instruction #{idx}")
    return insts


def parse_wasm_binary(data: bytes) -> ParsedWasmModule:
    """Parse WebAssembly binary (.wasm) header and sections into structured representation."""
    parsed = ParsedWasmModule(byte_size=len(data))
    if not isinstance(data, (bytes, bytearray, memoryview)):
        parsed.parse_errors.append("Dữ liệu đầu vào phải là kiểu bytes.")
        return parsed

    raw_bytes = bytes(data)
    if len(raw_bytes) < 8:
        parsed.parse_errors.append(
            f"Tệp WASM quá ngắn ({len(raw_bytes)} byte); cần tối thiểu 8 byte header (\\x00asm + version)."
        )
        return parsed

    if raw_bytes[:4] != WASM_MAGIC:
        parsed.parse_errors.append(
            f"Magic header WASM không hợp lệ: {raw_bytes[:4]!r} (kỳ vọng b'\\x00asm')."
        )
        return parsed

    version = struct.unpack("<I", raw_bytes[4:8])[0]
    parsed.wasm_version = version
    if version != WASM_VERSION_1:
        parsed.parse_errors.append(f"Phiên bản WASM không được hỗ trợ: {version} (chỉ hỗ trợ version 1).")
        return parsed

    reader = _ByteReader(raw_bytes)
    reader.pos = 8
    raw_code_bodies: List[bytes] = []

    try:
        while reader.remaining() > 0:
            sec_id = reader.read_byte()
            sec_size = reader.read_u32_leb128()
            sec_payload = reader.read_bytes(sec_size)
            sec_name = SECTION_NAMES.get(sec_id, f"unknown_{sec_id}")
            parsed.sections.append({"id": sec_id, "name": sec_name, "size": sec_size})
            sub = _ByteReader(sec_payload)

            if sec_id == 1:  # Type section
                count = sub.read_u32_leb128()
                for _ in range(count):
                    form = sub.read_byte()
                    if form != 0x60:
                        raise WasmDecodeError(f"Expected functype form 0x60, got 0x{form:02x}")
                    p_cnt = sub.read_u32_leb128()
                    p_types = [sub.read_byte() for _ in range(p_cnt)]
                    r_cnt = sub.read_u32_leb128()
                    r_types = [sub.read_byte() for _ in range(r_cnt)]
                    parsed.types.append(WasmFuncType(params=p_types, results=r_types))

            elif sec_id == 2:  # Import section (track imported function/memory indices cleanly)
                count = sub.read_u32_leb128()
                for _ in range(count):
                    mod_nm = sub.read_utf8_name()
                    field_nm = sub.read_utf8_name()
                    kind = sub.read_byte()
                    if kind == 0x00:  # func
                        tidx = sub.read_u32_leb128()
                        fidx = parsed.imported_func_count
                        parsed.imported_func_count += 1
                        parsed.imported_func_names[fidx] = f"{mod_nm}.{field_nm}"
                        parsed.imported_func_types[fidx] = tidx
                    elif kind == 0x01:  # table
                        _ = sub.read_byte()
                        lim_flag = sub.read_byte()
                        _ = sub.read_u32_leb128()
                        if lim_flag & 1:
                            _ = sub.read_u32_leb128()
                    elif kind == 0x02:  # memory
                        lim_flag = sub.read_byte()
                        min_p = sub.read_u32_leb128()
                        max_p = sub.read_u32_leb128() if (lim_flag & 1) else None
                        parsed.memory_pages = max(parsed.memory_pages, min_p)
                        if max_p is not None:
                            parsed.memory_max_pages = max_p
                    elif kind == 0x03:  # global
                        _ = sub.read_byte()
                        _ = sub.read_byte()

            elif sec_id == 3:  # Function section
                count = sub.read_u32_leb128()
                for _ in range(count):
                    parsed.func_type_indices.append(sub.read_u32_leb128())

            elif sec_id == 5:  # Memory section
                count = sub.read_u32_leb128()
                for _ in range(count):
                    flags = sub.read_byte()
                    min_pages = sub.read_u32_leb128()
                    max_pages = sub.read_u32_leb128() if (flags & 0x01) else None
                    parsed.memory_pages = max(parsed.memory_pages, min_pages)
                    parsed.memory_max_pages = max_pages

            elif sec_id == 7:  # Export section
                count = sub.read_u32_leb128()
                for _ in range(count):
                    ename = sub.read_utf8_name()
                    ekind = sub.read_byte()
                    eidx = sub.read_u32_leb128()
                    parsed.exports.append(
                        {
                            "name": ename,
                            "kind": EXPORT_KIND_NAMES.get(ekind, f"kind_{ekind}"),
                            "index": eidx,
                        }
                    )
                    if ekind == 0x00 and eidx not in parsed.func_export_names:
                        parsed.func_export_names[eidx] = ename

            elif sec_id == 10:  # Code section
                count = sub.read_u32_leb128()
                for _ in range(count):
                    bsize = sub.read_u32_leb128()
                    raw_code_bodies.append(sub.read_bytes(bsize))
            else:
                # Safely skip Custom, Table, Global, Start, Element, Data, DataCount
                continue

        # Decode each function body
        for local_fidx, body_bytes in enumerate(raw_code_bodies):
            abs_fidx = parsed.imported_func_count + local_fidx
            type_idx = (
                parsed.func_type_indices[local_fidx]
                if local_fidx < len(parsed.func_type_indices)
                else 0
            )
            ftype = parsed.types[type_idx] if type_idx < len(parsed.types) else WasmFuncType()
            fname = parsed.func_export_names.get(abs_fidx, f"func_{abs_fidx}")

            br = _ByteReader(body_bytes)
            local_decl_cnt = br.read_u32_leb128()
            locals_extra: List[int] = []
            for _ in range(local_decl_cnt):
                lcnt = br.read_u32_leb128()
                ltype = br.read_byte()
                locals_extra.extend([ltype] * min(lcnt, 1024))

            insts = _decode_instructions(br)
            parsed.bodies.append(
                WasmFuncBody(
                    func_index=abs_fidx,
                    type_index=type_idx,
                    name=fname,
                    params=list(ftype.params),
                    results=list(ftype.results),
                    locals_extra=locals_extra,
                    instructions=insts,
                )
            )
    except WasmDecodeError as exc:
        parsed.parse_errors.append(str(exc))

    return parsed


# ---------------------------------------------------------------------------
# Stack-to-SSA Lifter
# ---------------------------------------------------------------------------


def _replace_var_in_value(val: IRValue, old_key: str, new_var: SSAVar) -> IRValue:
    if isinstance(val, SSAVar) and val.key() == old_key:
        return new_var
    return val


def _rewrite_uses_in_blocks(
    fn: IRFunction,
    block_ids: Set[int],
    replacements: Dict[str, SSAVar],
) -> None:
    """Rewrite pre-loop SSA variable uses inside loop blocks to their loop-header Phi vars."""
    if not replacements:
        return

    def sub(v: IRValue) -> IRValue:
        if isinstance(v, SSAVar) and v.key() in replacements:
            return replacements[v.key()]
        return v

    for bid in block_ids:
        blk = fn.blocks.get(bid)
        if blk is None:
            continue
        for ins in blk.instructions:
            if isinstance(ins, AssignOp):
                ins.src = sub(ins.src)
            elif isinstance(ins, UnaryOp):
                ins.operand = sub(ins.operand)
            elif isinstance(ins, BinaryOp):
                ins.left = sub(ins.left)
                ins.right = sub(ins.right)
            elif isinstance(ins, PhiOp):
                ins.incomings = [(pb, sub(pv)) for pb, pv in ins.incomings]
            elif isinstance(ins, CondBranchOp):
                ins.cond = sub(ins.cond)
            elif isinstance(ins, CallOp):
                ins.args = [sub(a) for a in ins.args]
            elif isinstance(ins, SinkOp):
                ins.args = [sub(a) for a in ins.args]
            elif isinstance(ins, AssertOp):
                ins.cond = sub(ins.cond)
            elif isinstance(ins, ArrayLoadOp):
                ins.array = sub(ins.array)
                ins.index = sub(ins.index)
            elif isinstance(ins, ArrayStoreOp):
                ins.array = sub(ins.array)
                ins.index = sub(ins.index)
                ins.value = sub(ins.value)
            elif isinstance(ins, ReturnOp):
                if ins.value is not None:
                    ins.value = sub(ins.value)


@dataclass
class _ControlFrame:
    kind: str  # "func" | "block" | "loop" | "if"
    has_result: bool
    stack_height: int
    entry_env: Dict[int, SSAVar]
    br_target: BasicBlock
    end_block: BasicBlock
    else_block: Optional[BasicBlock] = None
    has_else: bool = False
    pre_block_id: int = -1
    loop_start_block_id: int = -1
    incoming_envs: List[Tuple[int, Dict[int, SSAVar], Optional[IRValue]]] = field(default_factory=list)
    back_edges: List[Tuple[int, Dict[int, SSAVar]]] = field(default_factory=list)
    entered_unreachable: bool = False


class _WasmSSABuilder:
    def __init__(self, fn: IRFunction) -> None:
        self.fn = fn
        self._next_block_id = 0
        self._next_inst_id = 1
        self._versions: Dict[str, int] = {}
        self.locals_env: Dict[int, SSAVar] = {}
        self.local_names: Dict[int, str] = {}

        entry = self.new_block("entry")
        self.fn.entry_id = entry.id
        self.cur_block = entry

    def new_block(self, label: str) -> BasicBlock:
        bid = self._next_block_id
        self._next_block_id += 1
        blk = BasicBlock(id=bid, label=label)
        self.fn.blocks[bid] = blk
        return blk

    def new_var(self, base: str, ir_type: IRType = IRType.INT) -> SSAVar:
        ver = self._versions.get(base, 0)
        self._versions[base] = ver + 1
        return SSAVar(name=base, version=ver, ir_type=ir_type)

    def emit(self, ins: Instruction, block: Optional[BasicBlock] = None) -> Instruction:
        target = block or self.cur_block
        ins.id = self._next_inst_id
        self._next_inst_id += 1
        target.instructions.append(ins)
        return ins

    def link(self, src_id: int, dst_id: int) -> None:
        src = self.fn.blocks[src_id]
        dst = self.fn.blocks[dst_id]
        if dst_id not in src.succs:
            src.succs.append(dst_id)
        if src_id not in dst.preds:
            dst.preds.append(src_id)

    def snapshot_locals(self) -> Dict[int, SSAVar]:
        return dict(self.locals_env)

    def restore_locals(self, env: Dict[int, SSAVar]) -> None:
        self.locals_env = dict(env)

    def get_local(self, idx: int) -> IRValue:
        if idx in self.locals_env:
            return self.locals_env[idx]
        nm = self.local_names.setdefault(idx, f"local_{idx}")
        v = self.new_var(nm, IRType.INT)
        self.locals_env[idx] = v
        return v

    def set_local(self, idx: int, val: IRValue, line: int) -> SSAVar:
        nm = self.local_names.setdefault(idx, f"local_{idx}")
        dest = self.new_var(nm, val.ir_type if val.ir_type != IRType.ANY else IRType.INT)
        self.emit(AssignOp(dest=dest, line=line, src=val))
        self.locals_env[idx] = dest
        return dest


_BINOP_MAP: Dict[str, Tuple[str, IRType]] = {
    "i32.add": ("+", IRType.INT),
    "i32.sub": ("-", IRType.INT),
    "i32.mul": ("*", IRType.INT),
    "i32.div_s": ("//", IRType.INT),
    "i32.div_u": ("//", IRType.INT),
    "i32.rem_s": ("%", IRType.INT),
    "i32.rem_u": ("%", IRType.INT),
    "i32.and": ("&", IRType.INT),
    "i32.or": ("|", IRType.INT),
    "i32.xor": ("^", IRType.INT),
    "i32.shl": ("<<", IRType.INT),
    "i32.shr_s": (">>", IRType.INT),
    "i32.shr_u": (">>", IRType.INT),
    "i64.add": ("+", IRType.INT),
    "i64.sub": ("-", IRType.INT),
    "i64.mul": ("*", IRType.INT),
    "i64.div_s": ("//", IRType.INT),
    "i64.div_u": ("//", IRType.INT),
    "i64.rem_s": ("%", IRType.INT),
    "i64.rem_u": ("%", IRType.INT),
    "i64.and": ("&", IRType.INT),
    "i64.or": ("|", IRType.INT),
    "i64.xor": ("^", IRType.INT),
    "i64.shl": ("<<", IRType.INT),
    "i64.shr_s": (">>", IRType.INT),
    "i64.shr_u": (">>", IRType.INT),
    "i32.eq": ("==", IRType.BOOL),
    "i32.ne": ("!=", IRType.BOOL),
    "i32.lt_s": ("<", IRType.BOOL),
    "i32.lt_u": ("<", IRType.BOOL),
    "i32.gt_s": (">", IRType.BOOL),
    "i32.gt_u": (">", IRType.BOOL),
    "i32.le_s": ("<=", IRType.BOOL),
    "i32.le_u": ("<=", IRType.BOOL),
    "i32.ge_s": (">=", IRType.BOOL),
    "i32.ge_u": (">=", IRType.BOOL),
    "i64.eq": ("==", IRType.BOOL),
    "i64.ne": ("!=", IRType.BOOL),
    "i64.lt_s": ("<", IRType.BOOL),
    "i64.lt_u": ("<", IRType.BOOL),
    "i64.gt_s": (">", IRType.BOOL),
    "i64.gt_u": (">", IRType.BOOL),
    "i64.le_s": ("<=", IRType.BOOL),
    "i64.le_u": ("<=", IRType.BOOL),
    "i64.ge_s": (">=", IRType.BOOL),
    "i64.ge_u": (">=", IRType.BOOL),
}


def _lift_wasm_function(
    parsed: ParsedWasmModule,
    body: WasmFuncBody,
    source_file: str,
) -> IRFunction:
    fn = IRFunction(
        name=body.name,
        source_lang="wasm",
        source_file=source_file,
        line_start=1,
        line_end=max(1, len(body.instructions)),
        source_code=f";; wasm func {body.name} (index={body.func_index}, instructions={len(body.instructions)})",
    )
    b = _WasmSSABuilder(fn)

    # Declare parameters as locals 0..len(params)-1
    for idx, _ptype in enumerate(body.params):
        pname = f"p{idx}"
        b.local_names[idx] = pname
        pvar = b.new_var(pname, IRType.INT)
        fn.params.append(pvar)
        b.locals_env[idx] = pvar

    # Initialize extra locals to 0
    base_extra = len(body.params)
    for offset, _ltype in enumerate(body.locals_extra):
        lidx = base_extra + offset
        b.local_names[lidx] = f"local_{lidx}"
        b.set_local(lidx, Const(value=0, ir_type=IRType.INT), line=1)

    # Allocate symbolic linear-memory buffer ONLY if the function touches memory
    uses_memory = any(ins.name in ("i32.load", "i32.store") for ins in body.instructions)
    mem_var: Optional[SSAVar] = None
    mem_window = 64 if parsed.memory_pages <= 1 else min(parsed.memory_pages * 64, 256)
    if uses_memory:
        mem_var = b.new_var("wasm_mem", IRType.ARRAY)
        fn.array_lengths["wasm_mem"] = mem_window
        b.emit(
            CallOp(
                dest=mem_var,
                line=1,
                callee="alloc_array",
                args=[Const(value=mem_window, ir_type=IRType.INT)],
            )
        )

    func_has_result = len(body.results) > 0
    func_end_blk = b.new_block("func_end")
    frames: List[_ControlFrame] = [
        _ControlFrame(
            kind="func",
            has_result=func_has_result,
            stack_height=0,
            entry_env=b.snapshot_locals(),
            br_target=func_end_blk,
            end_block=func_end_blk,
        )
    ]
    stack: List[IRValue] = []
    unreachable = False

    def pop_val() -> IRValue:
        if stack:
            return stack.pop()
        return Const(value=0, ir_type=IRType.INT)

    def peek_val() -> IRValue:
        if stack:
            return stack[-1]
        return Const(value=0, ir_type=IRType.INT)

    def merge_incoming(
        join_blk: BasicBlock,
        incomings: List[Tuple[int, Dict[int, SSAVar], Optional[IRValue]]],
        has_res: bool,
        line: int,
    ) -> Tuple[Dict[int, SSAVar], Optional[IRValue]]:
        if not incomings:
            return b.snapshot_locals(), None
        if len(incomings) == 1:
            _, env0, r0 = incomings[0]
            return dict(env0), r0

        # Deduplicate predecessor IDs (keep last if same block appears twice)
        dedup: Dict[int, Tuple[Dict[int, SSAVar], Optional[IRValue]]] = {}
        order: List[int] = []
        for pid, env_i, r_i in incomings:
            if pid not in dedup:
                order.append(pid)
            dedup[pid] = (env_i, r_i)

        merged_env: Dict[int, SSAVar] = {}
        all_local_idxs = sorted({k for env_i, _ in dedup.values() for k in env_i.keys()})
        for lidx in all_local_idxs:
            pairs: List[Tuple[int, IRValue]] = []
            for pid in order:
                env_i, _ = dedup[pid]
                v_i = env_i.get(lidx)
                if v_i is not None:
                    pairs.append((pid, v_i))
            if not pairs:
                continue
            first_v = pairs[0][1]
            if all(isinstance(v, SSAVar) and isinstance(first_v, SSAVar) and v.key() == first_v.key() for _, v in pairs):
                assert isinstance(first_v, SSAVar)
                merged_env[lidx] = first_v
            else:
                nm = b.local_names.get(lidx, f"local_{lidx}")
                phi_v = b.new_var(nm, IRType.INT)
                b.emit(PhiOp(dest=phi_v, line=line, incomings=pairs), block=join_blk)
                merged_env[lidx] = phi_v

        merged_res: Optional[IRValue] = None
        if has_res:
            res_pairs: List[Tuple[int, IRValue]] = []
            for pid in order:
                _, r_i = dedup[pid]
                if r_i is not None:
                    res_pairs.append((pid, r_i))
            if len(res_pairs) == 1:
                merged_res = res_pairs[0][1]
            elif len(res_pairs) >= 2:
                if all(v == res_pairs[0][1] for _, v in res_pairs):
                    merged_res = res_pairs[0][1]
                else:
                    phi_r = b.new_var("blk_res", IRType.INT)
                    b.emit(PhiOp(dest=phi_r, line=line, incomings=res_pairs), block=join_blk)
                    merged_res = phi_r

        return merged_env, merged_res

    def lookup_callee(fidx: int) -> Tuple[str, int, int]:
        if fidx in parsed.imported_func_names:
            cname = parsed.imported_func_names[fidx]
            tidx = parsed.imported_func_types.get(fidx, 0)
            ft = parsed.types[tidx] if tidx < len(parsed.types) else WasmFuncType()
            return cname, len(ft.params), len(ft.results)
        cname = parsed.func_export_names.get(fidx, f"func_{fidx}")
        local_idx = fidx - parsed.imported_func_count
        if 0 <= local_idx < len(parsed.func_type_indices):
            tidx = parsed.func_type_indices[local_idx]
            ft = parsed.types[tidx] if tidx < len(parsed.types) else WasmFuncType()
            return cname, len(ft.params), len(ft.results)
        return cname, 0, 0

    for inst in body.instructions:
        ln = inst.pc
        nm = inst.name

        # Structured control flow opcodes are tracked even inside unreachable sections
        if nm == "block":
            _, res_cnt = inst.immediates
            end_blk = b.new_block(f"block_end_{ln}")
            frames.append(
                _ControlFrame(
                    kind="block",
                    has_result=(res_cnt > 0),
                    stack_height=len(stack),
                    entry_env=b.snapshot_locals(),
                    br_target=end_blk,
                    end_block=end_blk,
                    entered_unreachable=unreachable,
                )
            )
            continue

        if nm == "loop":
            _, res_cnt = inst.immediates
            hdr_blk = b.new_block(f"loop_hdr_{ln}")
            end_blk = b.new_block(f"loop_end_{ln}")
            pre_bid = b.cur_block.id
            pre_env = b.snapshot_locals()
            if not unreachable and not b.cur_block.is_terminated():
                b.emit(JumpOp(line=ln, target=hdr_blk.id))
                b.link(b.cur_block.id, hdr_blk.id)
            b.cur_block = hdr_blk
            frames.append(
                _ControlFrame(
                    kind="loop",
                    has_result=(res_cnt > 0),
                    stack_height=len(stack),
                    entry_env=pre_env,
                    br_target=hdr_blk,
                    end_block=end_blk,
                    pre_block_id=pre_bid,
                    loop_start_block_id=hdr_blk.id,
                    entered_unreachable=unreachable,
                )
            )
            continue

        if nm == "if":
            _, res_cnt = inst.immediates
            cond_v = pop_val() if not unreachable else Const(value=False, ir_type=IRType.BOOL)
            then_blk = b.new_block(f"if_then_{ln}")
            else_blk = b.new_block(f"if_else_{ln}")
            end_blk = b.new_block(f"if_end_{ln}")
            entry_env = b.snapshot_locals()
            if not unreachable and not b.cur_block.is_terminated():
                b.emit(
                    CondBranchOp(
                        line=ln,
                        cond=cond_v,
                        true_target=then_blk.id,
                        false_target=else_blk.id,
                    )
                )
                b.link(b.cur_block.id, then_blk.id)
                b.link(b.cur_block.id, else_blk.id)
            frames.append(
                _ControlFrame(
                    kind="if",
                    has_result=(res_cnt > 0),
                    stack_height=len(stack),
                    entry_env=entry_env,
                    br_target=end_blk,
                    end_block=end_blk,
                    else_block=else_blk,
                    entered_unreachable=unreachable,
                )
            )
            b.cur_block = then_blk
            continue

        if nm == "else":
            if len(frames) <= 1 or frames[-1].kind != "if":
                continue
            fr = frames[-1]
            if not unreachable and not b.cur_block.is_terminated():
                res_v = pop_val() if (fr.has_result and len(stack) > fr.stack_height) else None
                fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
                b.emit(JumpOp(line=ln, target=fr.end_block.id))
                b.link(b.cur_block.id, fr.end_block.id)
            fr.has_else = True
            del stack[fr.stack_height :]
            b.restore_locals(fr.entry_env)
            assert fr.else_block is not None
            b.cur_block = fr.else_block
            unreachable = fr.entered_unreachable
            continue

        if nm == "end":
            if not frames:
                break
            fr = frames.pop()

            if fr.kind == "func":
                if not unreachable and not b.cur_block.is_terminated():
                    ret_v = pop_val() if (fr.has_result and stack) else None
                    if fr.incoming_envs:
                        fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), ret_v))
                        b.emit(JumpOp(line=ln, target=fr.end_block.id))
                        b.link(b.cur_block.id, fr.end_block.id)
                    else:
                        b.emit(ReturnOp(line=ln, value=ret_v))
                if fr.incoming_envs:
                    b.cur_block = fr.end_block
                    m_env, m_res = merge_incoming(fr.end_block, fr.incoming_envs, fr.has_result, ln)
                    b.restore_locals(m_env)
                    b.emit(ReturnOp(line=ln, value=m_res if fr.has_result else None))
                else:
                    # Remove unused func_end block
                    if not fr.end_block.preds and not fr.end_block.instructions and fr.end_block.id != fn.entry_id:
                        fn.blocks.pop(fr.end_block.id, None)
                break

            if fr.kind == "if":
                if not unreachable and not b.cur_block.is_terminated():
                    res_v = pop_val() if (fr.has_result and len(stack) > fr.stack_height) else None
                    fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
                    b.emit(JumpOp(line=ln, target=fr.end_block.id))
                    b.link(b.cur_block.id, fr.end_block.id)
                if not fr.has_else and not fr.entered_unreachable:
                    assert fr.else_block is not None
                    fr.incoming_envs.append((fr.else_block.id, dict(fr.entry_env), None))
                    b.emit(JumpOp(line=ln, target=fr.end_block.id), block=fr.else_block)
                    b.link(fr.else_block.id, fr.end_block.id)
                del stack[fr.stack_height :]
                if fr.incoming_envs:
                    b.cur_block = fr.end_block
                    m_env, m_res = merge_incoming(fr.end_block, fr.incoming_envs, fr.has_result, ln)
                    b.restore_locals(m_env)
                    if fr.has_result and m_res is not None:
                        stack.append(m_res)
                    unreachable = False
                else:
                    b.cur_block = fr.end_block
                    if not fr.end_block.preds and fr.end_block.id != fn.entry_id:
                        fn.blocks.pop(fr.end_block.id, None)
                    unreachable = True
                continue

            if fr.kind == "block":
                if not unreachable and not b.cur_block.is_terminated():
                    res_v = pop_val() if (fr.has_result and len(stack) > fr.stack_height) else None
                    fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
                    b.emit(JumpOp(line=ln, target=fr.end_block.id))
                    b.link(b.cur_block.id, fr.end_block.id)
                del stack[fr.stack_height :]
                if fr.incoming_envs:
                    b.cur_block = fr.end_block
                    m_env, m_res = merge_incoming(fr.end_block, fr.incoming_envs, fr.has_result, ln)
                    b.restore_locals(m_env)
                    if fr.has_result and m_res is not None:
                        stack.append(m_res)
                    unreachable = False
                else:
                    b.cur_block = fr.end_block
                    if not fr.end_block.preds and fr.end_block.id != fn.entry_id:
                        fn.blocks.pop(fr.end_block.id, None)
                    unreachable = True
                continue

            if fr.kind == "loop":
                if not unreachable and not b.cur_block.is_terminated():
                    res_v = pop_val() if (fr.has_result and len(stack) > fr.stack_height) else None
                    fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
                    b.emit(JumpOp(line=ln, target=fr.end_block.id))
                    b.link(b.cur_block.id, fr.end_block.id)

                # Synthesize loop-header PhiOps and rewrite pre-loop uses inside loop blocks
                if fr.back_edges:
                    hdr_blk = fr.br_target
                    loop_blocks = {
                        bid
                        for bid in fn.blocks
                        if bid >= fr.loop_start_block_id and bid != fr.end_block.id
                    }
                    phi_insts: List[PhiOp] = []
                    replacements: Dict[str, SSAVar] = {}
                    for lidx, pre_v in sorted(fr.entry_env.items()):
                        changed_in_loop = any(
                            benv.get(lidx) is not None and benv[lidx].key() != pre_v.key()
                            for _, benv in fr.back_edges
                        )
                        if changed_in_loop:
                            nm_l = b.local_names.get(lidx, f"local_{lidx}")
                            phi_v = b.new_var(nm_l, pre_v.ir_type)
                            replacements[pre_v.key()] = phi_v
                            incomes: List[Tuple[int, IRValue]] = [(fr.pre_block_id, pre_v)]
                            seen_back: Set[int] = set()
                            for b_pid, benv in fr.back_edges:
                                if b_pid in seen_back:
                                    continue
                                seen_back.add(b_pid)
                                bv = benv.get(lidx, pre_v)
                                if bv.key() == pre_v.key():
                                    bv = phi_v
                                incomes.append((b_pid, bv))
                            phi_insts.append(
                                PhiOp(
                                    id=b._next_inst_id,
                                    dest=phi_v,
                                    line=ln,
                                    incomings=incomes,
                                )
                            )
                            b._next_inst_id += 1
                    if replacements:
                        _rewrite_uses_in_blocks(fn, loop_blocks, replacements)
                        # Update incoming_envs & back_edges across this loop and any enclosing frames
                        # whose edges originated inside loop_blocks (e.g. br_if exiting to outer block)
                        for target_fr in [fr] + frames:
                            if target_fr.incoming_envs:
                                target_fr.incoming_envs = [
                                    (
                                        pid,
                                        (
                                            {k: replacements.get(v.key(), v) for k, v in e_i.items()}
                                            if pid in loop_blocks
                                            else e_i
                                        ),
                                        (
                                            replacements.get(r_i.key(), r_i)
                                            if (pid in loop_blocks and isinstance(r_i, SSAVar))
                                            else r_i
                                        ),
                                    )
                                    for pid, e_i, r_i in target_fr.incoming_envs
                                ]
                            if target_fr.back_edges:
                                target_fr.back_edges = [
                                    (
                                        pid,
                                        (
                                            {k: replacements.get(v.key(), v) for k, v in e_i.items()}
                                            if pid in loop_blocks
                                            else e_i
                                        ),
                                    )
                                    for pid, e_i in target_fr.back_edges
                                ]
                    if phi_insts:
                        hdr_blk.instructions = phi_insts + hdr_blk.instructions

                del stack[fr.stack_height :]
                if fr.incoming_envs:
                    b.cur_block = fr.end_block
                    m_env, m_res = merge_incoming(fr.end_block, fr.incoming_envs, fr.has_result, ln)
                    b.restore_locals(m_env)
                    if fr.has_result and m_res is not None:
                        stack.append(m_res)
                    unreachable = False
                else:
                    b.cur_block = fr.end_block
                    if not fr.end_block.preds and fr.end_block.id != fn.entry_id:
                        fn.blocks.pop(fr.end_block.id, None)
                    unreachable = True
                continue

        if unreachable:
            continue

        # Executable instructions
        if nm == "nop":
            continue

        if nm == "unreachable":
            b.emit(
                AssertOp(
                    line=ln,
                    cond=Const(value=False, ir_type=IRType.BOOL),
                    message="wasm_unreachable_trap",
                )
            )
            unreachable = True
            continue

        if nm == "return":
            ret_v = pop_val() if (func_has_result and stack) else None
            b.emit(ReturnOp(line=ln, value=ret_v))
            unreachable = True
            continue

        if nm == "br":
            depth = int(inst.immediates[0])
            target_fr = frames[max(0, len(frames) - 1 - depth)]
            if target_fr.kind == "loop":
                target_fr.back_edges.append((b.cur_block.id, b.snapshot_locals()))
            else:
                res_v = pop_val() if (target_fr.has_result and stack) else None
                target_fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
            b.emit(JumpOp(line=ln, target=target_fr.br_target.id))
            b.link(b.cur_block.id, target_fr.br_target.id)
            unreachable = True
            continue

        if nm == "br_if":
            depth = int(inst.immediates[0])
            cond_v = pop_val()
            target_fr = frames[max(0, len(frames) - 1 - depth)]
            cont_blk = b.new_block(f"br_cont_{ln}")
            if target_fr.kind == "loop":
                target_fr.back_edges.append((b.cur_block.id, b.snapshot_locals()))
            else:
                res_v = peek_val() if (target_fr.has_result and stack) else None
                target_fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
            b.emit(
                CondBranchOp(
                    line=ln,
                    cond=cond_v,
                    true_target=target_fr.br_target.id,
                    false_target=cont_blk.id,
                )
            )
            b.link(b.cur_block.id, target_fr.br_target.id)
            b.link(b.cur_block.id, cont_blk.id)
            b.cur_block = cont_blk
            continue

        if nm == "br_table":
            targets, default_d = inst.immediates
            _idx_v = pop_val()
            target_fr = frames[max(0, len(frames) - 1 - int(default_d))]
            if target_fr.kind == "loop":
                target_fr.back_edges.append((b.cur_block.id, b.snapshot_locals()))
            else:
                res_v = pop_val() if (target_fr.has_result and stack) else None
                target_fr.incoming_envs.append((b.cur_block.id, b.snapshot_locals(), res_v))
            b.emit(JumpOp(line=ln, target=target_fr.br_target.id))
            b.link(b.cur_block.id, target_fr.br_target.id)
            unreachable = True
            continue

        if nm == "drop":
            pop_val()
            continue

        if nm == "select":
            c_v = pop_val()
            false_v = pop_val()
            true_v = pop_val()
            dest = b.new_var("sel", IRType.INT)
            b.emit(CallOp(dest=dest, line=ln, callee="select", args=[c_v, true_v, false_v]))
            stack.append(dest)
            continue

        if nm == "local.get":
            lidx = int(inst.immediates[0])
            stack.append(b.get_local(lidx))
            continue

        if nm == "local.set":
            lidx = int(inst.immediates[0])
            v = pop_val()
            b.set_local(lidx, v, line=ln)
            continue

        if nm == "local.tee":
            lidx = int(inst.immediates[0])
            v = peek_val()
            dest = b.set_local(lidx, v, line=ln)
            if stack:
                stack[-1] = dest
            else:
                stack.append(dest)
            continue

        if nm == "global.get":
            gidx = int(inst.immediates[0])
            stack.append(b.new_var(f"global_{gidx}", IRType.INT))
            continue

        if nm == "global.set":
            gidx = int(inst.immediates[0])
            v = pop_val()
            gvar = b.new_var(f"global_{gidx}", IRType.INT)
            b.emit(AssignOp(dest=gvar, line=ln, src=v))
            continue

        if nm in ("i32.const", "i64.const"):
            stack.append(Const(value=int(inst.immediates[0]), ir_type=IRType.INT))
            continue

        if nm in ("f32.const", "f64.const"):
            stack.append(Const(value=float(inst.immediates[0]), ir_type=IRType.FLOAT))
            continue

        if nm in ("i32.eqz", "i64.eqz"):
            a = pop_val()
            dest = b.new_var("cmp", IRType.BOOL)
            b.emit(
                BinaryOp(
                    dest=dest,
                    line=ln,
                    op="==",
                    left=a,
                    right=Const(value=0, ir_type=IRType.INT),
                )
            )
            stack.append(dest)
            continue

        if nm in _BINOP_MAP:
            rhs = pop_val()
            lhs = pop_val()
            sym, rtype = _BINOP_MAP[nm]
            dest = b.new_var("cmp" if rtype == IRType.BOOL else "t", rtype)
            b.emit(BinaryOp(dest=dest, line=ln, op=sym, left=lhs, right=rhs))
            stack.append(dest)
            continue

        if nm == "i32.load":
            _align, offset = inst.immediates
            addr = pop_val()
            eff_idx: IRValue = addr
            if offset != 0:
                eff_v = b.new_var("addr", IRType.INT)
                b.emit(
                    BinaryOp(
                        dest=eff_v,
                        line=ln,
                        op="+",
                        left=addr,
                        right=Const(value=int(offset), ir_type=IRType.INT),
                    )
                )
                eff_idx = eff_v
            dest = b.new_var("mem_val", IRType.INT)
            assert mem_var is not None
            b.emit(
                ArrayLoadOp(
                    dest=dest,
                    line=ln,
                    array=mem_var,
                    index=eff_idx,
                    known_length=mem_window,
                )
            )
            stack.append(dest)
            continue

        if nm == "i32.store":
            _align, offset = inst.immediates
            val = pop_val()
            addr = pop_val()
            eff_idx = addr
            if offset != 0:
                eff_v = b.new_var("addr", IRType.INT)
                b.emit(
                    BinaryOp(
                        dest=eff_v,
                        line=ln,
                        op="+",
                        left=addr,
                        right=Const(value=int(offset), ir_type=IRType.INT),
                    )
                )
                eff_idx = eff_v
            assert mem_var is not None
            b.emit(
                ArrayStoreOp(
                    line=ln,
                    array=mem_var,
                    index=eff_idx,
                    value=val,
                    known_length=mem_window,
                )
            )
            continue

        if nm == "memory.size":
            stack.append(Const(value=max(0, parsed.memory_pages), ir_type=IRType.INT))
            continue

        if nm == "memory.grow":
            _delta = pop_val()
            stack.append(Const(value=max(0, parsed.memory_pages), ir_type=IRType.INT))
            continue

        if nm == "call":
            fidx = int(inst.immediates[0])
            cname, p_cnt, r_cnt = lookup_callee(fidx)
            args = [pop_val() for _ in range(p_cnt)]
            args.reverse()
            dest = b.new_var("call", IRType.INT) if r_cnt > 0 else None
            b.emit(CallOp(dest=dest, line=ln, callee=cname, args=args))
            if dest is not None:
                stack.append(dest)
            continue

        if nm in ("i32.wrap_i64", "i64.extend_i32_s", "i64.extend_i32_u"):
            continue

    # Ensure entry or current block has a return terminator
    if b.cur_block.id in fn.blocks and not b.cur_block.is_terminated():
        ret_v = stack.pop() if (func_has_result and stack) else None
        b.emit(ReturnOp(line=max(1, len(body.instructions)), value=ret_v))

    return fn


# ---------------------------------------------------------------------------
# Public Lifting & Inspection API
# ---------------------------------------------------------------------------


def lift_wasm_bytes(
    data: bytes,
    module_name: str = "wasm_mod",
    source_file: str = "<mem>.wasm",
) -> IRModule:
    """Decode a WebAssembly binary (.wasm) and lift all functions into HYPERION SSA IR."""
    mod = IRModule(
        name=module_name,
        language="wasm",
        source_file=source_file,
        source_code=f"<wasm binary: {len(data) if isinstance(data, (bytes, bytearray, memoryview)) else 0} bytes>",
    )
    parsed = parse_wasm_binary(data)
    if parsed.parse_errors:
        mod.parse_errors.extend(parsed.parse_errors)
        return mod

    for body in parsed.bodies:
        fn = _lift_wasm_function(parsed, body, source_file=source_file)
        mod.functions.append(fn)
    return mod


def lift_wasm_base64(b64_text: str, module_name: str = "wasm_mod") -> IRModule:
    """Decode base64-encoded .wasm binary (or 'demo:<name>') and lift into HYPERION SSA IR."""
    text = (b64_text or "").strip()
    if text.startswith("demo:"):
        demo_key = text[5:].strip()
        demos = build_demo_wasm_modules()
        if demo_key not in demos:
            return IRModule(
                name=module_name,
                language="wasm",
                source_file=f"demo:{demo_key}",
                source_code="",
                parse_errors=[f"Không tìm thấy mô-đun WASM mẫu '{demo_key}'."],
            )
        text = demos[demo_key]["wasm_base64"]
        module_name = demo_key

    try:
        raw = base64.b64decode(text, validate=True)
    except (binascii.Error, ValueError) as exc:
        return IRModule(
            name=module_name,
            language="wasm",
            source_file="<base64>.wasm",
            source_code="",
            parse_errors=[f"Chuỗi Base64 WASM không hợp lệ: {exc}"],
        )
    return lift_wasm_bytes(raw, module_name=module_name, source_file=f"{module_name}.wasm")


def inspect_wasm_bytes(data: bytes, module_name: str = "wasm_mod") -> Dict[str, Any]:
    """Full inspection of .wasm binary: header/sections, SSA lift, CFG, abstract interp, symbolic bug hunting."""
    parsed = parse_wasm_binary(data)
    if parsed.parse_errors:
        return {
            "ok": False,
            "module_name": module_name,
            "byte_size": parsed.byte_size,
            "wasm_version": parsed.wasm_version,
            "sections": parsed.sections,
            "exports": parsed.exports,
            "memory_pages": parsed.memory_pages,
            "functions": [],
            "total_bugs": 0,
            "summary": f"Lỗi giải mã nhị phân WebAssembly: {'; '.join(parsed.parse_errors)}",
            "parse_errors": list(parsed.parse_errors),
        }

    fn_reports: List[Dict[str, Any]] = []
    total_bugs = 0

    for body in parsed.bodies:
        fn = _lift_wasm_function(parsed, body, source_file=f"{module_name}.wasm")
        optimize_function_ssa(fn)
        cfg = compute_cfg_analysis(fn)
        abs_res = run_abstract_interpretation(fn, cfg)
        sym_res = run_symbolic_execution(fn, max_paths=80, max_depth=24, intervals=abs_res.intervals)

        findings = [f.to_dict() for f in abs_res.findings]
        counterexamples = [cx.to_dict() for cx in sym_res.counterexamples]
        total_bugs += len(counterexamples)

        fn_reports.append(
            {
                "name": fn.name,
                "params": [p.name for p in fn.params],
                "blocks": len(fn.blocks),
                "instructions": fn.instruction_count(),
                "ssa_text": fn.dump_ssa(),
                "cfg_summary": {
                    "blocks": len(fn.blocks),
                    "cyclomatic_complexity": cfg.cyclomatic_complexity,
                    "loops": len(cfg.natural_loops),
                    "rpo_order": list(cfg.rpo_order),
                },
                "findings": findings,
                "counterexamples": counterexamples,
            }
        )

    summary = (
        f"Giải mã thành công mô-đun WebAssembly '{module_name}' ({parsed.byte_size} byte, "
        f"v{parsed.wasm_version}, {len(parsed.sections)} section, {len(fn_reports)} hàm, "
        f"{parsed.memory_pages} trang bộ nhớ tuyến tính); "
        f"phát hiện {total_bugs} phản ví dụ lỗi thực thi cụ thể bằng thực thi ký hiệu DPLL(T)."
    )

    return {
        "ok": True,
        "module_name": module_name,
        "byte_size": parsed.byte_size,
        "wasm_version": parsed.wasm_version,
        "sections": parsed.sections,
        "exports": parsed.exports,
        "memory_pages": parsed.memory_pages,
        "functions": fn_reports,
        "total_bugs": total_bugs,
        "summary": summary,
        "parse_errors": [],
    }


# ---------------------------------------------------------------------------
# Spec-Compliant WASM Binary Encoder & Built-in Demo Modules
# ---------------------------------------------------------------------------


def _build_wasm_module_bytes(
    types: List[Tuple[List[int], List[int]]],
    func_type_indices: List[int],
    memories: List[Tuple[int, Optional[int]]],
    exports: List[Tuple[str, int, int]],
    code_bodies: List[Tuple[List[Tuple[int, int]], bytes]],
) -> bytes:
    """Assemble a spec-compliant WebAssembly 1.0 binary (.wasm)."""
    out = bytearray(WASM_MAGIC)
    out.extend(struct.pack("<I", WASM_VERSION_1))

    # Section 1: Type
    if types:
        type_entries = []
        for params, results in types:
            entry = (
                b"\x60"
                + encode_u32_leb128(len(params))
                + bytes(params)
                + encode_u32_leb128(len(results))
                + bytes(results)
            )
            type_entries.append(entry)
        out.extend(_encode_section(1, _encode_vec(type_entries)))

    # Section 3: Function
    if func_type_indices:
        fn_payload = encode_u32_leb128(len(func_type_indices)) + b"".join(
            encode_u32_leb128(idx) for idx in func_type_indices
        )
        out.extend(_encode_section(3, fn_payload))

    # Section 5: Memory
    if memories:
        mem_entries = []
        for min_p, max_p in memories:
            if max_p is None:
                mem_entries.append(b"\x00" + encode_u32_leb128(min_p))
            else:
                mem_entries.append(b"\x01" + encode_u32_leb128(min_p) + encode_u32_leb128(max_p))
        out.extend(_encode_section(5, _encode_vec(mem_entries)))

    # Section 7: Export
    if exports:
        exp_entries = []
        for name, kind, idx in exports:
            exp_entries.append(_encode_name(name) + bytes([kind]) + encode_u32_leb128(idx))
        out.extend(_encode_section(7, _encode_vec(exp_entries)))

    # Section 10: Code
    if code_bodies:
        body_entries = []
        for local_decls, bytecode in code_bodies:
            ldecls = encode_u32_leb128(len(local_decls)) + b"".join(
                encode_u32_leb128(cnt) + bytes([vt]) for cnt, vt in local_decls
            )
            full_body = ldecls + bytecode + b"\x0b"
            body_entries.append(encode_u32_leb128(len(full_body)) + full_body)
        out.extend(_encode_section(10, _encode_vec(body_entries)))

    return bytes(out)


def _op_local_get(idx: int) -> bytes:
    return b"\x20" + encode_u32_leb128(idx)


def _op_local_set(idx: int) -> bytes:
    return b"\x21" + encode_u32_leb128(idx)


def _op_i32_const(val: int) -> bytes:
    return b"\x41" + encode_s32_leb128(val)


def _op_i32_load(align: int = 2, offset: int = 0) -> bytes:
    return b"\x28" + encode_u32_leb128(align) + encode_u32_leb128(offset)


def _op_i32_store(align: int = 2, offset: int = 0) -> bytes:
    return b"\x36" + encode_u32_leb128(align) + encode_u32_leb128(offset)


_DEMO_CACHE: Optional[Dict[str, Dict[str, Any]]] = None


def build_demo_wasm_modules() -> Dict[str, Dict[str, Any]]:
    """Build 3 valid, spec-compliant .wasm binary modules for inspection & cross-language equivalence."""
    global _DEMO_CACHE
    if _DEMO_CACHE is not None:
        return {k: dict(v) for k, v in _DEMO_CACHE.items()}

    I32 = 0x7F

    # 1. safe_clamp_add(p0, p1) -> i32
    # Clamps p0 and p1 into [0, 100] and returns p0 + p1 (zero overflow, 100% Python-equivalent!)
    safe_clamp_code = b"".join(
        [
            # if p0 < 0: p0 = 0
            _op_local_get(0),
            _op_i32_const(0),
            b"\x48",  # i32.lt_s
            b"\x04\x40",  # if void
            _op_i32_const(0),
            _op_local_set(0),
            b"\x0b",  # end
            # if p0 > 100: p0 = 100
            _op_local_get(0),
            _op_i32_const(100),
            b"\x4a",  # i32.gt_s
            b"\x04\x40",
            _op_i32_const(100),
            _op_local_set(0),
            b"\x0b",
            # if p1 < 0: p1 = 0
            _op_local_get(1),
            _op_i32_const(0),
            b"\x48",
            b"\x04\x40",
            _op_i32_const(0),
            _op_local_set(1),
            b"\x0b",
            # if p1 > 100: p1 = 100
            _op_local_get(1),
            _op_i32_const(100),
            b"\x4a",
            b"\x04\x40",
            _op_i32_const(100),
            _op_local_set(1),
            b"\x0b",
            # return p0 + p1
            _op_local_get(0),
            _op_local_get(1),
            b"\x6a",  # i32.add
        ]
    )
    safe_clamp_wasm = _build_wasm_module_bytes(
        types=[([I32, I32], [I32])],
        func_type_indices=[0],
        memories=[],
        exports=[("safe_clamp_add", 0x00, 0)],
        code_bodies=[([], safe_clamp_code)],
    )

    # 2. mem_oob_and_div(p0, p1) -> i32
    # Reads linear memory at index p0 (OOB when p0 < 0 or p0 >= 64) and divides by p1 (DIV_BY_ZERO when p1 == 0)
    mem_oob_code = b"".join(
        [
            _op_local_get(0),
            _op_i32_load(align=2, offset=0),
            _op_local_set(2),
            _op_local_get(2),
            _op_local_get(1),
            b"\x6d",  # i32.div_s
        ]
    )
    mem_oob_wasm = _build_wasm_module_bytes(
        types=[([I32, I32], [I32])],
        func_type_indices=[0],
        memories=[(1, 1)],
        exports=[("mem_oob_and_div", 0x00, 0), ("memory", 0x02, 0)],
        code_bodies=[([(1, I32)], mem_oob_code)],
    )

    # 3. i32_wrap_calc(p0, p1) -> i32
    # Computes (p0 + p1) / p1 if p1 != 0 else (p0 + 1)
    # Diverges from Python on i32 overflow (2147483647 + 1 -> -2147483648) AND negative division (-7 / 2 -> -3 vs -4)
    wrap_calc_code = b"".join(
        [
            _op_local_get(1),
            b"\x45",  # i32.eqz
            b"\x04\x7f",  # if (result i32)
            _op_local_get(0),
            _op_i32_const(1),
            b"\x6a",  # i32.add
            b"\x05",  # else
            _op_local_get(0),
            _op_local_get(1),
            b"\x6a",  # i32.add
            _op_local_get(1),
            b"\x6d",  # i32.div_s
            b"\x0b",  # end
        ]
    )
    wrap_calc_wasm = _build_wasm_module_bytes(
        types=[([I32, I32], [I32])],
        func_type_indices=[0],
        memories=[],
        exports=[("i32_wrap_calc", 0x00, 0)],
        code_bodies=[([], wrap_calc_code)],
    )

    _DEMO_CACHE = {
        "safe_clamp_add": {
            "name": "safe_clamp_add",
            "wasm_base64": base64.b64encode(safe_clamp_wasm).decode("ascii"),
            "byte_size": len(safe_clamp_wasm),
            "exports": ["safe_clamp_add"],
            "description": (
                "Hàm cộng có giới hạn biên [0, 100] an toàn bằng nhánh điều kiện i32; "
                "không bao giờ tràn số 32-bit, dùng để chứng minh tương đương ngữ nghĩa Python ≡ WASM."
            ),
            "expected_behavior": "EQUIVALENT với hàm Python safe_clamp_add trên toàn bộ miền i32; 0 lỗi thực thi.",
            "reference_python": (
                "def safe_clamp_add(a, b):\n"
                "    if a < 0:\n"
                "        a = 0\n"
                "    if a > 100:\n"
                "        a = 100\n"
                "    if b < 0:\n"
                "        b = 0\n"
                "    if b > 100:\n"
                "        b = 100\n"
                "    return a + b\n"
            ),
        },
        "mem_oob_and_div": {
            "name": "mem_oob_and_div",
            "wasm_base64": base64.b64encode(mem_oob_wasm).decode("ascii"),
            "byte_size": len(mem_oob_wasm),
            "exports": ["mem_oob_and_div", "memory"],
            "description": (
                "Mô-đun WASM có bộ nhớ tuyến tính (1 trang) thực hiện i32.load theo chỉ số p0 "
                "không kiểm tra biên và chia nguyên i32.div_s cho p1 không chặn số 0."
            ),
            "expected_behavior": (
                "Phát hiện ít nhất 2 phản ví dụ cụ thể: BUFFER_OOB (p0 < 0 hoặc p0 >= 64) và DIV_BY_ZERO (p1 = 0)."
            ),
            "reference_python": (
                "def mem_oob_and_div(idx, denom):\n"
                "    mem = [0] * 64\n"
                "    val = mem[idx]\n"
                "    return val // denom\n"
            ),
        },
        "i32_wrap_calc": {
            "name": "i32_wrap_calc",
            "wasm_base64": base64.b64encode(wrap_calc_wasm).decode("ascii"),
            "byte_size": len(wrap_calc_wasm),
            "exports": ["i32_wrap_calc"],
            "description": (
                "Hàm số học i32.add kết hợp i32.div_s gây sai khác ngữ nghĩa so với Python "
                "khi tràn số nguyên 32-bit (2147483647 + 1 -> -2147483648) và chia số âm (-7 / 2 -> -3 thay vì -4)."
            ),
            "expected_behavior": (
                "NON_EQUIVALENT so với Python tương ứng; bắt chính xác I32_OVERFLOW hoặc NEG_DIV_SEMANTICS."
            ),
            "reference_python": (
                "def i32_wrap_calc(a, b):\n"
                "    if b == 0:\n"
                "        return a + 1\n"
                "    return (a + b) // b\n"
            ),
        },
    }
    return {k: dict(v) for k, v in _DEMO_CACHE.items()}
