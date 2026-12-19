"""Zero-Dependency C-Subset Lexer, Recursive-Descent/Pratt Parser, and Unified SSA IR Lifter."""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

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

C_TAINT_SOURCES: Set[str] = {
    "getenv",
    "recv",
    "read_input",
    "get_user_input",
    "untrusted_input",
    "read_packet",
    "fgets",
    "scanf",
    "read_line",
    "gets",
}

C_SANITIZERS: Set[str] = {
    "sanitize",
    "escape",
    "validate_int",
    "clamp",
    "strtol",
    "atoi",
    "clean_input",
}

C_SECURITY_SINKS: Dict[str, str] = {
    "system": "os_command_injection",
    "popen": "os_command_injection",
    "exec_cmd": "os_command_injection",
    "execv": "os_command_injection",
    "execl": "os_command_injection",
    "strcpy": "buffer_overflow",
    "strcat": "buffer_overflow",
    "sprintf": "buffer_overflow",
    "memcpy": "buffer_overflow",
    "sql_exec": "sql_injection",
    "sql_query": "sql_injection",
}

C_TYPE_WORDS: Set[str] = {
    "void",
    "char",
    "short",
    "int",
    "long",
    "signed",
    "unsigned",
    "float",
    "double",
    "bool",
    "_Bool",
    "int8_t",
    "uint8_t",
    "int16_t",
    "uint16_t",
    "int32_t",
    "uint32_t",
    "int64_t",
    "uint64_t",
    "size_t",
    "ssize_t",
    "intptr_t",
    "uintptr_t",
    "const",
    "static",
    "inline",
    "extern",
    "volatile",
    "register",
}

C_KEYWORDS: Set[str] = C_TYPE_WORDS | {
    "if",
    "else",
    "while",
    "for",
    "do",
    "return",
    "break",
    "continue",
    "assert",
    "sizeof",
    "true",
    "false",
    "NULL",
    "struct",
    "typedef",
    "enum",
}


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------


@dataclass
class CToken:
    kind: str  # KW, IDENT, NUMBER, STRING, CHAR, OP, PUNCT, EOF
    value: str
    line: int


def tokenize_c_source(src: str) -> List[CToken]:
    """Zero-dependency C lexical scanner handling preprocessor lines, comments, literals, and operators."""
    tokens: List[CToken] = []
    n = len(src)
    i = 0
    line = 1

    multi_ops = (
        "<<=",
        ">>=",
        "==",
        "!=",
        "<=",
        ">=",
        "&&",
        "||",
        "<<",
        ">>",
        "+=",
        "-=",
        "*=",
        "/=",
        "%=",
        "&=",
        "|=",
        "^=",
        "++",
        "--",
        "->",
    )

    while i < n:
        ch = src[i]
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch in " \t\r\f\v":
            i += 1
            continue
        # Preprocessor directives (#include, #define, ...)
        if ch == "#":
            while i < n:
                if src[i] == "\\" and i + 1 < n and src[i + 1] == "\n":
                    line += 1
                    i += 2
                    continue
                if src[i] == "\n":
                    break
                i += 1
            continue
        # Line comment
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Block comment
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                if src[i] == "\n":
                    line += 1
                i += 1
            i += 2
            continue
        # String literal
        if ch == '"':
            i += 1
            buf: List[str] = []
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    esc = src[i + 1]
                    buf.append({"n": "\n", "t": "\t", "r": "\r", "0": "\0"}.get(esc, esc))
                    i += 2
                    continue
                if src[i] == "\n":
                    line += 1
                buf.append(src[i])
                i += 1
            i += 1
            tokens.append(CToken("STRING", "".join(buf), line))
            continue
        # Char literal
        if ch == "'":
            i += 1
            cval = "\0"
            if i < n and src[i] == "\\" and i + 1 < n:
                esc = src[i + 1]
                cval = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "\\": "\\", "'": "'"}.get(esc, esc)
                i += 2
            elif i < n:
                cval = src[i]
                i += 1
            while i < n and src[i] != "'":
                i += 1
            i += 1
            tokens.append(CToken("CHAR", cval, line))
            continue
        # Numeric literal (hex, binary, decimal, float, with U/L suffixes)
        if ch.isdigit():
            start = i
            if src[i : i + 2].lower() == "0x":
                i += 2
                while i < n and (src[i].isdigit() or src[i].lower() in "abcdef_"):
                    i += 1
            elif src[i : i + 2].lower() == "0b":
                i += 2
                while i < n and src[i] in "01_":
                    i += 1
            else:
                while i < n and (src[i].isdigit() or src[i] in "._"):
                    i += 1
            raw_num = src[start:i].replace("_", "")
            # Consume C integer/float type suffixes (u, l, ul, ll, ull, f)
            while i < n and src[i].lower() in "ulf":
                i += 1
            tokens.append(CToken("NUMBER", raw_num, line))
            continue
        # Identifier or keyword
        if ch.isalpha() or ch == "_":
            start = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
            word = src[start:i]
            kind = "KW" if word in C_KEYWORDS else "IDENT"
            tokens.append(CToken(kind, word, line))
            continue
        # Multi-character operators
        matched = False
        for mop in multi_ops:
            if src.startswith(mop, i):
                tokens.append(CToken("OP", mop, line))
                i += len(mop)
                matched = True
                break
        if matched:
            continue
        if ch in "+-*/%<>!&|^~=":
            tokens.append(CToken("OP", ch, line))
            i += 1
            continue
        if ch in "(){}[];,.:?":
            tokens.append(CToken("PUNCT", ch, line))
            i += 1
            continue
        i += 1

    tokens.append(CToken("EOF", "", line))
    return tokens


# ---------------------------------------------------------------------------
# Lightweight C AST
# ---------------------------------------------------------------------------


@dataclass
class CExpr:
    line: int = 1


@dataclass
class CLiteral(CExpr):
    value: object = 0
    ir_type: IRType = IRType.INT


@dataclass
class CVar(CExpr):
    name: str = ""


@dataclass
class CUnary(CExpr):
    op: str = "-"
    operand: CExpr = field(default_factory=CExpr)


@dataclass
class CBinary(CExpr):
    op: str = "+"
    left: CExpr = field(default_factory=CExpr)
    right: CExpr = field(default_factory=CExpr)


@dataclass
class CTernary(CExpr):
    cond: CExpr = field(default_factory=CExpr)
    then_expr: CExpr = field(default_factory=CExpr)
    else_expr: CExpr = field(default_factory=CExpr)


@dataclass
class CCall(CExpr):
    callee: str = ""
    args: List[CExpr] = field(default_factory=list)


@dataclass
class CIndex(CExpr):
    target: CExpr = field(default_factory=CExpr)
    index: CExpr = field(default_factory=CExpr)


@dataclass
class CStmt:
    line: int = 1


@dataclass
class CAssign(CStmt):
    target: str = ""
    index: Optional[CExpr] = None
    value: CExpr = field(default_factory=CExpr)


@dataclass
class CArrayDecl(CStmt):
    name: str = ""
    length: int = 0
    initializers: List[CExpr] = field(default_factory=list)


@dataclass
class CIf(CStmt):
    cond: CExpr = field(default_factory=CExpr)
    then_body: List[CStmt] = field(default_factory=list)
    else_body: List[CStmt] = field(default_factory=list)


@dataclass
class CWhile(CStmt):
    cond: CExpr = field(default_factory=CExpr)
    body: List[CStmt] = field(default_factory=list)


@dataclass
class CFor(CStmt):
    init: List[CStmt] = field(default_factory=list)
    cond: Optional[CExpr] = None
    step: List[CStmt] = field(default_factory=list)
    body: List[CStmt] = field(default_factory=list)


@dataclass
class CReturn(CStmt):
    value: Optional[CExpr] = None


@dataclass
class CBreak(CStmt):
    pass


@dataclass
class CContinue(CStmt):
    pass


@dataclass
class CAssert(CStmt):
    cond: CExpr = field(default_factory=CExpr)
    message: str = "c_assert_failed"


@dataclass
class CExprStmt(CStmt):
    expr: CExpr = field(default_factory=CExpr)


@dataclass
class CFunctionDecl:
    name: str
    params: List[Tuple[str, IRType]]
    body: List[CStmt]
    line_start: int
    line_end: int


# ---------------------------------------------------------------------------
# Recursive-Descent + Pratt Parser
# ---------------------------------------------------------------------------


def _type_words_to_ir_type(words: List[str], is_ptr: bool) -> IRType:
    if is_ptr:
        if "char" in words:
            return IRType.STRING
        return IRType.ARRAY
    if "float" in words or "double" in words:
        return IRType.FLOAT
    if "bool" in words or "_Bool" in words:
        return IRType.BOOL
    if "void" in words:
        return IRType.VOID
    return IRType.INT


class _CParser:
    PRECEDENCE = {
        "||": 1,
        "&&": 2,
        "|": 3,
        "^": 4,
        "&": 5,
        "==": 6,
        "!=": 6,
        "<": 7,
        "<=": 7,
        ">": 7,
        ">=": 7,
        "<<": 8,
        ">>": 8,
        "+": 9,
        "-": 9,
        "*": 10,
        "/": 10,
        "%": 10,
    }

    COMPOUND_OPS = ("=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=")

    def __init__(self, tokens: List[CToken]) -> None:
        self.tokens = tokens
        self.pos = 0
        self.errors: List[str] = []

    def cur(self) -> CToken:
        return self.tokens[min(self.pos, len(self.tokens) - 1)]

    def peek(self, offset: int = 1) -> CToken:
        return self.tokens[min(self.pos + offset, len(self.tokens) - 1)]

    def advance(self) -> CToken:
        t = self.cur()
        if self.pos < len(self.tokens) - 1:
            self.pos += 1
        return t

    def match(self, kind: str, value: Optional[str] = None) -> bool:
        t = self.cur()
        if t.kind != kind:
            return False
        if value is not None and t.value != value:
            return False
        self.advance()
        return True

    def _is_type_start(self, offset: int = 0) -> bool:
        t = self.peek(offset)
        return t.kind == "KW" and t.value in C_TYPE_WORDS

    def _consume_type_spec(self) -> Tuple[List[str], bool]:
        words: List[str] = []
        while self.cur().kind == "KW" and self.cur().value in C_TYPE_WORDS:
            words.append(self.advance().value)
        is_ptr = False
        while self.cur().kind == "OP" and self.cur().value == "*":
            self.advance()
            is_ptr = True
            while self.cur().kind == "KW" and self.cur().value in ("const", "volatile"):
                self.advance()
        return words, is_ptr

    def _skip_balanced(self, open_ch: str, close_ch: str) -> None:
        if self.cur().value != open_ch:
            return
        depth = 0
        while self.cur().kind != "EOF":
            v = self.advance().value
            if v == open_ch:
                depth += 1
            elif v == close_ch:
                depth -= 1
                if depth <= 0:
                    break

    def parse_program(self) -> List[CFunctionDecl]:
        fns: List[CFunctionDecl] = []
        while self.cur().kind != "EOF":
            t = self.cur()
            if t.kind == "KW" and t.value in ("struct", "typedef", "enum"):
                self.advance()
                while self.cur().kind != "EOF" and self.cur().value not in ("{", ";"):
                    self.advance()
                if self.cur().value == "{":
                    self._skip_balanced("{", "}")
                self.match("PUNCT", ";")
                continue

            if self._is_type_start():
                start_line = t.line
                _ret_words, _ret_ptr = self._consume_type_spec()
                if self.cur().kind == "IDENT" and self.peek().value == "(":
                    fn = self._parse_function_after_type(start_line)
                    if fn is not None:
                        fns.append(fn)
                    continue
                # Global variable declaration — skip to semicolon
                while self.cur().kind != "EOF" and self.cur().value != ";":
                    if self.cur().value == "{":
                        self._skip_balanced("{", "}")
                    else:
                        self.advance()
                self.match("PUNCT", ";")
                continue

            self.advance()
        return fns

    def _parse_function_after_type(self, start_line: int) -> Optional[CFunctionDecl]:
        name = self.advance().value
        if not self.match("PUNCT", "("):
            return None
        params: List[Tuple[str, IRType]] = []
        while self.cur().kind != "EOF" and self.cur().value != ")":
            # Handle `foo(void)`
            if self.cur().kind == "KW" and self.cur().value == "void" and self.peek().value == ")":
                self.advance()
                break
            pwords, pptr = self._consume_type_spec()
            if self.cur().kind == "IDENT":
                pname = self.advance().value
                # Optional array bracket in parameter: `int buf[]` or `int buf[4]`
                if self.match("PUNCT", "["):
                    pptr = True
                    while self.cur().kind != "EOF" and self.cur().value != "]":
                        self.advance()
                    self.match("PUNCT", "]")
                params.append((pname, _type_words_to_ir_type(pwords, pptr)))
            elif self.cur().value not in (",", ")"):
                self.advance()
            self.match("PUNCT", ",")
        self.match("PUNCT", ")")

        # Forward declaration (no body)
        if self.match("PUNCT", ";"):
            return None
        if not self.match("PUNCT", "{"):
            self.errors.append(f"Thiếu dấu '{{' mở thân hàm '{name}' tại dòng {self.cur().line}.")
            return None
        body, end_line = self.parse_block()
        return CFunctionDecl(
            name=name,
            params=params,
            body=body,
            line_start=start_line,
            line_end=end_line,
        )

    def parse_block(self) -> Tuple[List[CStmt], int]:
        stmts: List[CStmt] = []
        end_line = self.cur().line
        while self.cur().kind != "EOF" and self.cur().value != "}":
            batch = self.parse_stmt_list()
            for s in batch:
                stmts.append(s)
                end_line = s.line
        if self.cur().value == "}":
            end_line = self.cur().line
            self.advance()
        else:
            self.errors.append(f"Thiếu dấu '}}' đóng khối lệnh tại dòng {end_line}.")
        return stmts, end_line

    def _parse_stmt_or_block(self) -> List[CStmt]:
        if self.match("PUNCT", "{"):
            body, _ = self.parse_block()
            return body
        return self.parse_stmt_list()

    def parse_stmt_list(self) -> List[CStmt]:
        t = self.cur()
        if t.kind == "PUNCT" and t.value == ";":
            self.advance()
            return []
        if t.kind == "PUNCT" and t.value == "{":
            self.advance()
            body, _ = self.parse_block()
            return body
        if self._is_type_start():
            stmts = self._parse_var_decl(consume_semi=True)
            return stmts
        if t.kind == "KW" and t.value == "if":
            self.advance()
            self.match("PUNCT", "(")
            cond = self.parse_expr()
            self.match("PUNCT", ")")
            then_body = self._parse_stmt_or_block()
            else_body: List[CStmt] = []
            if self.match("KW", "else"):
                else_body = self._parse_stmt_or_block()
            return [CIf(line=t.line, cond=cond, then_body=then_body, else_body=else_body)]
        if t.kind == "KW" and t.value == "while":
            self.advance()
            self.match("PUNCT", "(")
            cond = self.parse_expr()
            self.match("PUNCT", ")")
            body = self._parse_stmt_or_block()
            return [CWhile(line=t.line, cond=cond, body=body)]
        if t.kind == "KW" and t.value == "do":
            self.advance()
            body = self._parse_stmt_or_block()
            self.match("KW", "while")
            self.match("PUNCT", "(")
            cond = self.parse_expr()
            self.match("PUNCT", ")")
            self.match("PUNCT", ";")
            return body + [CWhile(line=t.line, cond=cond, body=list(body))]
        if t.kind == "KW" and t.value == "for":
            return [self._parse_for()]
        if t.kind == "KW" and t.value == "return":
            self.advance()
            val: Optional[CExpr] = None
            if self.cur().value not in (";", "}"):
                val = self.parse_expr()
            self.match("PUNCT", ";")
            return [CReturn(line=t.line, value=val)]
        if t.kind == "KW" and t.value == "break":
            self.advance()
            self.match("PUNCT", ";")
            return [CBreak(line=t.line)]
        if t.kind == "KW" and t.value == "continue":
            self.advance()
            self.match("PUNCT", ";")
            return [CContinue(line=t.line)]
        if t.kind == "KW" and t.value == "assert":
            self.advance()
            self.match("PUNCT", "(")
            cond = self.parse_expr()
            self.match("PUNCT", ")")
            self.match("PUNCT", ";")
            return [CAssert(line=t.line, cond=cond, message="c_assert_failed")]

        stmt = self._parse_assign_or_expr_stmt()
        self.match("PUNCT", ";")
        return [stmt]

    def _parse_for(self) -> CFor:
        t = self.advance()  # for
        self.match("PUNCT", "(")
        init_stmts: List[CStmt] = []
        if self.cur().value != ";":
            if self._is_type_start():
                init_stmts = self._parse_var_decl(consume_semi=True)
            else:
                init_stmts = [self._parse_assign_or_expr_stmt()]
                self.match("PUNCT", ";")
        else:
            self.match("PUNCT", ";")

        cond: Optional[CExpr] = None
        if self.cur().value != ";":
            cond = self.parse_expr()
        self.match("PUNCT", ";")

        step_stmts: List[CStmt] = []
        while self.cur().kind != "EOF" and self.cur().value != ")":
            step_stmts.append(self._parse_assign_or_expr_stmt())
            if not self.match("PUNCT", ","):
                break
        self.match("PUNCT", ")")
        body = self._parse_stmt_or_block()
        return CFor(line=t.line, init=init_stmts, cond=cond, step=step_stmts, body=body)

    def _parse_var_decl(self, consume_semi: bool = True) -> List[CStmt]:
        start_line = self.cur().line
        _twords, _tptr = self._consume_type_spec()
        stmts: List[CStmt] = []
        while self.cur().kind != "EOF" and self.cur().value != ";":
            # Optional pointer star per declarator: `int *a, *b;`
            while self.cur().kind == "OP" and self.cur().value == "*":
                self.advance()
            if self.cur().kind != "IDENT":
                self.advance()
                break
            vname = self.advance().value
            # Fixed array declaration: `int buf[4] = {10, 20, 30, 40};` or `int buf[] = {1, 2};`
            if self.match("PUNCT", "["):
                explicit_len: Optional[int] = None
                if self.cur().value != "]":
                    len_expr = self.parse_expr()
                    if isinstance(len_expr, CLiteral) and isinstance(len_expr.value, int):
                        explicit_len = max(0, int(len_expr.value))
                self.match("PUNCT", "]")
                inits: List[CExpr] = []
                if self.match("OP", "="):
                    if self.match("PUNCT", "{"):
                        while self.cur().kind != "EOF" and self.cur().value != "}":
                            inits.append(self.parse_expr())
                            if not self.match("PUNCT", ","):
                                break
                        self.match("PUNCT", "}")
                    else:
                        inits.append(self.parse_expr())
                arr_len = explicit_len if explicit_len is not None else len(inits)
                stmts.append(
                    CArrayDecl(
                        line=start_line,
                        name=vname,
                        length=max(0, arr_len),
                        initializers=inits,
                    )
                )
            else:
                val: CExpr = CLiteral(line=start_line, value=0, ir_type=IRType.INT)
                if self.match("OP", "="):
                    val = self.parse_expr()
                stmts.append(CAssign(line=start_line, target=vname, value=val))
            if not self.match("PUNCT", ","):
                break
        if consume_semi:
            self.match("PUNCT", ";")
        return stmts

    def _parse_assign_or_expr_stmt(self) -> CStmt:
        t = self.cur()
        # Prefix ++x / --x as statement
        if t.kind == "OP" and t.value in ("++", "--") and self.peek().kind == "IDENT":
            op = self.advance().value[0]
            name = self.advance().value
            rhs = CBinary(
                line=t.line,
                op=op,
                left=CVar(line=t.line, name=name),
                right=CLiteral(line=t.line, value=1, ir_type=IRType.INT),
            )
            return CAssign(line=t.line, target=name, value=rhs)

        # Direct variable assignment / compound assignment / postfix ++ --
        if t.kind == "IDENT":
            nxt = self.peek()
            if nxt.kind == "OP" and nxt.value in self.COMPOUND_OPS:
                name = self.advance().value
                op = self.advance().value
                rhs = self.parse_expr()
                if op != "=":
                    bin_op = op[:-1]
                    rhs = CBinary(line=t.line, op=bin_op, left=CVar(line=t.line, name=name), right=rhs)
                return CAssign(line=t.line, target=name, value=rhs)
            if nxt.kind == "OP" and nxt.value in ("++", "--"):
                name = self.advance().value
                op = self.advance().value[0]
                rhs = CBinary(
                    line=t.line,
                    op=op,
                    left=CVar(line=t.line, name=name),
                    right=CLiteral(line=t.line, value=1, ir_type=IRType.INT),
                )
                return CAssign(line=t.line, target=name, value=rhs)

        expr = self.parse_expr()
        if isinstance(expr, CIndex) and self.cur().kind == "OP" and self.cur().value in self.COMPOUND_OPS:
            op = self.advance().value
            val = self.parse_expr()
            tname = expr.target.name if isinstance(expr.target, CVar) else "arr"
            if op != "=":
                val = CBinary(line=t.line, op=op[:-1], left=expr, right=val)
            return CAssign(line=t.line, target=tname, index=expr.index, value=val)
        return CExprStmt(line=t.line, expr=expr)

    def parse_expr(self) -> CExpr:
        expr = self.parse_binary(1)
        if self.match("PUNCT", "?"):
            ln = expr.line
            then_e = self.parse_expr()
            self.match("PUNCT", ":")
            else_e = self.parse_expr()
            return CTernary(line=ln, cond=expr, then_expr=then_e, else_expr=else_e)
        return expr

    def parse_binary(self, min_prec: int) -> CExpr:
        left = self.parse_unary()
        while self.cur().kind == "OP" and self.cur().value in self.PRECEDENCE:
            op = self.cur().value
            prec = self.PRECEDENCE[op]
            if prec < min_prec:
                break
            line = self.advance().line
            right = self.parse_binary(prec + 1)
            left = CBinary(line=line, op=op, left=left, right=right)
        return left

    def _looks_like_c_cast(self) -> bool:
        if self.cur().value != "(":
            return False
        j = 1
        saw_type = False
        while self.peek(j).kind != "EOF":
            tk = self.peek(j)
            if tk.kind == "KW" and tk.value in C_TYPE_WORDS:
                saw_type = True
                j += 1
                continue
            if tk.kind == "OP" and tk.value == "*" and saw_type:
                j += 1
                continue
            if tk.kind == "PUNCT" and tk.value == ")" and saw_type:
                return True
            return False
        return False

    def parse_unary(self) -> CExpr:
        t = self.cur()
        # C-style cast: `(int)x`, `(unsigned int)x`, `(char*)p`
        if self._looks_like_c_cast():
            self.advance()  # (
            _w, _p = self._consume_type_spec()
            self.match("PUNCT", ")")
            return self.parse_unary()

        if t.kind == "KW" and t.value == "sizeof":
            self.advance()
            if self.match("PUNCT", "("):
                depth = 1
                while self.cur().kind != "EOF" and depth > 0:
                    v = self.advance().value
                    if v == "(":
                        depth += 1
                    elif v == ")":
                        depth -= 1
            return CLiteral(line=t.line, value=4, ir_type=IRType.INT)

        if t.kind == "OP" and t.value in ("-", "+", "!", "~", "*", "&"):
            self.advance()
            opd = self.parse_unary()
            if t.value in ("+", "*", "&"):
                return opd
            return CUnary(line=t.line, op=t.value, operand=opd)

        return self.parse_postfix()

    def parse_postfix(self) -> CExpr:
        expr = self.parse_primary()
        while True:
            t = self.cur()
            if self.match("PUNCT", "("):
                args: List[CExpr] = []
                while self.cur().kind != "EOF" and self.cur().value != ")":
                    args.append(self.parse_expr())
                    self.match("PUNCT", ",")
                self.match("PUNCT", ")")
                cname = expr.name if isinstance(expr, CVar) else "call"
                expr = CCall(line=t.line, callee=cname, args=args)
            elif self.match("PUNCT", "["):
                idx = self.parse_expr()
                self.match("PUNCT", "]")
                expr = CIndex(line=t.line, target=expr, index=idx)
            elif self.match("PUNCT", ".") or self.match("OP", "->"):
                prop = self.advance().value if self.cur().kind == "IDENT" else "field"
                base = expr.name if isinstance(expr, CVar) else "obj"
                expr = CVar(line=t.line, name=f"{base}.{prop}")
            elif t.kind == "OP" and t.value in ("++", "--"):
                self.advance()
            else:
                break
        return expr

    def parse_primary(self) -> CExpr:
        t = self.cur()
        if t.kind == "NUMBER":
            self.advance()
            if "." in t.value:
                return CLiteral(line=t.line, value=float(t.value), ir_type=IRType.FLOAT)
            low = t.value.lower()
            if low.startswith("0x"):
                val = int(low, 16)
            elif low.startswith("0b"):
                val = int(low, 2)
            else:
                val = int(low)
            return CLiteral(line=t.line, value=val, ir_type=IRType.INT)
        if t.kind == "CHAR":
            self.advance()
            return CLiteral(line=t.line, value=ord(t.value[0]) if t.value else 0, ir_type=IRType.INT)
        if t.kind == "STRING":
            self.advance()
            return CLiteral(line=t.line, value=t.value, ir_type=IRType.STRING)
        if t.kind == "KW" and t.value in ("true", "false"):
            self.advance()
            return CLiteral(line=t.line, value=(t.value == "true"), ir_type=IRType.BOOL)
        if t.kind == "KW" and t.value == "NULL":
            self.advance()
            return CLiteral(line=t.line, value=0, ir_type=IRType.INT)
        if t.kind == "IDENT":
            self.advance()
            return CVar(line=t.line, name=t.value)
        if self.match("PUNCT", "("):
            inner = self.parse_expr()
            self.match("PUNCT", ")")
            return inner
        self.advance()
        return CLiteral(line=t.line, value=0, ir_type=IRType.INT)


# ---------------------------------------------------------------------------
# SSA IR Lowering
# ---------------------------------------------------------------------------


def _rewrite_uses_in_blocks(
    fn: IRFunction,
    block_ids: Set[int],
    replacements: Dict[str, SSAVar],
) -> None:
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
class _LoopCtx:
    continue_target: BasicBlock
    break_target: BasicBlock
    break_envs: List[Tuple[int, Dict[str, SSAVar]]] = field(default_factory=list)
    continue_envs: List[Tuple[int, Dict[str, SSAVar]]] = field(default_factory=list)


class _CSSABuilder:
    def __init__(self, fn: IRFunction) -> None:
        self.fn = fn
        self._next_block_id = 0
        self._next_inst_id = 1
        self._versions: Dict[str, int] = {}
        self._env: Dict[str, SSAVar] = {}
        self.loop_stack: List[_LoopCtx] = []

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

    def get_var(self, name: str) -> IRValue:
        if name in self._env:
            return self._env[name]
        v = self.new_var(name, IRType.INT)
        self._env[name] = v
        return v

    def set_var(self, name: str, val: IRValue, line: int) -> SSAVar:
        d = self.new_var(name, val.ir_type if val.ir_type != IRType.ANY else IRType.INT)
        self.emit(AssignOp(dest=d, line=line, src=val))
        self._env[name] = d
        return d

    def link(self, src_id: int, dst_id: int) -> None:
        src = self.fn.blocks[src_id]
        dst = self.fn.blocks[dst_id]
        if dst_id not in src.succs:
            src.succs.append(dst_id)
        if src_id not in dst.preds:
            dst.preds.append(src_id)


def _normalize_c_binop(op: str) -> str:
    if op == "&&":
        return "and"
    if op == "||":
        return "or"
    if op == "/":
        # C integer division is truncating integer division (represented as '//' in SSA IR)
        return "//"
    return op


def _lower_c_expr(b: _CSSABuilder, expr: CExpr) -> IRValue:
    if isinstance(expr, CLiteral):
        return Const(value=expr.value, ir_type=expr.ir_type)
    if isinstance(expr, CVar):
        return b.get_var(expr.name)
    if isinstance(expr, CUnary):
        opd = _lower_c_expr(b, expr.operand)
        op_s = "not" if expr.op == "!" else expr.op
        rtype = IRType.BOOL if op_s == "not" else opd.ir_type
        dest = b.new_var("u", rtype)
        b.emit(UnaryOp(dest=dest, line=expr.line, op=op_s, operand=opd))
        return dest
    if isinstance(expr, CBinary):
        lv = _lower_c_expr(b, expr.left)
        rv = _lower_c_expr(b, expr.right)
        op_s = _normalize_c_binop(expr.op)
        rtype = IRType.BOOL if op_s in ("==", "!=", "<", "<=", ">", ">=", "and", "or") else IRType.INT
        dest = b.new_var("cmp" if rtype == IRType.BOOL else "t", rtype)
        b.emit(BinaryOp(dest=dest, line=expr.line, op=op_s, left=lv, right=rv))
        return dest
    if isinstance(expr, CTernary):
        cond_v = _lower_c_expr(b, expr.cond)
        t_v = _lower_c_expr(b, expr.then_expr)
        f_v = _lower_c_expr(b, expr.else_expr)
        dest = b.new_var("tern", t_v.ir_type)
        b.emit(CallOp(dest=dest, line=expr.line, callee="select", args=[cond_v, t_v, f_v]))
        return dest
    if isinstance(expr, CCall):
        short = expr.callee.split(".")[-1]
        args = [_lower_c_expr(b, a) for a in expr.args]
        dest = b.new_var("call", IRType.INT)
        if short in C_SECURITY_SINKS:
            b.emit(SinkOp(dest=dest, line=expr.line, sink_kind=C_SECURITY_SINKS[short], args=args))
        else:
            b.emit(
                CallOp(
                    dest=dest,
                    line=expr.line,
                    callee=short,
                    args=args,
                    is_taint_source=(short in C_TAINT_SOURCES or short.startswith("untrusted_")),
                    is_sanitizer=(short in C_SANITIZERS),
                )
            )
        return dest
    if isinstance(expr, CIndex):
        arr = _lower_c_expr(b, expr.target)
        idx = _lower_c_expr(b, expr.index)
        known_len = b.fn.array_lengths.get(arr.name) if isinstance(arr, SSAVar) else None
        dest = b.new_var("elem", IRType.INT)
        b.emit(ArrayLoadOp(dest=dest, line=expr.line, array=arr, index=idx, known_length=known_len))
        return dest
    return Const(value=0, ir_type=IRType.INT)


def _merge_envs_with_phis(
    b: _CSSABuilder,
    join_blk: BasicBlock,
    incomings: List[Tuple[int, Dict[str, SSAVar]]],
    line: int,
) -> Dict[str, SSAVar]:
    if not incomings:
        return dict(b._env)
    if len(incomings) == 1:
        return dict(incomings[0][1])

    dedup: Dict[int, Dict[str, SSAVar]] = {}
    order: List[int] = []
    for pid, env_i in incomings:
        if pid not in dedup:
            order.append(pid)
        dedup[pid] = env_i

    merged: Dict[str, SSAVar] = {}
    all_keys = sorted({k for env_i in dedup.values() for k in env_i.keys()})
    for k in all_keys:
        pairs: List[Tuple[int, IRValue]] = []
        for pid in order:
            v = dedup[pid].get(k)
            if v is not None:
                pairs.append((pid, v))
        if not pairs:
            continue
        v0 = pairs[0][1]
        if all(isinstance(v, SSAVar) and isinstance(v0, SSAVar) and v.key() == v0.key() for _, v in pairs):
            assert isinstance(v0, SSAVar)
            merged[k] = v0
        else:
            pv = b.new_var(k, v0.ir_type)
            b.emit(PhiOp(dest=pv, line=line, incomings=pairs), block=join_blk)
            merged[k] = pv
    return merged


def _lower_c_stmts(b: _CSSABuilder, stmts: List[CStmt]) -> None:
    for stmt in stmts:
        if b.cur_block.is_terminated():
            break
        ln = stmt.line

        if isinstance(stmt, CArrayDecl):
            arr_len = max(0, stmt.length)
            b.fn.array_lengths[stmt.name] = arr_len
            arr_var = b.new_var(stmt.name, IRType.ARRAY)
            b.emit(
                CallOp(
                    dest=arr_var,
                    line=ln,
                    callee="alloc_array",
                    args=[Const(value=arr_len, ir_type=IRType.INT)],
                )
            )
            b._env[stmt.name] = arr_var
            for idx_i, init_e in enumerate(stmt.initializers):
                if idx_i >= arr_len:
                    break
                val = _lower_c_expr(b, init_e)
                b.emit(
                    ArrayStoreOp(
                        line=ln,
                        array=arr_var,
                        index=Const(value=idx_i, ir_type=IRType.INT),
                        value=val,
                        known_length=arr_len,
                    )
                )

        elif isinstance(stmt, CAssign):
            val = _lower_c_expr(b, stmt.value)
            if stmt.index is not None:
                arr = b.get_var(stmt.target)
                idx = _lower_c_expr(b, stmt.index)
                known_len = b.fn.array_lengths.get(stmt.target)
                b.emit(
                    ArrayStoreOp(
                        line=ln,
                        array=arr,
                        index=idx,
                        value=val,
                        known_length=known_len,
                    )
                )
            else:
                b.set_var(stmt.target, val, ln)

        elif isinstance(stmt, CExprStmt):
            _lower_c_expr(b, stmt.expr)

        elif isinstance(stmt, CAssert):
            cond = _lower_c_expr(b, stmt.cond)
            b.emit(AssertOp(line=ln, cond=cond, message=stmt.message))

        elif isinstance(stmt, CReturn):
            val = _lower_c_expr(b, stmt.value) if stmt.value is not None else None
            b.emit(ReturnOp(line=ln, value=val))

        elif isinstance(stmt, CBreak):
            if b.loop_stack:
                lctx = b.loop_stack[-1]
                lctx.break_envs.append((b.cur_block.id, dict(b._env)))
                b.emit(JumpOp(line=ln, target=lctx.break_target.id))
                b.link(b.cur_block.id, lctx.break_target.id)

        elif isinstance(stmt, CContinue):
            if b.loop_stack:
                lctx = b.loop_stack[-1]
                lctx.continue_envs.append((b.cur_block.id, dict(b._env)))
                b.emit(JumpOp(line=ln, target=lctx.continue_target.id))
                b.link(b.cur_block.id, lctx.continue_target.id)

        elif isinstance(stmt, CIf):
            cond = _lower_c_expr(b, stmt.cond)
            pre_env = dict(b._env)
            entry_blk = b.cur_block
            then_blk = b.new_block(f"if_then_{ln}")
            else_blk = b.new_block(f"if_else_{ln}")
            join_blk = b.new_block(f"if_join_{ln}")
            b.emit(
                CondBranchOp(line=ln, cond=cond, true_target=then_blk.id, false_target=else_blk.id),
                block=entry_blk,
            )
            b.link(entry_blk.id, then_blk.id)
            b.link(entry_blk.id, else_blk.id)

            b.cur_block = then_blk
            b._env = dict(pre_env)
            _lower_c_stmts(b, stmt.then_body)
            then_end = b.cur_block
            then_falls = not then_end.is_terminated()
            if then_falls:
                b.emit(JumpOp(line=ln, target=join_blk.id))
                b.link(then_end.id, join_blk.id)
            then_env = dict(b._env)

            b.cur_block = else_blk
            b._env = dict(pre_env)
            _lower_c_stmts(b, stmt.else_body)
            else_end = b.cur_block
            else_falls = not else_end.is_terminated()
            if else_falls:
                b.emit(JumpOp(line=ln, target=join_blk.id))
                b.link(else_end.id, join_blk.id)
            else_env = dict(b._env)

            b.cur_block = join_blk
            if then_falls and else_falls:
                b._env = _merge_envs_with_phis(
                    b, join_blk, [(then_end.id, then_env), (else_end.id, else_env)], ln
                )
            elif then_falls:
                b._env = then_env
            elif else_falls:
                b._env = else_env
            else:
                b.emit(ReturnOp(line=ln, value=None))

        elif isinstance(stmt, (CWhile, CFor)):
            if isinstance(stmt, CFor) and stmt.init:
                _lower_c_stmts(b, stmt.init)
            pre_blk = b.cur_block
            pre_env = dict(b._env)
            hdr_blk = b.new_block(f"loop_hdr_{ln}")
            body_blk = b.new_block(f"loop_body_{ln}")
            step_blk = b.new_block(f"loop_step_{ln}") if (isinstance(stmt, CFor) and stmt.step) else hdr_blk
            exit_blk = b.new_block(f"loop_exit_{ln}")

            if not pre_blk.is_terminated():
                b.emit(JumpOp(line=ln, target=hdr_blk.id), block=pre_blk)
                b.link(pre_blk.id, hdr_blk.id)

            loop_start_id = hdr_blk.id
            b.cur_block = hdr_blk
            b._env = dict(pre_env)
            cond_expr = stmt.cond if stmt.cond is not None else CLiteral(line=ln, value=True, ir_type=IRType.BOOL)
            cond_v = _lower_c_expr(b, cond_expr)
            b.emit(CondBranchOp(line=ln, cond=cond_v, true_target=body_blk.id, false_target=exit_blk.id))
            b.link(hdr_blk.id, body_blk.id)
            b.link(hdr_blk.id, exit_blk.id)

            lctx = _LoopCtx(continue_target=step_blk, break_target=exit_blk)
            b.loop_stack.append(lctx)
            b.cur_block = body_blk
            _lower_c_stmts(b, stmt.body)
            b.loop_stack.pop()

            back_envs: List[Tuple[int, Dict[str, SSAVar]]] = []
            if step_blk is not hdr_blk:
                step_incomings: List[Tuple[int, Dict[str, SSAVar]]] = list(lctx.continue_envs)
                if not b.cur_block.is_terminated():
                    step_incomings.append((b.cur_block.id, dict(b._env)))
                    b.emit(JumpOp(line=ln, target=step_blk.id))
                    b.link(b.cur_block.id, step_blk.id)
                b.cur_block = step_blk
                if step_incomings:
                    b._env = _merge_envs_with_phis(b, step_blk, step_incomings, ln)
                    assert isinstance(stmt, CFor)
                    _lower_c_stmts(b, stmt.step)
                    if not b.cur_block.is_terminated():
                        back_envs.append((b.cur_block.id, dict(b._env)))
                        b.emit(JumpOp(line=ln, target=hdr_blk.id))
                        b.link(b.cur_block.id, hdr_blk.id)
            else:
                back_envs.extend(lctx.continue_envs)
                if not b.cur_block.is_terminated():
                    back_envs.append((b.cur_block.id, dict(b._env)))
                    b.emit(JumpOp(line=ln, target=hdr_blk.id))
                    b.link(b.cur_block.id, hdr_blk.id)

            # Synthesize header PhiOps and rewrite pre-loop SSA uses inside the loop
            hdr_exit_env = dict(pre_env)
            if back_envs:
                loop_blocks = {
                    bid for bid in b.fn.blocks if bid >= loop_start_id and bid != exit_blk.id
                }
                phis: List[PhiOp] = []
                replacements: Dict[str, SSAVar] = {}
                for k, pre_v in sorted(pre_env.items()):
                    mutated = any(
                        benv.get(k) is not None and benv[k].key() != pre_v.key()
                        for _, benv in back_envs
                    )
                    if mutated:
                        phi_v = b.new_var(k, pre_v.ir_type)
                        replacements[pre_v.key()] = phi_v
                        incomes: List[Tuple[int, IRValue]] = [(pre_blk.id, pre_v)]
                        seen_b: Set[int] = set()
                        for b_pid, benv in back_envs:
                            if b_pid in seen_b:
                                continue
                            seen_b.add(b_pid)
                            bv = benv.get(k, pre_v)
                            if bv.key() == pre_v.key():
                                bv = phi_v
                            incomes.append((b_pid, bv))
                        phis.append(
                            PhiOp(
                                id=b._next_inst_id,
                                dest=phi_v,
                                line=ln,
                                incomings=incomes,
                            )
                        )
                        b._next_inst_id += 1
                        hdr_exit_env[k] = phi_v

                if replacements:
                    _rewrite_uses_in_blocks(b.fn, loop_blocks, replacements)
                    # Update any break_envs holding pre_v
                    updated_breaks: List[Tuple[int, Dict[str, SSAVar]]] = []
                    for br_pid, br_env in lctx.break_envs:
                        updated_breaks.append(
                            (br_pid, {k: replacements.get(v.key(), v) for k, v in br_env.items()})
                        )
                    lctx.break_envs = updated_breaks
                if phis:
                    hdr_blk.instructions = phis + hdr_blk.instructions

            b.cur_block = exit_blk
            if lctx.break_envs:
                b._env = _merge_envs_with_phis(
                    b, exit_blk, [(hdr_blk.id, hdr_exit_env)] + lctx.break_envs, ln
                )
            else:
                b._env = hdr_exit_env


def lift_c_source(
    source: str,
    module_name: str = "c_mod",
    source_file: str = "<mem>.c",
) -> IRModule:
    """Lex, parse, and lift C-subset functions into HYPERION Unified SSA IR."""
    mod = IRModule(
        name=module_name,
        language="c",
        source_file=source_file,
        source_code=source,
    )
    if not (source or "").strip():
        mod.parse_errors.append("Mã nguồn C đang trống.")
        return mod

    tokens = tokenize_c_source(source)
    parser = _CParser(tokens)
    decls = parser.parse_program()
    mod.parse_errors.extend(parser.errors)
    lines = source.splitlines()

    if not decls and not mod.parse_errors:
        mod.parse_errors.append("Không tìm thấy định nghĩa hàm C hợp lệ trong mã nguồn.")

    for decl in decls:
        snippet = "\n".join(lines[max(0, decl.line_start - 1) : decl.line_end])
        fn = IRFunction(
            name=decl.name,
            source_lang="c",
            source_file=source_file,
            line_start=decl.line_start,
            line_end=decl.line_end,
            source_code=snippet,
        )
        builder = _CSSABuilder(fn)
        for pname, ptype in decl.params:
            pv = builder.new_var(pname, ptype)
            fn.params.append(pv)
            builder._env[pname] = pv
        _lower_c_stmts(builder, decl.body)
        if not builder.cur_block.is_terminated():
            builder.emit(ReturnOp(line=decl.line_end, value=None))
        mod.functions.append(fn)

    return mod
