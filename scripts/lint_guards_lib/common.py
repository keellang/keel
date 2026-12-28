"""Shared constants, data types, and C/Keel parsers for lint_guards."""

import argparse
import ast
from collections import Counter
from dataclasses import dataclass, asdict
import hashlib
import json
import pathlib
import re
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

# ---- Shared constants ----

COMPOSITION_LAYERS = frozenset({"cli", "main", "lib"})

LAYER_RANK: Dict[str, int] = {
    "support": 0,
    "syntax": 1,
    "pkg": 2,
    "check": 4,
    "ir": 5,
    "eval": 6,
    "wasm": 6,
    "llvm": 6,
    "jvm": 6,
    "clr": 6,
    "build": 7,
    "cli": 8,
    "main": 9,
    "lib": 9,
}

# Exact per-occurrence fingerprint baselines on 7388936 (post-Wave 7.1-7.4, multiset ratchets).
# Replacing a grandfathered defect with a different one elsewhere fails immediately.
BASELINES = {
    # LG-005: Counter of "<rel>:<fn>:<normalized_call>" (eliminated in Wave 7 Follow-up A)
    "unsafe_strto_fingerprints": Counter(),
    # LG-006: Counter of "<rel>:<normalized_stmt>" (eliminated in Wave 7 Follow-up A)
    "unchecked_wait_fingerprints": Counter(),
    # LG-006: Counter of "<rel>:<fn>:<var>"
    "local_static_fingerprints": Counter({
        "runtime/native/keel_par.c:par_detect_hw_threads:cached": 1,
        "runtime/native/keel_par.c:par_now_ns:cached_freq": 1,
    }),
    # LG-011: Counter of "<rel>:<callee>:<param>:<arg>" (eliminated in Wave 7.2 #112)
    "bool_param_mismatch_fingerprints": Counter(),
    # LG-013: Counter of "<rel>:<enclosing_fn_or_snippet>"
    "powershell_fingerprints": Counter({
        "compiler/llvm/llvm_native.keel:compile_batch_rsp": 1,
        "compiler/llvm/llvm_native.keel:run_parallel_commands": 1,
        "compiler/llvm/llvm_native.keel:run_windows": 1,
    }),
    # LG-015: non-exported Error subclass names (eliminated in Wave 7.4 #95/#104)
    "wasm_error_classes": Counter(),
    # LG-015: Counter of "<rel>:<expr>"
    "wasm_jit_map_fingerprints": Counter({
        "runtime/wasm_host/jit_compiler.mjs:params.map(ps=>`r${ps}`)": 1,
    }),
    # LG-016: Counter of "<normalized_expr>" (eliminated in Wave 7.4 #91)
    "jvm_ktable_remove_fingerprints": Counter(),
    # LG-017: CI jobs installing Java without KEEL_REQUIRE_JVM=1 (eliminated in Wave 7.1 #87)
    "ci_missing_jvm_require_jobs": frozenset(),
    # LG-017: Counter of "<fn>:<tool>" (eliminated in Wave 7.5)
    "silent_skip_fingerprints": Counter(),
    # LG-017: release.yml missing export_corpus.py --verify (eliminated in Wave 7.1 #87)
    "release_missing_corpus_verify": False,
    # LG-018: Counter of "<rel>:<fn>:<cmd_head>" (eliminated in Wave 7 Follow-up A)
    "subprocess_no_timeout_fingerprints": Counter(),
    # LG-018: Counter of "<rel>:<fn>:<cmd_head>" (eliminated in Wave 7 Follow-up A)
    "subprocess_no_encoding_fingerprints": Counter(),
}

POSIX_ONLY_HEADERS = frozenset({
    "unistd.h",
    "pthread.h",
    "poll.h",
    "dirent.h",
    "arpa/inet.h",
    "dlfcn.h",
    "sys/socket.h",
    "sys/epoll.h",
    "sys/event.h",
    "sys/wait.h",
    "sys/time.h",
    "sys/resource.h",
    "sys/mman.h",
    "sys/uio.h",
    "sys/ioctl.h",
    "sys/un.h",
    "netinet/in.h",
    "netinet/tcp.h",
    "mach-o/dyld.h",
})

ISO_STDLIB_HEADERS = frozenset({
    "assert.h",
    "complex.h",
    "ctype.h",
    "errno.h",
    "fenv.h",
    "float.h",
    "inttypes.h",
    "iso646.h",
    "limits.h",
    "math.h",
    "setjmp.h",
    "signal.h",
    "stdalign.h",
    "stdarg.h",
    "stdatomic.h",
    "stdbool.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "stdnoreturn.h",
    "string.h",
    "tgmath.h",
    "threads.h",
    "time.h",
    "uchar.h",
    "wchar.h",
    "wctype.h",
})

ALLOWED_RUNTIME_THREAD_FILES = frozenset({
    "runtime/native/keel_sched.c",
    "runtime/native/keel_par.c",
    "runtime/native/keel_host_win.c",
})

REQUIRED_GITATTR_PATTERNS = (
    "bootstrap/keel_stage1.keel",
    "compiler/**/*.keel",
    "runtime/native/*.[ch]",
    "bootstrap/seeds/MANIFEST.sha256",
    "bootstrap/seeds/runtime_snapshot/*.[ch]",
    "scripts/*.py",
    "proofs/Makefile",
)

RECOMMENDED_GITATTR_PATTERNS = (
    ".github/workflows/*.yml",
    "runtime/jvm/*.java",
    "runtime/clr/*.cs",
    "runtime/keel_wasm_host.mjs",
    "runtime/wasm_host/*.mjs",
)

GC_FLAG_TOKENS = (
    "KEEL_GC_OLD",
    "KEEL_GC_MARKED",
    "KEEL_GC_REMEMBERED",
    "KEEL_GC_FORWARDED",
)

GC_EXEMPT_FILES = frozenset({
    "keel_gc_core.c",
    "keel_gc_core.h",
    "keel_gc.c",
    "keel_rt_internal.h",
    "keel_test_smoke.h",
    "test_gc_smoke.c",
})

RUNTIME_MONOLITHS = (
    "runtime/keel_wasm_host.mjs",
    "runtime/clr/KeelClrRt.cs",
    "runtime/jvm/KeelRt.java",
)

INV003_SOFT_WARN_LOC = 2250
INV003_HARD_LOC = 2500
RUNTIME_MONOLITH_WARN_LOC = 5000
NATIVE_C_WARN_LOC = 2500
MAX_KEEL_LEX_DEPTH = 128


@dataclass(frozen=True)
class Finding:
    rule: str
    severity: str  # "ERROR" | "WARN"
    location: str
    message: str


@dataclass
class GuardReport:
    checks: int = 0
    findings: List[Finding] = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.findings is None:
            self.findings = []

    @property
    def errors(self) -> List[Finding]:
        return [f for f in self.findings if f.severity == "ERROR"]

    @property
    def warnings(self) -> List[Finding]:
        return [f for f in self.findings if f.severity == "WARN"]

    def err(self, rule: str, location: str, message: str) -> None:
        self.findings.append(Finding(rule=rule, severity="ERROR", location=location, message=message))

    def warn(self, rule: str, location: str, message: str) -> None:
        self.findings.append(Finding(rule=rule, severity="WARN", location=location, message=message))


# ---- Lexical & encoding helpers ----

def _read_text(path: pathlib.Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def _read_text_strict(path: pathlib.Path) -> str:
    return path.read_text(encoding="utf-8", errors="strict")


def _norm_ws(s: str) -> str:
    return re.sub(r"\s+", "", s)


def _check_multiset_ratchet(
    report: GuardReport,
    rule: str,
    observed: List[Tuple[str, str, str]],  # (fingerprint, location, detail)
    baseline: Counter,
) -> None:
    """Compare observed violations against exact per-fingerprint baseline counts."""
    seen: Counter = Counter()
    for fp, loc, detail in observed:
        seen[fp] += 1
        if seen[fp] <= baseline.get(fp, 0):
            report.warn(rule, loc, f"[baseline] {detail}")
        else:
            report.err(rule, loc, detail)


def _splice_c_lines(text: str) -> Tuple[str, List[int]]:
    """Apply C11 phase-2 backslash-newline splicing while mapping logical->physical line."""
    norm = text.replace("\r\n", "\n").replace("\r", "\n")
    out_chars: List[str] = []
    phys_lines: List[int] = [1]
    i, n = 0, len(norm)
    phys = 1
    while i < n:
        if norm[i] == "\\" and i + 1 < n and norm[i + 1] == "\n":
            phys += 1
            i += 2
            continue
        ch = norm[i]
        out_chars.append(ch)
        if ch == "\n":
            phys += 1
            phys_lines.append(phys)
        i += 1
    return "".join(out_chars), phys_lines


def _strip_c_comments(text: str, strip_strings: bool) -> Tuple[str, List[int]]:
    """Strip C comments (replacing block comments with one space) and optionally string bodies."""
    spliced, phys_map = _splice_c_lines(text)
    out: List[str] = []
    i, n = 0, len(spliced)
    while i < n:
        c = spliced[i]
        nxt = spliced[i + 1] if i + 1 < n else ""
        if c == "/" and nxt == "/":
            while i < n and spliced[i] != "\n":
                i += 1
            continue
        if c == "/" and nxt == "*":
            out.append(" ")
            i += 2
            while i + 1 < n and not (spliced[i] == "*" and spliced[i + 1] == "/"):
                if spliced[i] == "\n":
                    out.append("\n")
                i += 1
            i += 2
            continue
        if c in ('"', "'"):
            quote = c
            out.append(quote)
            i += 1
            while i < n:
                ch = spliced[i]
                if ch == "\n":
                    out.append("\n")
                if ch == "\\" and i + 1 < n:
                    if not strip_strings:
                        out.append(ch)
                        out.append(spliced[i + 1])
                    elif spliced[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if not strip_strings:
                    out.append(ch)
                i += 1
                if ch == quote:
                    if strip_strings:
                        out.append(quote)
                    break
            continue
        out.append(c)
        i += 1
    return "".join(out), phys_map


def _phys_line(phys_map: Sequence[int], logical_line1: int) -> int:
    idx = logical_line1 - 1
    if 0 <= idx < len(phys_map):
        return phys_map[idx]
    return phys_map[-1] if phys_map else logical_line1


# ---- C preprocessor boolean expression evaluator ----

_PP_TOK_RE = re.compile(r"\s*(defined|&&|\|\||!|\(|\)|[A-Za-z_][A-Za-z0-9_]*|\d+|.)")


def _parse_pp_expr(expr: str):
    """Parse supported C preprocessor Boolean expressions into AST tuples.

    Returns AST node or ('UNKNOWN',) on unsupported syntax.
    """
    tokens = [m.group(1) for m in _PP_TOK_RE.finditer(expr) if m.group(1).strip()]
    pos = 0

    def peek() -> str:
        return tokens[pos] if pos < len(tokens) else ""

    def consume() -> str:
        nonlocal pos
        t = tokens[pos]
        pos += 1
        return t

    def parse_or():
        node = parse_and()
        while peek() == "||":
            consume()
            node = ("OR", node, parse_and())
        return node

    def parse_and():
        node = parse_unary()
        while peek() == "&&":
            consume()
            node = ("AND", node, parse_unary())
        return node

    def parse_unary():
        t = peek()
        if t == "!":
            consume()
            return ("NOT", parse_unary())
        if t == "(":
            consume()
            inner = parse_or()
            if peek() == ")":
                consume()
                return inner
            return ("UNKNOWN",)
        if t == "defined":
            consume()
            if peek() == "(":
                consume()
                ident = consume() if pos < len(tokens) else ""
                if peek() == ")":
                    consume()
                    return ("DEF", ident)
                return ("UNKNOWN",)
            if pos < len(tokens) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", peek()):
                return ("DEF", consume())
            return ("UNKNOWN",)
        if t.isdigit():
            consume()
            return ("BOOL", int(t) != 0)
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t):
            consume()
            return ("UNKNOWN",)
        if t:
            consume()
        return ("UNKNOWN",)

    if not tokens:
        return ("UNKNOWN",)
    try:
        res = parse_or()
        return res if pos == len(tokens) else ("UNKNOWN",)
    except IndexError:
        return ("UNKNOWN",)


def _eval_pp_node(node, env: Dict[str, Optional[bool]]) -> Optional[bool]:
    """Three-valued evaluation: True, False, or None (unknown)."""
    kind = node[0]
    if kind == "BOOL":
        return node[1]
    if kind == "DEF":
        return env.get(node[1], None)
    if kind == "UNKNOWN":
        return None
    if kind == "NOT":
        v = _eval_pp_node(node[1], env)
        return None if v is None else (not v)
    if kind == "AND":
        a = _eval_pp_node(node[1], env)
        b = _eval_pp_node(node[2], env)
        if a is False or b is False:
            return False
        if a is True and b is True:
            return True
        return None
    if kind == "OR":
        a = _eval_pp_node(node[1], env)
        b = _eval_pp_node(node[2], env)
        if a is True or b is True:
            return True
        if a is False and b is False:
            return False
        return None
    return None


def _pp_branch_can_hold(conjuncts: Sequence[str], env: Dict[str, Optional[bool]]) -> bool:
    """Return True if all active branch conjuncts may simultaneously hold under env."""
    for expr in conjuncts:
        ast_node = _parse_pp_expr(expr)
        val = _eval_pp_node(ast_node, env)
        if val is False:
            return False
    return True


def _pp_excludes_win32(conjuncts: Sequence[str]) -> bool:
    """True iff NO assignment compatible with Windows (_WIN32=1, non-Windows OS macros=0) satisfies all conjuncts."""
    # Check both MSVC and MinGW-on-Windows (where __GNUC__ may be defined alongside _WIN32).
    envs = [
        {
            "_WIN32": True,
            "__linux__": False,
            "__APPLE__": False,
            "__unix__": False,
            "__wasi__": False,
            "__EMSCRIPTEN__": False,
            "__FreeBSD__": False,
            "_MSC_VER": True,
            "__GNUC__": False,
            "__clang__": False,
        },
        {
            "_WIN32": True,
            "__linux__": False,
            "__APPLE__": False,
            "__unix__": False,
            "__wasi__": False,
            "__EMSCRIPTEN__": False,
            "__FreeBSD__": False,
            "_MSC_VER": False,
            "__GNUC__": True,
            "__clang__": False,
        },
        {
            "_WIN32": True,
            "__linux__": False,
            "__APPLE__": False,
            "__unix__": False,
            "__wasi__": False,
            "__EMSCRIPTEN__": False,
            "__FreeBSD__": False,
            "_MSC_VER": False,
            "__GNUC__": True,
            "__clang__": True,
        },
    ]
    return all(not _pp_branch_can_hold(conjuncts, env) for env in envs)


def _pp_implies_gnu(conjuncts: Sequence[str]) -> bool:
    """True iff branch cannot hold when both __GNUC__ and __clang__ are undefined."""
    non_gnu_env = {"__GNUC__": False, "__clang__": False, "_MSC_VER": True}
    return not _pp_branch_can_hold(conjuncts, non_gnu_env)


# ---- Iterative Keel lexer (imports + interpolation-aware string extraction) ----

def _is_ident_start(c: str) -> bool:
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_"


def _is_ident_char(c: str) -> bool:
    return _is_ident_start(c) or ("0" <= c <= "9")


def _lex_keel_imports_and_strings(
    text: str,
    location: str = "<input>",
    report: Optional[GuardReport] = None,
) -> Tuple[List[Tuple[str, str]], List[Tuple[int, str]]]:
    """Single iterative Keel lexer extracting `import module L.M` and string literals.

    Handles nested block comments, raw strings, byte strings, char literals,
    escaped physical newlines, and arbitrarily nested `${...}` interpolations
    without Python recursion.
    """
    imports: List[Tuple[str, str]] = []
    lits: List[Tuple[int, str]] = []
    n = len(text)
    i = 0
    line = 1
    # Stack frames: ("interp", brace_depth) or ("str", quote, start_line, buf_list)
    ctx: List[tuple] = []
    # Small state machine for top-level / interp token sequence `import module L.M`
    imp_state = 0
    imp_layer = ""

    def emit_tok(tok: str) -> None:
        nonlocal imp_state, imp_layer
        if imp_state == 0:
            if tok == "import":
                imp_state = 1
        elif imp_state == 1:
            imp_state = 2 if tok == "module" else (1 if tok == "import" else 0)
        elif imp_state == 2:
            if tok and _is_ident_start(tok[0]):
                imp_layer = tok
                imp_state = 3
            else:
                imp_state = 1 if tok == "import" else 0
        elif imp_state == 3:
            imp_state = 4 if tok == "." else (1 if tok == "import" else 0)
        elif imp_state == 4:
            if tok and _is_ident_start(tok[0]):
                imports.append((imp_layer, tok))
            imp_state = 1 if tok == "import" else 0

    while i < n:
        if ctx and ctx[-1][0] == "str":
            _, quote, start_line, buf = ctx[-1]
            c = text[i]
            if c == "\n":
                line += 1
                buf.append(c)
                i += 1
                continue
            if c == "\\":
                if i + 1 < n:
                    nxt = text[i + 1]
                    if nxt == "\n":
                        line += 1
                    elif nxt == "n":
                        buf.append("\n")
                    elif nxt == "t":
                        buf.append("\t")
                    elif nxt == "r":
                        buf.append("\r")
                    else:
                        buf.append(nxt)
                    i += 2
                else:
                    i += 1
                continue
            if quote == '"' and c == "$" and i + 1 < n and text[i + 1] == "{":
                if len(ctx) >= MAX_KEEL_LEX_DEPTH:
                    if report is not None:
                        report.err("LG-001", f"{location}:{line}", f"Keel interpolation nesting exceeds {MAX_KEEL_LEX_DEPTH}")
                    break
                lits.append((start_line, "".join(buf)))
                buf.clear()
                ctx.append(("interp", 1))
                imp_state = 0
                i += 2
                continue
            if c == quote:
                lits.append((start_line, "".join(buf)))
                ctx.pop()
                emit_tok("<lit>")
                i += 1
                continue
            buf.append(c)
            i += 1
            continue

        c = text[i]
        if c == "\n":
            line += 1
            i += 1
            continue
        if c in " \t\r":
            i += 1
            continue
        if c == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl
            continue
        if c == "/" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "\n":
                    line += 1
                    i += 1
                elif i + 1 < n and text[i] == "/" and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif i + 1 < n and text[i] == "*" and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if c == "b" and i + 1 < n and text[i + 1] == '"':
            i += 2
            while i < n:
                ch = text[i]
                if ch == "\n":
                    line += 1
                if ch == "\\" and i + 1 < n:
                    if text[i + 1] == "\n":
                        line += 1
                    i += 2
                    continue
                i += 1
                if ch == '"':
                    break
            emit_tok("<lit>")
            continue
        if c == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - i - 1
                start_line = line
                buf = []
                i = j + 1
                while i < n:
                    ch = text[i]
                    if ch == "\n":
                        line += 1
                    if ch == '"':
                        k = i + 1
                        while k < n and text[k] == "#":
                            k += 1
                        if k - i - 1 >= hashes:
                            i += 1 + hashes
                            break
                    buf.append(ch)
                    i += 1
                lits.append((start_line, "".join(buf)))
                emit_tok("<lit>")
                continue
        if c == '"':
            ctx.append(("str", '"', line, []))
            i += 1
            continue
        if c == "'":
            i += 1
            while i < n:
                ch = text[i]
                if ch == "\n":
                    line += 1
                if ch == "\\" and i + 1 < n:
                    if text[i + 1] == "\n":
                        line += 1
                    i += 2
                    continue
                i += 1
                if ch == "'":
                    break
            emit_tok("<lit>")
            continue
        if ctx and ctx[-1][0] == "interp":
            if c == "{":
                ctx[-1] = ("interp", ctx[-1][1] + 1)
                emit_tok("{")
                i += 1
                continue
            if c == "}":
                bdepth = ctx[-1][1] - 1
                if bdepth == 0:
                    ctx.pop()
                    # Resume surrounding string literal on current line.
                    if ctx and ctx[-1][0] == "str":
                        _, q, _, old_buf = ctx[-1]
                        ctx[-1] = ("str", q, line, old_buf)
                    imp_state = 0
                else:
                    ctx[-1] = ("interp", bdepth)
                    emit_tok("}")
                i += 1
                continue
        if _is_ident_start(c):
            j = i + 1
            while j < n and _is_ident_char(text[j]):
                j += 1
            emit_tok(text[i:j])
            i = j
            continue
        emit_tok(c)
        i += 1
    return imports, lits


def _scan_keel_imports(text: str) -> List[Tuple[str, str]]:
    imports, _ = _lex_keel_imports_and_strings(text)
    return imports


def _extract_keel_string_literals(text: str) -> List[Tuple[int, str]]:
    _, lits = _lex_keel_imports_and_strings(text)
    return lits


def _tarjan_sccs(nodes: Sequence[str], adj: Dict[str, Set[str]]) -> List[List[str]]:
    index = 0
    stack: List[str] = []
    on_stack: Set[str] = set()
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    sccs: List[List[str]] = []

    for root in nodes:
        if root in indices:
            continue
        call_stack: List[Tuple[str, List[str], int]] = [(root, sorted(adj.get(root, ())), 0)]
        indices[root] = lowlink[root] = index
        index += 1
        stack.append(root)
        on_stack.add(root)
        while call_stack:
            v, nbrs, pos = call_stack[-1]
            if pos < len(nbrs):
                w = nbrs[pos]
                call_stack[-1] = (v, nbrs, pos + 1)
                if w not in indices:
                    indices[w] = lowlink[w] = index
                    index += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, sorted(adj.get(w, ())), 0))
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[v])
                if lowlink[v] == indices[v]:
                    comp: List[str] = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1 or v in adj.get(v, ()):
                        sccs.append(sorted(comp))
    return sccs


def _split_balanced_args(arg_str: str) -> List[str]:
    args: List[str] = []
    depth = 0
    buf: List[str] = []
    i, n = 0, len(arg_str)
    while i < n:
        c = arg_str[i]
        if c in ('"', "'"):
            q = c
            buf.append(c)
            i += 1
            while i < n:
                ch = arg_str[i]
                buf.append(ch)
                if ch == "\\" and i + 1 < n:
                    buf.append(arg_str[i + 1])
                    i += 2
                    continue
                i += 1
                if ch == q:
                    break
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif c == "," and depth == 0:
            part = "".join(buf).strip()
            if part:
                args.append(part)
            buf = []
            i += 1
            continue
        buf.append(c)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        args.append(tail)
    return args


def _find_balanced_paren_end(text: str, open_idx: int) -> int:
    depth = 0
    i, n = open_idx, len(text)
    while i < n:
        c = text[i]
        if c in ('"', "'"):
            q = c
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == q:
                    i += 1
                    break
                i += 1
            continue
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and _find_balanced_paren_end(s, 0) == len(s) - 1:
        s = s[1:-1].strip()
    return s
