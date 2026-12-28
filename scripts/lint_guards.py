#!/usr/bin/env python3
"""Static lint, invariant, and exact-baseline ratchet guards for Keel.

Covers historical defect classes recovered from Wave 1-6.5b, v0.3-v1.4,
build/test speedup, and benchmark audits while guaranteeing zero false
positives on clean code and zero blocking churn on pre-existing baseline
items tracked in Wave 7.1-7.4.

Usage:
    python3 scripts/lint_guards.py [--repo PATH] [--benchmarks PATH]
                                   [--strict-warnings] [--json]
"""
from __future__ import annotations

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
    "pkg_host": 3,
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
    "runtime/native/keel_host_os.c",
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


# ---- Guard 1: LG-001 .arch-budget.json import graph ----

def check_arch_budget(repo: pathlib.Path, report: GuardReport) -> None:
    budget_path = repo / ".arch-budget.json"
    compiler_dir = repo / "compiler"
    if not budget_path.is_file() or not compiler_dir.is_dir():
        return
    report.checks += 1
    try:
        raw_budget = _read_text_strict(budget_path)
    except UnicodeDecodeError as exc:
        report.err("LG-001", ".arch-budget.json", f"invalid UTF-8 encoding: {exc}")
        return
    try:
        budget = json.loads(raw_budget)
    except json.JSONDecodeError as exc:
        report.err("LG-001", ".arch-budget.json", f"malformed JSON: {exc}")
        return
    if not isinstance(budget, dict):
        report.err("LG-001", ".arch-budget.json", "root value must be a JSON object")
        return
    if "disabled" in budget:
        if not isinstance(budget["disabled"], bool):
            report.err("LG-001", ".arch-budget.json", f"`disabled` must be boolean, got {type(budget['disabled']).__name__}")
            return
        if budget["disabled"] is True:
            return
    limits = budget.get("limits", {})
    if not isinstance(limits, dict):
        report.err("LG-001", ".arch-budget.json", "`limits` must be a JSON object")
        return

    mod_files: Dict[str, pathlib.Path] = {}
    mod_layer: Dict[str, str] = {}
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(compiler_dir).as_posix()
        parts = rel.split("/")
        stem = fpath.stem
        if len(parts) == 1:
            key = stem
            layer = stem
        else:
            layer = parts[0]
            key = f"{layer}.{stem}"
        if key in mod_files:
            report.err(
                "LG-001",
                f"compiler/{rel}",
                f"duplicate module key `{key}` collides with {mod_files[key].relative_to(repo).as_posix()}",
            )
            continue
        mod_files[key] = fpath
        mod_layer[key] = layer

    adj: Dict[str, Set[str]] = {k: set() for k in mod_files}
    layer_adj: Dict[str, Set[str]] = {}
    for key, fpath in mod_files.items():
        src_layer = mod_layer[key]
        layer_adj.setdefault(src_layer, set())
        imports, _ = _lex_keel_imports_and_strings(_read_text(fpath), fpath.relative_to(repo).as_posix(), report)
        for imp_layer, imp_name in imports:
            target = f"{imp_layer}.{imp_name}"
            if target in mod_files:
                adj[key].add(target)
                if imp_layer != src_layer:
                    layer_adj[src_layer].add(imp_layer)

    sccs = _tarjan_sccs(sorted(mod_files), adj)
    scc_count = len(sccs)
    max_scc = max((len(c) for c in sccs), default=0)
    report.checks += 2
    if limits.get("scc_count") is not None and scc_count > limits["scc_count"]:
        report.err("LG-001", ".arch-budget.json", f"scc_count={scc_count} > {limits['scc_count']}: {sccs[:3]}")
    if limits.get("max_scc_size") is not None and max_scc > limits["max_scc_size"]:
        report.err("LG-001", ".arch-budget.json", f"max_scc_size={max_scc} > {limits['max_scc_size']}: {sccs[:3]}")

    upper_edges: List[str] = []
    for src, targets in sorted(adj.items()):
        sr = LAYER_RANK.get(mod_layer[src])
        if sr is None:
            continue
        for dst in sorted(targets):
            dr = LAYER_RANK.get(mod_layer[dst])
            if dr is not None and dr > sr:
                upper_edges.append(f"{src}->{dst}")
    report.checks += 1
    if limits.get("upper_triangle_edges") is not None and len(upper_edges) > limits["upper_triangle_edges"]:
        report.err(
            "LG-001",
            ".arch-budget.json",
            f"upper_triangle_edges={len(upper_edges)} > {limits['upper_triangle_edges']}: {upper_edges[:5]}",
        )

    fan_limit = limits.get("max_module_fan_out")
    if fan_limit is not None:
        report.checks += 1
        for layer, targets in sorted(layer_adj.items()):
            if layer in COMPOSITION_LAYERS:
                continue
            if len(targets) > fan_limit:
                report.err(
                    "LG-001",
                    f"compiler/{layer}",
                    f"cross-layer fan-out={len(targets)} > {fan_limit}: {sorted(targets)}",
                )


# ---- Guard 2: LG-002 INV-003 soft LOC warning & runtime monolith advisory ----

def check_inv003_and_monoliths(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if compiler_dir.is_dir():
        for fpath in sorted(compiler_dir.rglob("*.keel")):
            rel = fpath.relative_to(repo).as_posix()
            loc = len(_read_text(fpath).splitlines())
            report.checks += 1
            if loc > INV003_HARD_LOC:
                report.err("LG-002", rel, f"INV-003 exceeded: {loc} > {INV003_HARD_LOC} LOC")
            elif loc > INV003_SOFT_WARN_LOC:
                report.warn(
                    "LG-002",
                    rel,
                    f"INV-003 soft warning: {loc}/{INV003_HARD_LOC} LOC ({INV003_HARD_LOC - loc} headroom)",
                )
    rt_candidates: List[pathlib.Path] = []
    for rel in RUNTIME_MONOLITHS:
        p = repo / rel
        if p.is_file():
            rt_candidates.append(p)
    for sub, pat in (("runtime/wasm_host", "*.mjs"), ("runtime/clr", "*.cs"), ("runtime/jvm", "*.java")):
        d = repo / sub
        if d.is_dir():
            for p in sorted(d.glob(pat)):
                if p.is_file() and p not in rt_candidates:
                    rt_candidates.append(p)
    for p in rt_candidates:
        rel = p.relative_to(repo).as_posix()
        loc = len(_read_text(p).splitlines())
        report.checks += 1
        if loc > RUNTIME_MONOLITH_WARN_LOC:
            report.warn("LG-002", rel, f"runtime monolith advisory: {loc} LOC (> {RUNTIME_MONOLITH_WARN_LOC})")


# ---- Guard 3: LG-003 Plain C11 / MSVC portability & branch-sensitive include ordering ----

_GNU_EXT_RE = re.compile(
    r"\b(__builtin_[A-Za-z0-9_]+|__attribute__\s*\(|__int128(?:_t)?|__asm__|__typeof__)"
)
_STMT_EXPR_RE = re.compile(r"\(\s*\{")


def check_c11_msvc_portability(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    freestanding_or_test = {"keel_gc_core.c", "keel_cabi_check.c", "test_abi_v05.c", "test_gc_smoke.c"}
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        raw = _read_text(fpath)
        clean, phys_map = _strip_c_comments(raw, strip_strings=False)
        code_no_str, _ = _strip_c_comments(raw, strip_strings=True)
        lines = clean.splitlines()
        code_lines = code_no_str.splitlines()
        report.checks += 1

        # Each frame: [excluded_exprs_list, current_expr, saw_else_bool, entry_seen_internal, branch_seen_results]
        pp_stack: List[list] = []
        seen_internal = False
        is_c_checked = fpath.suffix == ".c" and fpath.name not in freestanding_or_test

        def active_conjuncts() -> List[str]:
            conj: List[str] = []
            for frame in pp_stack:
                for ex in frame[0]:
                    conj.append(f"!({ex})")
                cur = frame[1]
                if cur is not None:
                    conj.append(cur)
            return conj

        for idx, line in enumerate(lines, 1):
            plin = _phys_line(phys_map, idx)
            stripped = line.strip()
            if stripped.startswith("#"):
                m_if = re.match(r"^#\s*if\s+(.*)$", stripped)
                m_ifdef = re.match(r"^#\s*ifdef\s+(\w+)", stripped)
                m_ifndef = re.match(r"^#\s*ifndef\s+(\w+)", stripped)
                m_elif = re.match(r"^#\s*elif\s+(.*)$", stripped)
                m_else = re.match(r"^#\s*else\b", stripped)
                m_endif = re.match(r"^#\s*endif\b", stripped)
                if m_if:
                    pp_stack.append([[], m_if.group(1).strip(), False, seen_internal, []])
                    continue
                if m_ifdef:
                    pp_stack.append([[], f"defined({m_ifdef.group(1)})", False, seen_internal, []])
                    continue
                if m_ifndef:
                    pp_stack.append([[], f"!defined({m_ifndef.group(1)})", False, seen_internal, []])
                    continue
                if m_elif and pp_stack:
                    fr = pp_stack[-1]
                    fr[4].append(seen_internal)
                    if fr[1] is not None:
                        fr[0].append(fr[1])
                    fr[1] = m_elif.group(1).strip()
                    seen_internal = fr[3]
                    continue
                if m_else and pp_stack:
                    fr = pp_stack[-1]
                    fr[4].append(seen_internal)
                    if fr[1] is not None:
                        fr[0].append(fr[1])
                    fr[1] = None
                    fr[2] = True
                    seen_internal = fr[3]
                    continue
                if m_endif and pp_stack:
                    fr = pp_stack.pop()
                    fr[4].append(seen_internal)
                    # If no #else, the implicit skipped branch keeps entry state fr[3].
                    if not fr[2]:
                        fr[4].append(fr[3])
                    seen_internal = all(fr[4])
                    continue
                m_inc = re.match(r'^#\s*include\s*([<"])([^>"]+)[>"]', stripped)
                if m_inc:
                    delim, hdr = m_inc.group(1), m_inc.group(2)
                    if hdr in ("keel_rt_internal.h", "keel_cabi.h"):
                        seen_internal = True
                    elif is_c_checked and not seen_internal and delim == "<" and hdr in ISO_STDLIB_HEADERS:
                        report.err(
                            "LG-003",
                            f"{rel}:{plin}",
                            f"ISO C header <{hdr}> may be included before \"keel_rt_internal.h\" (breaks MSVC _CRT_SECURE_NO_WARNINGS)",
                        )
                    if hdr in POSIX_ONLY_HEADERS and not _pp_excludes_win32(active_conjuncts()):
                        report.err(
                            "LG-003",
                            f"{rel}:{plin}",
                            f"POSIX-only header <{hdr}> not guarded by !defined(_WIN32)",
                        )
                continue

            cline = code_lines[idx - 1] if idx - 1 < len(code_lines) else ""
            conj = active_conjuncts()
            m_gnu = _GNU_EXT_RE.search(cline)
            if m_gnu and not _pp_implies_gnu(conj):
                report.err(
                    "LG-003",
                    f"{rel}:{plin}",
                    f"GNU/Clang extension `{m_gnu.group(1).strip()}` used without #if defined(__GNUC__)/__clang__ guard",
                )
            if _STMT_EXPR_RE.search(cline) and not _pp_implies_gnu(conj):
                report.err(
                    "LG-003",
                    f"{rel}:{plin}",
                    "GNU statement expression `({` used without #if defined(__GNUC__)/__clang__ guard",
                )


# ---- Guard 4: LG-004 Unchecked nursery pointer subtraction ----

def check_gc_ptr_sub(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # Normalize optional parens and match identifier.(->)nursery_limit - identifier.(->)nursery_cur
    pat = re.compile(
        r"\(*\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*(?:->|\.)\s*)?nursery_limit\s*\)*\s*-\s*\(*\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*(?:->|\.)\s*)?nursery_cur\s*\)*"
    )
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        report.checks += 1
        for idx, line in enumerate(code.splitlines(), 1):
            if pat.search(line):
                report.err(
                    "LG-004",
                    f"{rel}:{_phys_line(phys_map, idx)}",
                    "raw `nursery_limit - nursery_cur` pointer subtraction is C11 UB on NULL; cast to uintptr_t with nlim > ncur guard",
                )


# ---- Guard 5: LG-005 Safe strto* / ban atoi ----

def _enclosing_c_func_bounds(lines: Sequence[str], line_idx0: int) -> Tuple[str, int, int]:
    """Best-effort enclosing C function name and [start, end) line range."""
    fn_re = re.compile(r"^(?:static\s+|inline\s+|extern\s+)*[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;]*$")
    start = 0
    fn_name = "<unknown>"
    for i in range(line_idx0, -1, -1):
        m = fn_re.match(lines[i])
        if m and m.group(1) not in ("if", "for", "while", "switch", "return"):
            fn_name = m.group(1)
            start = i
            break
    depth = 0
    opened = False
    end = len(lines)
    for i in range(start, len(lines)):
        depth += lines[i].count("{") - lines[i].count("}")
        if "{" in lines[i]:
            opened = True
        if opened and depth <= 0:
            end = i + 1
            break
    return fn_name, start, end


def _has_strict_digit_guard(text_with_chars: str) -> bool:
    if re.search(r"\bisdigit\s*\(", text_with_chars):
        return True
    # Require BOTH lower bound ('0' or 48) and upper bound ('9' or 57) on the same operand.
    m_lo = re.search(r"([A-Za-z_][A-Za-z0-9_\[\]\->\.]*)\s*(?:>=|<)\s*(?:'0'|48\b)", text_with_chars)
    if m_lo:
        op = re.escape(m_lo.group(1))
        if re.search(rf"{op}\s*(?:<=|>)\s*(?:'9'|57\b)", text_with_chars):
            return True
    return False


def check_safe_strto_and_atoi(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # Allow arbitrarily nested parenthesized function designators: ((atoi))(s), ((strtoull))(s, &end, 10)
    atoi_re = re.compile(r"(?:\(\s*)*\b(atoi|atol|atoll)\b(?:\s*\))*\s*\(")
    strto_re = re.compile(r"(?:\(\s*)*\b(strto(?:u?ll?|l))\b(?:\s*\))*\s*\(")
    baseline = BASELINES["unsafe_strto_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    for fpath in sorted(rt_dir.glob("*.c")):
        rel = fpath.relative_to(repo).as_posix()
        raw = _read_text(fpath)
        clean_chars, phys_map = _strip_c_comments(raw, strip_strings=False)
        code_lines = clean_chars.splitlines()
        report.checks += 1
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            m_atoi = atoi_re.search(line)
            if m_atoi:
                report.err("LG-005", f"{rel}:{plin}", f"unsafe `{m_atoi.group(1)}()` forbidden; use validated strto*")
            m_st = strto_re.search(line)
            if m_st:
                fn, f_start, f_end = _enclosing_c_func_bounds(code_lines, idx - 1)
                before_text = "\n".join(code_lines[f_start:idx - 1])
                after_text = "\n".join(code_lines[idx:f_end])
                # Enforce order: errno=0 BEFORE strto*, errno check AFTER strto* (before next errno=0 or strto*).
                next_reset = re.search(r"\berrno\s*=\s*0\b|\bstrto(?:u?ll?|l)\b", after_text)
                after_slice = after_text[:next_reset.start()] if next_reset else after_text
                has_reset_before = bool(re.search(r"\berrno\s*=\s*0\b", before_text))
                has_check_after = bool(re.search(r"\berrno\s*(?:!=|==)\s*(?:0|ERANGE)\b", after_slice))
                has_digit_guard = _has_strict_digit_guard(before_text) or _has_strict_digit_guard(after_slice)
                if not (has_reset_before and has_check_after and has_digit_guard):
                    open_i = line.find("(", m_st.end() - 1)
                    close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                    call_sig = _norm_ws(line[m_st.start():close_i + 1]) if close_i >= 0 else m_st.group(1)
                    fp = f"{rel}:{fn}:{call_sig}"
                    missing = []
                    if not has_reset_before:
                        missing.append("errno=0 before call")
                    if not has_check_after:
                        missing.append("errno/ERANGE check after call")
                    if not has_digit_guard:
                        missing.append("leading-digit guard")
                    observed.append((fp, f"{rel}:{plin}", f"strto* in {fn} missing {', '.join(missing)}"))
    _check_multiset_ratchet(report, "LG-005", observed, baseline)


# ---- Guard 6: LG-006 Statement-scoped WaitFor* & function-scoped mutable local static ----

def _is_discarded_wait_prefix(prefix: str) -> bool:
    """Return True iff prefix before WaitFor* is strictly statement-introducer/void-cast tokens."""
    s = prefix.strip()
    while s:
        m_lbl = re.match(r"^[A-Za-z_][A-Za-z0-9_]*\s*:\s*", s)
        if m_lbl:
            s = s[m_lbl.end():]
            continue
        m_kw = re.match(r"^(?:else\s+)?(?:if|while|for)\s*\(", s)
        if m_kw:
            open_i = s.find("(", m_kw.start())
            close_i = _find_balanced_paren_end(s, open_i)
            if close_i < 0:
                return False
            s = s[close_i + 1:].strip()
            continue
        m_else = re.match(r"^else\b", s)
        if m_else:
            s = s[m_else.end():].strip()
            continue
        m_void = re.match(r"^\(\s*void\s*\)", s)
        if m_void:
            s = s[m_void.end():].strip()
            continue
        return False
    return True


def check_wait_and_local_static(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    wait_re = re.compile(r"\b(WaitFor(?:Single|Multiple)Objects?)\s*\(")
    wait_base = BASELINES["unchecked_wait_fingerprints"]
    static_base = BASELINES["local_static_fingerprints"]
    obs_waits: List[Tuple[str, str, str]] = []
    obs_statics: List[Tuple[str, str, str]] = []

    for fpath in sorted(rt_dir.glob("*.c")):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        brace_depth = 0
        # Track current function body scope by brace depth.
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            # Detect bare WaitFor* statements (every occurrence on line, paren-depth-aware sep scan).
            for m_w in wait_re.finditer(line):
                before = line[:m_w.start()]
                pdepth = 0
                sep_i = -1
                for bi in range(len(before) - 1, -1, -1):
                    ch = before[bi]
                    if ch == ")":
                        pdepth += 1
                    elif ch == "(":
                        pdepth = max(0, pdepth - 1)
                    elif pdepth == 0 and ch in (";", "{", "}"):
                        sep_i = bi
                        break
                prefix = before[sep_i + 1:].strip() if sep_i >= 0 else before.strip()
                open_i = line.find("(", m_w.end() - 1)
                close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                suffix = line[close_i + 1:].strip() if close_i >= 0 else ""
                is_discarded = _is_discarded_wait_prefix(prefix) and suffix.startswith(";")
                if is_discarded:
                    call_sig = _norm_ws(line[m_w.start():close_i + 1]) if close_i >= 0 else m_w.group(1)
                    obs_waits.append((f"{rel}:{call_sig}", f"{rel}:{plin}", f"unchecked {call_sig} return value"))

            # Function-scoped mutable static (brace depth at `static` token, independent of formatting!).
            for m_st in re.finditer(r"\bstatic\b([^;]+);", line):
                before_st = line[:m_st.start()]
                if brace_depth + before_st.count("{") - before_st.count("}") < 1:
                    continue
                decl = m_st.group(1)
                if re.search(r"\bconst\b", decl):
                    continue
                m_var = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:=|\[|$)", decl)
                if not m_var:
                    continue
                vname = m_var.group(1)
                fn, f_start, f_end = _enclosing_c_func_bounds(code_lines, idx - 1)
                fn_body = "\n".join(code_lines[f_start:f_end])
                synced = bool(
                    re.search(r"\b_Atomic\b", decl)
                    or re.search(rf"(?:par_atomic_|Interlocked|atomic_)\w*\s*\([^)]*&\s*{re.escape(vname)}\b", fn_body)
                )
                if synced:
                    obs_statics.append((f"{rel}:{fn}:{vname}", f"{rel}:{plin}", f"atomic function-local static `{vname}` in {fn}"))
                else:
                    report.err(
                        "LG-006",
                        f"{rel}:{plin}",
                        f"unsynchronized mutable function-local static `{vname}` in {fn} (C11 data race)",
                    )
            brace_depth += line.count("{") - line.count("}")
            if brace_depth < 0:
                brace_depth = 0

    _check_multiset_ratchet(report, "LG-006", obs_waits, wait_base)
    _check_multiset_ratchet(report, "LG-006", obs_statics, static_base)


# ---- Guard 7: LG-007 Single-thread cooperative scheduler boundary (TCB.md:18) ----

def check_runtime_thread_boundary(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    thr_re = re.compile(r"\(?\b(pthread_create|CreateThread|_beginthread|_beginthreadex|thrd_create)\b\)?\s*\(")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        if fpath.name.startswith("test_"):
            continue
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        report.checks += 1
        allowed_here = rel in ALLOWED_RUNTIME_THREAD_FILES
        for idx, line in enumerate(code.splitlines(), 1):
            m = thr_re.search(line)
            if m and not allowed_here:
                report.err(
                    "LG-007",
                    f"{rel}:{_phys_line(phys_map, idx)}",
                    f"OS thread creation `{m.group(1)}()` outside allowed par-pool/pipe-pump files violates proofs/TCB.md:18",
                )


# ---- Guard 8: LG-008 GC core perimeter & bypass guard ----

def check_gc_core_bypass(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    remset_acc_re = re.compile(r"->\s*remset\b")
    remset_free_re = re.compile(r"\bfree\s*\([^;]*->\s*remset\b")
    remset_write_re = re.compile(r"->\s*remset\s*\[[^\]]+\]\s*\)*\s*(?:\+|-|\*|/|%|&|\||\^)?(?<![=!<>])=(?!=)")
    flag_mut_re = re.compile(r"\bflags\s*(?:\|=|&=|\^=|(?<![=!<>])=(?!=))\s*[^;]*\b(KEEL_GC_MARKED|KEEL_GC_FORWARDED)\b")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        if fpath.name in ("keel_gc_core.c", "keel_gc_core.h"):
            for idx, line in enumerate(code_lines, 1):
                for bad in ("malloc(", "calloc(", "realloc(", "free(", "abort("):
                    if bad in line:
                        report.err("LG-008", f"{rel}:{_phys_line(phys_map, idx)}", f"forbidden call `{bad}` in freestanding {fpath.name}")
        elif fpath.name not in GC_EXEMPT_FILES:
            for idx, line in enumerate(code_lines, 1):
                plin = _phys_line(phys_map, idx)
                for tok in GC_FLAG_TOKENS:
                    if re.search(rf"\b{tok}\b", line):
                        report.err("LG-008", f"{rel}:{plin}", f"GC internal flag `{tok}` referenced outside GC core/host")
                if remset_acc_re.search(line) and not remset_free_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct `->remset` access outside keel_gc.c / keel_gc_core.c")
        elif fpath.name in ("keel_gc.c", "keel_rt_internal.h"):
            for idx, line in enumerate(code_lines, 1):
                plin = _phys_line(phys_map, idx)
                if remset_write_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct `->remset[i] =` write bypasses keel_gc_core_write_barrier")
                if flag_mut_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct KEEL_GC_MARKED/FORWARDED mutation bypasses keel_gc_core_*")


# ---- Guard 9: LG-009 Bidirectional runtime_snapshot + MANIFEST.sha256 sync ----

def check_snapshot_manifest_sync(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    seeds_dir = repo / "bootstrap" / "seeds"
    snap_dir = seeds_dir / "runtime_snapshot"
    prov_path = seeds_dir / "provenance.json"
    man_path = seeds_dir / "MANIFEST.sha256"
    if not (rt_dir.is_dir() and snap_dir.is_dir() and prov_path.is_file() and man_path.is_file()):
        return
    report.checks += 1

    live_files = sorted(
        p.name for p in rt_dir.iterdir()
        if p.is_file() and re.fullmatch(r"(?:keel_\w+\.[ch]|test_\w+\.c)", p.name)
    )
    snap_files = sorted(p.name for p in snap_dir.iterdir() if p.is_file())
    try:
        prov = json.loads(_read_text_strict(prov_path))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        report.err("LG-009", "bootstrap/seeds/provenance.json", f"invalid provenance.json: {exc}")
        return
    prov_files = sorted(prov.get("runtime_snapshot_files", []))

    if live_files != snap_files:
        only_live = sorted(set(live_files) - set(snap_files))
        only_snap = sorted(set(snap_files) - set(live_files))
        report.err(
            "LG-009",
            "bootstrap/seeds/runtime_snapshot",
            f"bidirectional file set drift: only_live={only_live}, only_snap={only_snap}",
        )
    if prov_files != snap_files:
        report.err("LG-009", "bootstrap/seeds/provenance.json", "runtime_snapshot_files drift vs snapshot dir")

    for name in sorted(set(live_files) & set(snap_files)):
        live_b = (rt_dir / name).read_bytes().replace(b"\r\n", b"\n")
        snap_b = (snap_dir / name).read_bytes().replace(b"\r\n", b"\n")
        report.checks += 1
        if live_b != snap_b:
            report.err("LG-009", f"bootstrap/seeds/runtime_snapshot/{name}", "byte drift vs runtime/native/")

    manifest_entries: Dict[str, str] = {}
    try:
        man_text = _read_text_strict(man_path)
    except UnicodeDecodeError as exc:
        report.err("LG-009", "bootstrap/seeds/MANIFEST.sha256", f"invalid UTF-8: {exc}")
        return
    for line in man_text.splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            report.err("LG-009", "bootstrap/seeds/MANIFEST.sha256", f"malformed line: {line!r}")
            continue
        manifest_entries[parts[1].strip()] = parts[0].strip()

    for rel in ["provenance.json", *[f"runtime_snapshot/{n}" for n in snap_files]]:
        want = manifest_entries.get(rel)
        target = seeds_dir / rel
        if want is None:
            report.err("LG-009", f"bootstrap/seeds/{rel}", "missing from MANIFEST.sha256")
            continue
        got = hashlib.sha256(target.read_bytes()).hexdigest()
        report.checks += 1
        if got != want:
            report.err("LG-009", f"bootstrap/seeds/{rel}", f"MANIFEST.sha256 mismatch: {got} != {want}")


# ---- Guard 10: LG-010 Red-line provenance & TCB file presence ----

def check_redline_tcb_surface(repo: pathlib.Path, report: GuardReport) -> None:
    prov_path = repo / "bootstrap" / "seeds" / "provenance.json"
    if not prov_path.is_file():
        return
    try:
        prov = json.loads(_read_text_strict(prov_path))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        report.err("LG-010", "bootstrap/seeds/provenance.json", f"invalid JSON: {exc}")
        return
    report.checks += 1
    if prov.get("abi_version") != 2:
        report.err("LG-010", "bootstrap/seeds/provenance.json", f"abi_version={prov.get('abi_version')} != 2")
    for rel in ("runtime/native/keel_rt.h", "runtime/native/keel_gc_core.h", "runtime/native/keel_gc_core.c",
                "runtime/native/keel_cabi_check.h", "runtime/native/keel_cabi_check.c"):
        report.checks += 1
        if not (repo / rel).is_file():
            report.err("LG-010", rel, "missing frozen TCB/ABI file")


# ---- Guard 11: LG-011 Compiler Bool-parameter transposition / reuse-vs-tbaa mismatch ----

def _collect_bool_fn_sigs(compiler_dir: pathlib.Path) -> Dict[Tuple[str, int], List[Tuple[str, bool]]]:
    """Collect fn signatures keyed by (name, arity); drop ambiguous same-arity collisions."""
    sigs: Dict[Tuple[str, int], List[Tuple[str, bool]]] = {}
    def_re = re.compile(r"\b(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*\(")
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        txt = _read_text(fpath)
        for m in def_re.finditer(txt):
            open_idx = txt.find("(", m.end() - 1)
            if open_idx < 0:
                continue
            close_idx = _find_balanced_paren_end(txt, open_idx)
            if close_idx < 0:
                continue
            raw_params = _split_balanced_args(txt[open_idx + 1:close_idx])
            parsed: List[Tuple[str, bool]] = []
            for p in raw_params:
                if ":" not in p:
                    continue
                pname, ptype = p.split(":", 1)
                parsed.append((pname.strip(), ptype.strip() == "Bool"))
            if len(parsed) >= 2 and any(is_b for _, is_b in parsed):
                key = (m.group(1), len(parsed))
                if key not in sigs:
                    sigs[key] = parsed
                else:
                    sigs[key] = []
    return {k: v for k, v in sigs.items() if v}


def _ident_tail(expr: str) -> str:
    m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)$", expr.strip())
    return m.group(1) if m else ""


def check_compiler_bool_param_mismatch(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    sigs = _collect_bool_fn_sigs(compiler_dir)
    if not sigs:
        return
    baseline = BASELINES["bool_param_mismatch_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    names = sorted({n for n, _ in sigs})
    call_re = re.compile(r"\b(" + "|".join(re.escape(n) for n in names) + r")\s*\(")
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        txt = _read_text(fpath)
        report.checks += 1
        for m in call_re.finditer(txt):
            prefix = txt[max(0, m.start() - 16):m.start()]
            if re.search(r"\bfn\s+$", prefix):
                continue
            fname = m.group(1)
            open_idx = m.end() - 1
            close_idx = _find_balanced_paren_end(txt, open_idx)
            if close_idx < 0:
                continue
            args = _split_balanced_args(txt[open_idx + 1:close_idx])
            params = sigs.get((fname, len(args)))
            if not params:
                continue
            bool_param_names = {pname for pname, is_b in params if is_b}
            line_no = txt.count("\n", 0, m.start()) + 1
            for (pname, is_b), arg in zip(params, args):
                if not is_b:
                    continue
                tail = _ident_tail(arg)
                if not tail:
                    continue
                mismatch = None
                if "reuse" in tail and "reuse" not in pname:
                    mismatch = f"`{arg}` passed to `{pname}: Bool`"
                elif "tbaa" in tail and "tbaa" not in pname and "opt" not in pname:
                    mismatch = f"`{arg}` passed to `{pname}: Bool`"
                elif tail in bool_param_names and tail != pname:
                    mismatch = f"`{arg}` matches sibling param `{tail}` instead of `{pname}`"
                if mismatch:
                    fp = f"{rel}:{fname}:{pname}:{tail}"
                    observed.append((fp, f"{rel}:{line_no}", f"Bool arg mismatch in {fname}(...): {mismatch}"))
    _check_multiset_ratchet(report, "LG-011", observed, baseline)


# ---- Guard 12: LG-012 Compiler LLVM IR safety (inbounds, wasm32 align, noreturn, lg.pass) ----

def check_llvm_ir_safety(repo: pathlib.Path, report: GuardReport) -> None:
    llvm_dir = repo / "compiler" / "llvm"
    if not llvm_dir.is_dir():
        return
    # Exclude LLVM identifier prefixes (%getelementptr, @getelementptr)
    gep_re = re.compile(r"(?<![%@A-Za-z0-9_])getelementptr\b(?!\s+inbounds\b)")
    ptr_align8_re = re.compile(r"\b(?:load|store)\s+(?:atomic\s+|volatile\s+)*ptr\b[^,\n]*,[^\n]*\balign\s+8\b")
    lg_self_re = re.compile(r"br\s+i1\s+%lg\.pass\b[^\n]*label\s+%ubb_")
    noreturn_rt_re = re.compile(r"\bdeclare\s+i32\s+@keel_rt_[^\n]*\bnoreturn\b|\bnoreturn\b[^\n]*@keel_rt_")
    for fpath in sorted(llvm_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        txt = _read_text(fpath)
        report.checks += 1
        for start_line, lit in _extract_keel_string_literals(txt):
            for offset, sub in enumerate(lit.split("\n")):
                ln = start_line + offset
                if gep_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"`getelementptr` missing `inbounds`: {sub.strip()[:100]}")
                if ptr_align8_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"hardcoded `align 8` on ptr load/store breaks wasm32: {sub.strip()[:100]}")
                if lg_self_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"LoopGuard fail edge jumps to `%ubb_` self-loop: {sub.strip()[:100]}")
                if noreturn_rt_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"`noreturn` forbidden on status-returning @keel_rt_ helper: {sub.strip()[:100]}")


# ---- Guard 13: LG-013 Compiler powershell.exe cold-start ratchet ----

def _enclosing_keel_fn(lines: Sequence[str], idx1: int) -> str:
    for i in range(idx1 - 1, -1, -1):
        m = re.match(r"^\s*(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b", lines[i])
        if m:
            return m.group(1)
    return "<top>"


def check_compiler_powershell_ratchet(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    baseline = BASELINES["powershell_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        lines = _read_text(fpath).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            if "powershell.exe" in line.lower() and not line.strip().startswith("//"):
                fn = _enclosing_keel_fn(lines, idx)
                observed.append((f"{rel}:{fn}", f"{rel}:{idx}", f"powershell.exe spawn in {fn} (cold-start tax)"))
    _check_multiset_ratchet(report, "LG-013", observed, baseline)


# ---- Guard 14: LG-014 Compiler par.map/par.reduce jobs/threshold guard ----

def check_compiler_par_map_guard(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        lines = _read_text(fpath).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            if line.strip().startswith("//"):
                continue
            if re.search(r"\bpar\.(map|reduce)\s*\(", line):
                ctx = "\n".join(lines[max(0, idx - 18):idx + 2])
                if not re.search(r"\b(?:jobs|workers|lanes)\b", ctx):
                    report.err(
                        "LG-014",
                        f"{rel}:{idx}",
                        "compiler par.map/par.reduce must guard on jobs/workers/lanes and account for 64-lane threshold (M32)",
                    )


# ---- Guard 15: LG-015 WASM host anti-patterns ----

def _collect_wasm_public_exports(entry_mjs: pathlib.Path) -> Set[str]:
    if not entry_mjs.is_file():
        return set()
    txt = _read_text(entry_mjs)
    exported: Set[str] = set()
    for m in re.finditer(r"^\s*export\s+class\s+([A-Za-z_][A-Za-z0-9_]*)\b", txt, re.M):
        exported.add(m.group(1))
    for m in re.finditer(r"\bexport\s*\{([^}]*)\}", txt):
        for item in m.group(1).split(","):
            tok = item.strip()
            if not tok:
                continue
            parts = re.split(r"\s+as\s+", tok)
            for part in parts:
                ident = part.strip()
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ident):
                    exported.add(ident)
    return exported


def check_wasm_host_anti_patterns(repo: pathlib.Path, report: GuardReport) -> None:
    entry_mjs = repo / "runtime" / "keel_wasm_host.mjs"
    mjs_paths: List[pathlib.Path] = []
    if entry_mjs.is_file():
        mjs_paths.append(entry_mjs)
    wasm_host_dir = repo / "runtime" / "wasm_host"
    if wasm_host_dir.is_dir():
        mjs_paths.extend(sorted(p for p in wasm_host_dir.glob("*.mjs") if p.is_file()))
    if not mjs_paths:
        return
    public_exports = _collect_wasm_public_exports(entry_mjs)
    err_base = BASELINES["wasm_error_classes"]
    map_base = BASELINES["wasm_jit_map_fingerprints"]
    obs_errs: List[Tuple[str, str, str]] = []
    obs_maps: List[Tuple[str, str, str]] = []
    for mjs_path in mjs_paths:
        rel = mjs_path.relative_to(repo).as_posix()
        lines = _read_text(mjs_path).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            m_err = re.match(r"^\s*(?:export\s+)?class\s+([A-Za-z_][A-Za-z0-9_]*)\s+extends\s+Error\b", line)
            if m_err:
                cname = m_err.group(1)
                if cname not in public_exports:
                    obs_errs.append((cname, f"{rel}:{idx}", f"non-public `class {cname} extends Error` captures V8 stack on hot paths"))
            m_map = re.search(r"(?<![.\w])(?:params|sargs|vmCode)\s*\.\s*map\s*\([^)]*\)", line)
            if m_map:
                obs_maps.append((f"{rel}:{_norm_ws(m_map.group(0))}", f"{rel}:{idx}", f"`.map(` on JIT metadata (prefer Array.from): {m_map.group(0)}"))
            m_to = re.search(r"\bsetTimeout\s*\([^,]+,\s*(\d+)\s*\)", line)
            if m_to and int(m_to.group(1)) > 2147483647:
                report.err("LG-015", f"{rel}:{idx}", f"setTimeout delay {m_to.group(1)} overflows 32-bit signed int in Node")
    _check_multiset_ratchet(report, "LG-015", obs_errs, err_base)
    _check_multiset_ratchet(report, "LG-015", obs_maps, map_base)


# ---- Guard 16: LG-016 JVM / CLR runtime & MSBuild / .tmp.dll anti-patterns ----

def _scan_java_class_body(lines: Sequence[str], class_name: str) -> List[Tuple[int, str]]:
    out: List[Tuple[int, str]] = []
    in_cls = False
    opened = False
    depth = 0
    for idx, line in enumerate(lines, 1):
        if not in_cls:
            if re.search(rf"\bclass\s+{re.escape(class_name)}\b", line):
                in_cls = True
                if "{" in line:
                    opened = True
                depth += line.count("{") - line.count("}")
                if opened and depth <= 0:
                    in_cls = False
                    opened = False
                    depth = 0
            continue
        out.append((idx, line))
        if "{" in line:
            opened = True
        depth += line.count("{") - line.count("}")
        if opened and depth <= 0:
            in_cls = False
            opened = False
            depth = 0
    return out


def check_jvm_clr_anti_patterns(repo: pathlib.Path, report: GuardReport) -> None:
    jvm_dir = repo / "runtime" / "jvm"
    if jvm_dir.is_dir():
        java_files = sorted(p for p in jvm_dir.glob("*.java") if p.is_file())
        if java_files:
            obs_rem: List[Tuple[str, str, str]] = []
            for java_path in java_files:
                rel = java_path.relative_to(repo).as_posix()
                lines = _read_text(java_path).splitlines()
                report.checks += 1
                for cls_name in ("KTable", "KeelColOps"):
                    for idx, line in _scan_java_class_body(lines, cls_name):
                        for m_rem in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*remove\s*\(", line):
                            open_i = line.find("(", m_rem.end() - 1)
                            close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                            if close_i < 0:
                                continue
                            recv = m_rem.group(1)
                            arg = _norm_ws(line[open_i + 1:close_i])
                            full_call = line[m_rem.start():close_i + 1]
                            if arg != f"{recv}.size()-1":
                                obs_rem.append((_norm_ws(full_call), f"{rel}:{idx}", f"{cls_name} O(n) `{full_call}`"))
            _check_multiset_ratchet(report, "LG-016", obs_rem, BASELINES["jvm_ktable_remove_fingerprints"])

    clr_dir = repo / "runtime" / "clr"
    if clr_dir.is_dir():
        for cs_path in sorted(p for p in clr_dir.glob("*.cs") if p.is_file()):
            rel = cs_path.relative_to(repo).as_posix()
            lines = _read_text(cs_path).splitlines()
            report.checks += 1
            for cls_name in ("Table", "KeyOps", "TableOps", "ColOps"):
                for idx, line in _scan_java_class_body(lines, cls_name):
                    for m_rem in re.finditer(r"\b(ordered|list|items|entries)\s*\.\s*(Remove(?:At)?)\s*\(", line, re.I):
                        open_i = line.find("(", m_rem.end() - 1)
                        close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                        if close_i < 0:
                            continue
                        recv, meth = m_rem.group(1), m_rem.group(2)
                        arg = _norm_ws(line[open_i + 1:close_i])
                        full_call = line[m_rem.start():close_i + 1]
                        if not (meth.lower() == "removeat" and arg == f"{recv}.Count-1"):
                            report.err("LG-016", f"{rel}:{idx}", f"O(n) `{full_call}` inside {cls_name}")

    scan_paths: List[pathlib.Path] = []
    for sub in ("compiler", "scripts", ".github/workflows"):
        d = repo / sub
        if d.is_dir():
            for p in sorted(d.rglob("*")):
                if p.is_file() and p.suffix in (".keel", ".py", ".yml", ".yaml"):
                    if p.name in ("lint_guards.py", "test_lint_guards.py"):
                        continue
                    scan_paths.append(p)
    msbuild_re = re.compile(r'MSBuildSDKsPath\s*[:=]\s*["\']{2}|MSBuildSDKsPath=\s*(?:$|\s)', re.I)
    tmpdll_re = re.compile(r"(?:/out:|/output:)[^\s\"']*\.tmp\.dll\b", re.I)
    report.checks += 1
    for p in scan_paths:
        rel = p.relative_to(repo).as_posix()
        for idx, line in enumerate(_read_text(p).splitlines(), 1):
            if msbuild_re.search(line):
                report.err("LG-016", f"{rel}:{idx}", "clearing MSBuildSDKsPath breaks .NET SDK resolution")
            if tmpdll_re.search(line):
                report.err("LG-016", f"{rel}:{idx}", "compiling CLR assembly to `*.tmp.dll` corrupts manifest assembly identity (M13)")


# ---- Guard 17: LG-017 CI / release / silent skip / .gitattributes hygiene ----

def _parse_yaml_jobs(text: str) -> Dict[str, str]:
    jobs: Dict[str, List[str]] = {}
    in_jobs = False
    cur_job: Optional[str] = None
    for line in text.splitlines():
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs and line and not line[0].isspace() and not line.startswith("#"):
            break
        if not in_jobs:
            continue
        m_job = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", line)
        if m_job:
            cur_job = m_job.group(1)
            jobs[cur_job] = [line]
        elif cur_job is not None:
            jobs[cur_job].append(line)
    return {k: "\n".join(v) for k, v in jobs.items()}


def _walk_own_stmts(fn_node: ast.AST):
    stack = list(getattr(fn_node, "body", ()))
    while stack:
        cur = stack.pop()
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        yield cur
        stack.extend(ast.iter_child_nodes(cur))


_TOOL_NAMES = frozenset({"node", "clang", "clangxx", "z3", "java", "javac", "d8", "dotnet", "ilasm", "csc"})


def _missing_tool_name(test: ast.AST) -> Optional[str]:
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not) and isinstance(test.operand, ast.Name):
        if test.operand.id in _TOOL_NAMES:
            return test.operand.id
    if isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Is):
        if isinstance(test.left, ast.Name) and test.left.id in _TOOL_NAMES:
            if isinstance(test.comparators[0], ast.Constant) and test.comparators[0].value is None:
                return test.left.id
    return None


_CI_NODE_SUITES = frozenset({
    "five_way_differential_parity",
    "cli_pkg_opt_interop_host",
    "differential_corpus",
    "four_backend_opt_differential",
})
_CI_CLANG_SUITES = frozenset({
    "cli_pkg_opt_interop_host",
    "bootstrap_fixed_point",
    "plugins_and_parallel",
    "extern_ffi",
})
_CI_Z3_SUITES = frozenset({
    "keel_unit_and_pkg_tests",
    "cli_pkg_opt_interop_host",
    "four_backend_opt_differential",
})
_CI_JVM_SUITES = frozenset({
    "jvm_backend_and_d8",
    "four_backend_opt_differential",
})
_CI_CLR_SUITES = frozenset({
    "clr_backend",
    "four_backend_opt_differential",
})


def _parse_ci_suite_coverage(body: str) -> Tuple[bool, bool, Set[str]]:
    """Return (has_full_suite, has_only_suite, only_suites) for test_self_hosted.py runs in a job."""
    joined = re.sub(r"[\\`]\r?\n\s*", " ", body)
    has_full = False
    has_only = False
    only_suites: Set[str] = set()
    for raw_line in joined.splitlines():
        s = raw_line.strip()
        if s.startswith("#") or "test_self_hosted.py" not in s:
            continue
        m_only = re.search(r"--only(?:\s+|=)[\"']?([A-Za-z0-9_,-]+)[\"']?", s)
        if m_only:
            has_only = True
            for item in m_only.group(1).split(","):
                tok = item.strip()
                if tok:
                    only_suites.add(tok)
        else:
            has_full = True
    return has_full, has_only, only_suites


def _job_has_require_env(body: str, req: str, allow_expr: bool = False) -> bool:
    if re.search(rf"\b{re.escape(req)}\s*:\s*[\"']?1[\"']?(?:\s*(?:#.*)?$)", body, re.M):
        return True
    if allow_expr and re.search(rf"\b{re.escape(req)}\s*:\s*\$\{{\{{[^\n}}]*[\"']1[\"'][^\n}}]*\}}\}}", body):
        return True
    return False


def check_ci_and_release_hygiene(repo: pathlib.Path, report: GuardReport) -> None:
    ci_path = repo / ".github" / "workflows" / "ci.yml"
    if ci_path.is_file():
        jobs = _parse_yaml_jobs(_read_text(ci_path))
        jvm_base = BASELINES["ci_missing_jvm_require_jobs"]
        report.checks += 1
        for jname, body in sorted(jobs.items()):
            has_full, has_only, only_suites = _parse_ci_suite_coverage(body)
            runs_suite = has_full or has_only
            if runs_suite:
                for req, req_suites in (
                    ("KEEL_REQUIRE_NODE", _CI_NODE_SUITES),
                    ("KEEL_REQUIRE_CLANG", _CI_CLANG_SUITES),
                    ("KEEL_REQUIRE_Z3", _CI_Z3_SUITES),
                ):
                    needed_by_only = bool(only_suites & req_suites)
                    if has_full or needed_by_only:
                        allow_expr = has_full and has_only and not needed_by_only
                        if not _job_has_require_env(body, req, allow_expr=allow_expr):
                            report.err("LG-017", f".github/workflows/ci.yml:{jname}", f"missing `{req}: \"1\"` on job running test_self_hosted.py")
            if (has_full or bool(only_suites & _CI_JVM_SUITES)) and ("setup-java" in body or "openjdk" in body or "temurin" in body):
                allow_jvm_expr = has_full and has_only and not bool(only_suites & _CI_JVM_SUITES)
                if not _job_has_require_env(body, "KEEL_REQUIRE_JVM", allow_expr=allow_jvm_expr):
                    if jname in jvm_base:
                        report.warn("LG-017", f".github/workflows/ci.yml:{jname}", "[baseline] installs JDK 21 without KEEL_REQUIRE_JVM: \"1\"")
                    else:
                        report.err("LG-017", f".github/workflows/ci.yml:{jname}", "installs JDK without KEEL_REQUIRE_JVM: \"1\"")
            if (has_full or bool(only_suites & _CI_CLR_SUITES)) and re.search(r"\bdotnet\b|\bilasm\b", body):
                allow_clr_expr = has_full and has_only and not bool(only_suites & _CI_CLR_SUITES)
                if not _job_has_require_env(body, "KEEL_REQUIRE_CLR", allow_expr=allow_clr_expr):
                    report.err("LG-017", f".github/workflows/ci.yml:{jname}", "installs CLR toolchain without KEEL_REQUIRE_CLR: \"1\"")

    rel_path = repo / ".github" / "workflows" / "release.yml"
    if rel_path.is_file():
        rtxt = _read_text(rel_path)
        report.checks += 1
        if "export_corpus.py" not in rtxt:
            if BASELINES["release_missing_corpus_verify"]:
                report.warn("LG-017", ".github/workflows/release.yml", "[baseline] release packaging omits export_corpus.py --verify")
            else:
                report.err("LG-017", ".github/workflows/release.yml", "release packaging omits export_corpus.py --verify")

    # Reject any --jobs N where int(N) > 1 (catches --jobs 10, --jobs 16, etc.).
    for p in [*(repo / ".github" / "workflows").glob("*.yml"), repo / "proofs" / "Makefile"]:
        if not p.is_file():
            continue
        rel = p.relative_to(repo).as_posix()
        report.checks += 1
        for idx, line in enumerate(_read_text(p).splitlines(), 1):
            for mj in re.finditer(r"--jobs(?:\s+|=)(\d+)\b", line):
                if int(mj.group(1)) > 1:
                    report.err("LG-017", f"{rel}:{idx}", f"hardcoded `--jobs {mj.group(1)}` (>1); use host_jobs.py")

    tsh_path = repo / "scripts" / "test_self_hosted.py"
    if tsh_path.is_file():
        src = _read_text(tsh_path)
        tree = ast.parse(src, str(tsh_path))
        observed_skips: List[Tuple[str, str, str]] = []
        report.checks += 1
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef):
                for sub in _walk_own_stmts(node):
                    if isinstance(sub, ast.If):
                        tname = _missing_tool_name(sub.test)
                        if tname:
                            seg = ast.get_source_segment(src, sub) or ""
                            if "return 0" in seg and "KEEL_REQUIRE_" not in seg and "[SKIP]" not in seg:
                                observed_skips.append((
                                    f"{node.name}:{tname}",
                                    f"scripts/test_self_hosted.py:{sub.lineno}",
                                    f"silent `return 0` when `{tname}` missing without KEEL_REQUIRE_*/[SKIP] in {node.name}",
                                ))
        _check_multiset_ratchet(report, "LG-017", observed_skips, BASELINES["silent_skip_fingerprints"])

    ga_path = repo / ".gitattributes"
    if ga_path.is_file():
        ga_txt = _read_text(ga_path)
        report.checks += 1
        for pat in REQUIRED_GITATTR_PATTERNS:
            if not re.search(rf"^{re.escape(pat)}\s+text\s+eol=lf\b", ga_txt, re.M):
                report.err("LG-017", ".gitattributes", f"missing required LF rule: `{pat} text eol=lf`")
        missing_rec = [
            pat for pat in RECOMMENDED_GITATTR_PATTERNS
            if not re.search(rf"^{re.escape(pat)}\s+text\s+eol=lf\b", ga_txt, re.M)
        ]
        if missing_rec:
            report.warn("LG-017", ".gitattributes", f"[advisory] consider adding `text eol=lf` for {missing_rec}")


# ---- Guard 18: LG-018 Python subprocess timeout & UTF-8 encoding safety (M37, M75) ----

def _cmd_head_name(call: ast.Call) -> str:
    if not call.args:
        return "<unknown>"
    arg0 = call.args[0]
    if isinstance(arg0, (ast.List, ast.Tuple)) and arg0.elts:
        return ast.unparse(arg0.elts[0]) if hasattr(ast, "unparse") else "<cmd>"
    if isinstance(arg0, ast.BinOp) and isinstance(arg0.left, ast.Name):
        return arg0.left.id
    return ast.unparse(arg0) if hasattr(ast, "unparse") else "<cmd>"


def _is_none_kw(node: Optional[ast.AST]) -> bool:
    return node is None or (isinstance(node, ast.Constant) and node.value is None)


def check_python_subprocess_safety(repo: pathlib.Path, report: GuardReport) -> None:
    to_base = BASELINES["subprocess_no_timeout_fingerprints"]
    enc_base = BASELINES["subprocess_no_encoding_fingerprints"]
    obs_to: List[Tuple[str, str, str]] = []
    obs_enc: List[Tuple[str, str, str]] = []
    for folder in ("scripts", "bootstrap"):
        d = repo / folder
        if not d.is_dir():
            continue
        for p in sorted(d.glob("*.py")):
            if p.name in ("lint_guards.py", "test_lint_guards.py"):
                continue
            rel = p.relative_to(repo).as_posix()
            tree = ast.parse(_read_text(p), str(p))
            report.checks += 1
            fn_map: Dict[int, str] = {}
            for n in ast.walk(tree):
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for sub in _walk_own_stmts(n):
                        fn_map[id(sub)] = n.name
            for node in ast.walk(tree):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "subprocess":
                        kw = {k.arg: k.value for k in node.keywords if k.arg}
                        fn_name = fn_map.get(id(node), "<module>")
                        cmd_h = _cmd_head_name(node).strip("\"'").split("/")[-1]
                        fp = f"{rel}:{fn_name}:{cmd_h}"
                        if node.func.attr == "run" and _is_none_kw(kw.get("timeout")):
                            obs_to.append((fp, f"{rel}:{node.lineno}", f"subprocess.run missing non-None timeout= ({fp})"))
                        if node.func.attr in ("run", "check_output", "Popen"):
                            is_text = any(
                                isinstance(kw.get(k), ast.Constant) and kw[k].value is True
                                for k in ("text", "universal_newlines")
                            )
                            if is_text and _is_none_kw(kw.get("encoding")):
                                obs_enc.append((fp, f"{rel}:{node.lineno}", f"subprocess text=True missing non-None encoding= ({fp})"))
    _check_multiset_ratchet(report, "LG-018", obs_to, to_base)
    _check_multiset_ratchet(report, "LG-018", obs_enc, enc_base)


# ---- Guard 19: LG-019 Optional keel-benchmarks cross-platform lint ----

def _ast_is_status_ok_and_not_parity(node: ast.AST) -> bool:
    if not isinstance(node, ast.BoolOp) or not isinstance(node.op, ast.And):
        return False
    has_ok = False
    has_not_parity = False
    for val in node.values:
        if isinstance(val, ast.Compare) and len(val.ops) == 1 and isinstance(val.ops[0], ast.Eq):
            s = ast.unparse(val)
            if "status" in s and ("'OK'" in s or '"OK"' in s):
                has_ok = True
        if isinstance(val, ast.UnaryOp) and isinstance(val.op, ast.Not):
            if "parity_ok" in ast.unparse(val.operand):
                has_not_parity = True
    return has_ok and has_not_parity


def check_benchmarks(bench_dir: pathlib.Path, report: GuardReport) -> None:
    if not bench_dir.is_dir():
        return
    rb_path = bench_dir / "run_bench.py"
    if rb_path.is_file():
        lines = _read_text(rb_path).splitlines()
        report.checks += 1
        cur_def = ""
        for idx, line in enumerate(lines, 1):
            m_def = re.match(r"^\s*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", line)
            if m_def:
                cur_def = m_def.group(1)
            elif line and not line[0].isspace() and not line.startswith("#"):
                cur_def = ""
            if cur_def == "_ensure_linux_rss_helper" or "measure_rss" in line:
                continue
            ctx = "\n".join(lines[max(0, idx - 3):idx + 3])
            if re.search(r'"(?:-O[23]|-optc-O[23])"', line) and "-ffp-contract=off" not in line:
                if "-ffp-contract=off" not in ctx and re.search(r"clang|-ccopt|-optc", ctx):
                    report.err(
                        "LG-019",
                        f"run_bench.py:{idx}",
                        f"C/stub -O2/-O3 compile command missing `-ffp-contract=off`: {line.strip()[:100]}",
                    )

    for gp in sorted(bench_dir.glob("generate*.py")):
        txt = _read_text(gp)
        report.checks += 1
        # AST check catches redundant parens and reordered operands in Python expressions.
        try:
            tree = ast.parse(txt, str(gp))
            for node in ast.walk(tree):
                if _ast_is_status_ok_and_not_parity(node):
                    report.err(
                        "LG-019",
                        f"{gp.name}:{getattr(node, 'lineno', 1)}",
                        "mismatch counter checks `status == 'OK' and not parity_ok` (always 0 because status becomes CHECKSUM_MISMATCH)",
                    )
        except SyntaxError:
            pass
        # Also scan embedded JS/HTML string lines (Python `==` is handled by AST above).
        lines = txt.splitlines()
        for idx, line in enumerate(lines, 1):
            if re.search(r'status["\']?\]?\s*===\s*["\']OK["\']', line) and "parity_ok" in "\n".join(lines[idx - 1:idx + 4]):
                report.err(
                    "LG-019",
                    f"{gp.name}:{idx}",
                    "mismatch counter checks `status === 'OK'` with `parity_ok` (always 0 because status becomes CHECKSUM_MISMATCH)",
                )
            if re.search(r'"arm64 FMA"', line) and ("OCaml" in line or "darwin" in line):
                report.err(
                    "LG-019",
                    f"{gp.name}:{idx}",
                    "hardcoded OS/toolchain FMA checksum bypass hides real drift",
                )
            if "expected_checksum is None" in line and "trust" in line.lower():
                report.err("LG-019", f"{gp.name}:{idx}", "first-target checksum fallback forbidden")


# ---- Guard 20: LG-020 Native concurrency runtime invariants ----

def check_concurrency_runtime_invariants(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # 1. Atomic[Int|Bool] must allocate in old-gen and access payload only via keel_atomic_*.
    young_atom_re = re.compile(r"\bkeel_gc_alloc_young\s*\([^;]*\bKEEL_OBJ_ATOMIC\b")
    atom_ptr_decl_re = re.compile(r"\bKeelObjAtomic\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\b")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        if fpath.name.startswith("test_"):
            continue
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        atom_vars: Set[str] = set()
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if young_atom_re.search(line):
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "KEEL_OBJ_ATOMIC must be allocated via keel_gc_alloc_old (not keel_gc_alloc_young)",
                )
            for m_decl in atom_ptr_decl_re.finditer(line):
                atom_vars.add(m_decl.group(1))
            if fpath.name == "keel_rt_internal.h":
                continue
            if re.search(r"\(\s*KeelObjAtomic\s*\*\s*\)[^;\n]*->\s*val\b", line):
                report.err("LG-020", f"{rel}:{plin}", "KeelObjAtomic must not access removed `.val` field")
            if re.search(r"\(\s*KeelObjAtomic\s*\*\s*\)[^;\n]*->\s*payload\b", line) and "keel_atomic_" not in line:
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "KeelObjAtomic payload must be accessed via SeqCst keel_atomic_* helper",
                )
            for var in atom_vars:
                if re.search(rf"\b{re.escape(var)}\s*->\s*val\b", line):
                    report.err("LG-020", f"{rel}:{plin}", f"`{var}->val` forbidden on KeelObjAtomic")
                for m_p in re.finditer(rf"\b{re.escape(var)}\s*->\s*payload\b", line):
                    prefix = line[:m_p.start()]
                    if not re.search(r"\bkeel_atomic_(?:load|store|cas)_i64\s*\([^)]*&\s*$", prefix):
                        report.err(
                            "LG-020",
                            f"{rel}:{plin}",
                            f"`{var}->payload` must only be accessed via keel_atomic_{{load,store,cas}}_i64",
                        )

    # 1b. Atomic helpers in keel_rt_internal.h must fail with #error (no plain non-atomic fallback).
    hdr_path = rt_dir / "keel_rt_internal.h"
    if hdr_path.is_file():
        rel = hdr_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(hdr_path), strip_strings=False)
        code_lines = code.splitlines()
        report.checks += 1
        for helper in (
            "keel_atomic_load_i64",
            "keel_atomic_store_i64",
            "keel_atomic_cas_i64",
            "keel_atomic_load_u64",
            "keel_atomic_store_u64",
            "keel_atomic_fetch_add_u64",
            "keel_atomic_cas_u64",
            "keel_atomic_load_ptr",
            "keel_atomic_store_ptr",
        ):
            m_h = re.search(rf"\b{helper}\s*\(", code)
            if not m_h:
                report.err("LG-020", rel, f"keel_rt_internal.h missing `{helper}` helper")
                continue
            h_ln = code.count("\n", 0, m_h.start())
            _, hs, he = _enclosing_c_func_bounds(code_lines, h_ln)
            body = "\n".join(code_lines[hs:he])
            if "#error" not in body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, h_ln + 1)}",
                    f"`{helper}` must use #error in unsupported compiler branch (no non-atomic fallback)",
                )

    # 2. Mutex owner identity must use unique owner_rt (never worker_id), Channel ring must use %,
    #    and step_cont_async_scope must read unjoined failures via scope_child_unjoined_failure (proxy-safe).
    sched_path = rt_dir / "keel_sched.c"
    if sched_path.is_file():
        rel = sched_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(sched_path), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if re.search(r"->\s*owner_id\b", line):
                report.err("LG-020", f"{rel}:{plin}", "KeelObjMutex must use unique `owner_rt`, not `owner_id`")
            if re.search(r"\bowner_rt\b", line) and re.search(r"\bworker_id\b", line):
                report.err("LG-020", f"{rel}:{plin}", "Mutex `owner_rt` must not derive from `worker_id`")
            if re.search(r"&\s*\(\s*(?:buf\s*->\s*)?cap\s*-\s*1\s*\)", line):
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "Channel ring-buffer wraparound must use `% cap` (not `& (cap - 1)`)",
                )
        m_sc = re.search(r"\bstatic\s+int32_t\s+step_cont_async_scope\s*\(", code)
        if m_sc:
            sc_ln = code.count("\n", 0, m_sc.start())
            _, sc_s, sc_e = _enclosing_c_func_bounds(code_lines, sc_ln)
            sc_body = "\n".join(code_lines[sc_s:sc_e])
            if "scope_child_unjoined_failure" not in sc_body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, sc_ln + 1)}",
                    "step_cont_async_scope must read unjoined failures via `scope_child_unjoined_failure`",
                )
            for m_of in re.finditer(r"(?:->|\.)\s*outcome_failure\b", sc_body):
                off_ln = sc_s + sc_body.count("\n", 0, m_of.start()) + 1
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, off_ln)}",
                    "step_cont_async_scope must use proxy-safe `scope_child_unjoined_failure`, not raw `outcome_failure`",
                )

    # 2b. Dedicated I/O reactor invariants (Gamma Phase 3):
    #     - No realloc on slot table (must use paged slots to prevent cross-thread UAF).
    #     - No uninterruptible Sleep()/win_sleep_hires_ms calls (must wait on wakeable reactor bell).
    reactor_path = rt_dir / "keel_reactor.c"
    if reactor_path.is_file():
        rel = reactor_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(reactor_path), strip_strings=True)
        report.checks += 1
        # Check arg 1 of realloc(...) and assignment destination `slots = ... realloc(...)` across newlines.
        for m_re in re.finditer(
            r"\brealloc\s*\(\s*[^,;]*\bslots\b|\bslots\s*=\s*(?:\([^;]*\)\s*)?realloc\s*\(",
            code,
        ):
            ln = code.count("\n", 0, m_re.start()) + 1
            report.err(
                "LG-020",
                f"{rel}:{_phys_line(phys_map, ln)}",
                "keel_reactor.c must use paged slot table (never realloc slots)",
            )
        # Catch calls to Sleep(...) / win_sleep_hires_ms(...) across whitespace or parenthesized callables,
        # without false-positiving on function declarations/definitions (`void Sleep(...)`).
        for m_sl in re.finditer(r"(?:\(\s*)?\b(?:win_sleep_hires_ms|Sleep)\b(?:\s*\))?\s*\(", code):
            line_start = code.rfind("\n", 0, m_sl.start()) + 1
            prefix = code[line_start:m_sl.start()].strip()
            if re.match(r"^(?:static\s+|extern\s+|inline\s+)*(?:void|int|DWORD|uint\w*|int\w*)\s*\*?$", prefix):
                continue
            ln = code.count("\n", 0, m_sl.start()) + 1
            report.err(
                "LG-020",
                f"{rel}:{_phys_line(phys_map, ln)}",
                "keel_reactor.c must not call uninterruptible Sleep/win_sleep_hires_ms (use wakeable reactor wait)",
            )

    # 3. par.map stack-frame unwind must go through par_cleanup_stack_frame (unlocks mutex + frees guards).
    par_path = rt_dir / "keel_par.c"
    if par_path.is_file():
        rel = par_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(par_path), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        m_fn = re.search(r"\bstatic\s+void\s+par_cleanup_stack_frame\s*\(", code)
        if not m_fn:
            report.err("LG-020", rel, "keel_par.c missing `par_cleanup_stack_frame` helper")
        else:
            fn_ln = code.count("\n", 0, m_fn.start())
            _, fn_s, fn_e = _enclosing_c_func_bounds(code_lines, fn_ln)
            body = "\n".join(code_lines[fn_s:fn_e])
            if "keel_mutex_unlock_abandoned" not in body or "keel_frame_free_guards" not in body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, fn_ln + 1)}",
                    "par_cleanup_stack_frame must call keel_mutex_unlock_abandoned and keel_frame_free_guards",
                )
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if re.search(r"\bpushed\s*->\s*parent\b", line):
                fn_name, _, _ = _enclosing_c_func_bounds(code_lines, idx - 1)
                if fn_name != "par_cleanup_stack_frame":
                    report.err(
                        "LG-020",
                        f"{rel}:{plin}",
                        f"stack-frame unwind loop in `{fn_name}` bypasses `par_cleanup_stack_frame`",
                    )


    # 4. concrete_data in ir_validate_types.keel must reject syntactic TVars (matches FV-4 ty_has_var).
    ivt_path = repo / "compiler" / "ir" / "ir_validate_types.keel"
    if ivt_path.is_file():
        rel = ivt_path.relative_to(repo).as_posix()
        ivt_text = _read_text(ivt_path)
        report.checks += 1
        m_cd = re.search(r"\bpub\s+fn\s+concrete_data\b[\s\S]{0,200}", ivt_text)
        if not m_cd or "r.vars(t).len == 0" not in m_cd.group(0):
            report.err(
                "LG-020",
                rel,
                "concrete_data must check `r.vars(t).len == 0` to match FV-4 concrete_data_ty",
            )


# ---- Orchestrator ----

def run_all_guards(repo_path: str | pathlib.Path, benchmarks_path: Optional[str | pathlib.Path] = None) -> GuardReport:
    repo = pathlib.Path(repo_path).resolve()
    report = GuardReport()
    check_arch_budget(repo, report)
    check_inv003_and_monoliths(repo, report)
    check_c11_msvc_portability(repo, report)
    check_gc_ptr_sub(repo, report)
    check_safe_strto_and_atoi(repo, report)
    check_wait_and_local_static(repo, report)
    check_runtime_thread_boundary(repo, report)
    check_gc_core_bypass(repo, report)
    check_snapshot_manifest_sync(repo, report)
    check_redline_tcb_surface(repo, report)
    check_compiler_bool_param_mismatch(repo, report)
    check_llvm_ir_safety(repo, report)
    check_compiler_powershell_ratchet(repo, report)
    check_compiler_par_map_guard(repo, report)
    check_wasm_host_anti_patterns(repo, report)
    check_jvm_clr_anti_patterns(repo, report)
    check_ci_and_release_hygiene(repo, report)
    check_python_subprocess_safety(repo, report)
    check_concurrency_runtime_invariants(repo, report)
    if benchmarks_path is not None:
        check_benchmarks(pathlib.Path(benchmarks_path).resolve(), report)
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Keel Wave 7.5 static lint & invariant guards")
    ap.add_argument("--repo", default=str(pathlib.Path(__file__).resolve().parents[1]), help="Path to keel repo root")
    ap.add_argument("--benchmarks", default=None, help="Optional path to keel-benchmarks repo root")
    ap.add_argument("--strict-warnings", action="store_true", help="Exit non-zero on WARN findings too")
    ap.add_argument("--json", action="store_true", help="Emit JSON report")
    args = ap.parse_args(argv)

    report = run_all_guards(args.repo, benchmarks_path=args.benchmarks)
    if args.json:
        print(json.dumps({
            "checks": report.checks,
            "error_count": len(report.errors),
            "warning_count": len(report.warnings),
            "findings": [asdict(f) for f in report.findings],
        }, indent=2))
    else:
        for f in report.findings:
            print(f"[{f.severity}] {f.rule} {f.location}: {f.message}", file=sys.stderr if f.severity == "ERROR" else sys.stdout)
        print(f"lint_guards: {report.checks} checks, {len(report.errors)} errors, {len(report.warnings)} advisory warnings")

    if report.errors:
        return 1
    if args.strict_warnings and report.warnings:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
