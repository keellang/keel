from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

from . import ctx
from .ctx import (
    ALLOWED_PRIVATE_KEEL_RT,
    COMPILER_LAYER_ALLOWLIST,
    EXE_EXT,
    FROZEN_KEEL_RT_H_BLAKE256,
    GC_CORE_SYMBOLS,
    IS_WIN,
    LINK_LIBS,
    OBJ_EXT,
    REPO,
    RETIRED_V02_TOKENS,
    THREAD_LIBS,
    file_uri,
    make_env,
    parallel_call,
    run_cmd,
    run_with_permits,
    toml_escape_path,
    write_file,
)

# ---- 1. Lint & Invariant Guards (OCaml-free replacement for test_lint) ----

def _is_ident_start(c):
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_"


def _is_ident_char(c):
    return _is_ident_start(c) or ("0" <= c <= "9")


def _contains_retired_token(text, tok):
    n, m = len(text), len(tok)
    ws = " \t\r\n"

    def matches(i, j):
        while j < m:
            if i >= n:
                return False
            if tok[j] == " ":
                if text[i] not in ws:
                    return False
                while i < n and text[i] in ws:
                    i += 1
                j += 1
            else:
                if text[i] != tok[j]:
                    return False
                i += 1
                j += 1
        return i == n or not (_is_ident_char(tok[-1]) and _is_ident_char(text[i]))

    for i in range(0, n - m + 1):
        if (i == 0 or not (_is_ident_char(tok[0]) and _is_ident_char(text[i - 1]))) and matches(i, 0):
            return True
    return False


def _scan_compiler_imports(rel, allowed, text):
    """Lexical import-module scanner matching test/test_lint.ml:171-250."""
    n = len(text)
    ws = " \t\r\n"
    checks = 0

    def skip_comment(i):
        depth = 1
        while i < n and depth > 0:
            if i + 1 < n and text[i] == "/" and text[i + 1] == "*":
                depth += 1
                i += 2
            elif i + 1 < n and text[i] == "*" and text[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                i += 1
        return i

    def skip_plain_quoted(i):
        while i < n:
            if text[i] == '"':
                return i + 1
            i += 2 if text[i] == "\\" else 1
        return n

    def skip_raw(hashes, i):
        while i < n:
            if text[i] == '"':
                j = i + 1
                while j < n and text[j] == "#":
                    j += 1
                if j - i - 1 >= hashes:
                    return i + 1 + hashes
            i += 1
        return n

    def next_token(i):
        while i < n:
            c = text[i]
            if c in ws:
                i += 1
                continue
            if c == "/" and i + 1 < n and text[i + 1] == "/":
                nl = text.find("\n", i + 2)
                i = n if nl == -1 else nl + 1
                continue
            if c == "/" and i + 1 < n and text[i + 1] == "*":
                i = skip_comment(i + 2)
                continue
            if c == "b" and i + 1 < n and text[i + 1] == '"':
                return ("literal", skip_plain_quoted(i + 2))
            if c in ('"', "'"):
                return ("literal", skip_quoted(c, i + 1))
            if c == "r":
                j = i + 1
                while j < n and text[j] == "#":
                    j += 1
                if j < n and text[j] == '"':
                    return ("literal", skip_raw(j - i - 1, j + 1))
            if _is_ident_start(c):
                j = i + 1
                while j < n and _is_ident_char(text[j]):
                    j += 1
                return (text[i:j], j)
            return (c, i + 1)
        return ("", n)

    def check_import_after(j):
        nonlocal checks
        kind, k = next_token(j)
        if kind == "module":
            layer, l = next_token(k)
            dot, m = next_token(l)
            name, _ = next_token(m)
            line_no = text.count("\n", 0, j) + 1
            assert layer in allowed and dot == "." and name and _is_ident_start(name[0]), (
                f"INV-002 layer violation: {rel}:{line_no} imports {layer}.{name}"
            )
            checks += 1
        return k

    def skip_interp(i):
        depth = 1
        while i < n and depth > 0:
            tok, j = next_token(i)
            if tok == "":
                return j
            if tok == "{":
                depth += 1
                i = j
            elif tok == "}":
                depth -= 1
                i = j
            elif tok == "import":
                i = check_import_after(j)
            else:
                i = j
        return i

    def skip_quoted(quote, i):
        while i < n:
            c = text[i]
            if c == quote:
                return i + 1
            if c == "\\":
                i += 2
            elif quote == '"' and c == "$" and i + 1 < n and text[i + 1] == "{":
                i = skip_interp(i + 2)
            else:
                i += 1
        return n

    i = 0
    while i < n:
        tok, j = next_token(i)
        if tok == "":
            break
        if tok == "import":
            i = check_import_after(j)
        else:
            i = j
    return checks


def suite_lint():
    checks = 0
    compiler_dir = os.path.join(REPO, "compiler")
    keel_files = []
    for root, _, files in os.walk(compiler_dir):
        for fname in sorted(files):
            if fname.endswith(".keel"):
                keel_files.append(os.path.join(root, fname))
    assert len(keel_files) >= 100, f"expected >= 100 compiler .keel files, found {len(keel_files)}"
    checks += 1

    # Retired v0.2 tokens absent from docs/spec.md
    spec_text = open(os.path.join(REPO, "docs/spec.md"), "r", encoding="utf-8").read()
    for tok in RETIRED_V02_TOKENS:
        assert tok not in spec_text, f"retired v0.2 token {tok!r} found in docs/spec.md"
        checks += 1

    # INV-002: reject unknown top-level directories under compiler/
    for entry in sorted(os.listdir(compiler_dir)):
        full = os.path.join(compiler_dir, entry)
        if os.path.isdir(full):
            assert entry in COMPILER_LAYER_ALLOWLIST, (
                f"INV-002 unknown compiler/ directory: compiler/{entry} "
                f"(allowed: {sorted(COMPILER_LAYER_ALLOWLIST)})"
            )
            checks += 1

    for fpath in sorted(keel_files):
        rel = os.path.relpath(fpath, compiler_dir).replace("\\", "/")
        src = open(fpath, "r", encoding="utf-8").read()
        lines = src.splitlines()
        # INV-003: <= 2500 LOC
        assert len(lines) <= 2500, f"INV-003 LOC ceiling exceeded: {rel} ({len(lines)} > 2500)"
        checks += 1
        # Retired v0.2 tokens absent from compiler sources
        for tok in RETIRED_V02_TOKENS:
            assert not _contains_retired_token(src, tok), f"retired v0.2 token {tok!r} in compiler/{rel}"
            checks += 1
        parts = rel.split("/")
        if len(parts) >= 2:
            assert parts[0] in COMPILER_LAYER_ALLOWLIST, (
                f"INV-002 unknown compiler layer for compiler/{rel}: {parts[0]!r}"
            )
            checks += _scan_compiler_imports(rel, COMPILER_LAYER_ALLOWLIST[parts[0]], src)
        # INV-007 / INV-014 / INV-052: Verified sealing is enforced at compile time
        # by Axis 4 `pub opaque enum Verified` in compiler/ir/ir_validate.keel.
        if rel == "ir/ir_validate.keel":
            assert re.search(r"^\s*pub\s+opaque\s+enum\s+Verified\b", src, re.MULTILINE), (
                "INV-007/INV-014/INV-052 violation: ir/ir_validate.keel must declare `pub opaque enum Verified`"
            )
            checks += 1

    # Pure compiler/pkg boundary check (INV-025 / INV-026)
    pure_pkg_files = [
        "semver.keel", "manifest.keel", "resolved_graph.keel",
    ]
    for pf in pure_pkg_files:
        p = os.path.join(compiler_dir, "pkg", pf)
        assert os.path.isfile(p), f"missing pure pkg module compiler/pkg/{pf}"
        psrc = open(p, "r", encoding="utf-8").read()
        for bad in ("pkg_host", "io.run", "io.read_file", "io.write_file"):
            assert bad not in psrc, f"pure compiler/pkg/{pf} must not reference {bad}"
            checks += 1

    # Version alignment across spec, README, and self-hosted CLI
    readme_text = open(os.path.join(REPO, "README.md"), "r", encoding="utf-8").read()
    cli_main_text = open(os.path.join(compiler_dir, "cli", "cli_main.keel"), "r", encoding="utf-8").read()
    assert "Keel v1.2" in spec_text, "version_spec mismatch"
    assert "Keel v1.4.0" in readme_text, "version_readme mismatch"
    assert "keelc 1.4.0" in cli_main_text, "version_cli mismatch"
    checks += 3

    # Historical Stage 6 bootstrap assembly freshness
    run_cmd([sys.executable, os.path.join(REPO, "bootstrap/assemble.py"), "--check"])
    checks += 1

    # Wave 7.5 static lint, architecture budget, portability & ratchet guards
    import lint_guards  # noqa: E402
    lg_report = lint_guards.run_all_guards(REPO)
    for wf in lg_report.warnings:
        print(f"[WARN] {wf.rule} {wf.location}: {wf.message}", flush=True)
    if lg_report.errors:
        raise AssertionError(
            "lint_guards failed:\n" + "\n".join(
                f"  [ERROR] {ef.rule} {ef.location}: {ef.message}" for ef in lg_report.errors
            )
        )
    checks += lg_report.checks
    return checks


# ---- 2. Native C Runtime, ABI & GC Smoke Tests (full test_abi_v05 parity) ----

def _iter_c_declarations(text):
    buf = []
    in_comment = False
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if in_comment:
            if "*/" in line:
                in_comment = False
        elif line.startswith("/*"):
            if "*/" not in line:
                in_comment = True
        elif not line or line.startswith("#") or line.startswith("//"):
            continue
        else:
            buf.append(line)
            if line.endswith(";"):
                for stmt in " ".join(buf).split(";"):
                    yield stmt
                buf = []


def _map_c_type(raw):
    s = raw.strip()
    if "*" in s:
        return "ptr"
    if s == "void":
        return "void"
    if s in ("int", "int32_t"):
        return "i32"
    raise AssertionError(f"unmapped C ABI type in keel_rt.h: {s!r}")


def _strip_c_param_name(param):
    s = param.strip()
    if s in ("", "void"):
        return ""
    if "*" in s:
        return "ptr"
    parts = [p for p in s.split() if p]
    if not parts:
        return ""
    if len(parts) == 1:
        return _map_c_type(parts[0])
    return _map_c_type(" ".join(parts[:-1]))


def _parse_c_header_sigs(text):
    sigs = []
    for stmt in _iter_c_declarations(text):
        s = stmt.strip()
        if "keel_rt_" in s and "(" in s and ")" in s:
            lp = s.index("(")
            rp = s.rindex(")")
            head_tokens = s[:lp].strip().split()
            if head_tokens and head_tokens[-1].startswith("keel_rt_"):
                fn_name = head_tokens[-1]
                ret = _map_c_type(" ".join(head_tokens[:-1]))
                params_s = s[lp + 1:rp].strip()
                if params_s in ("", "void"):
                    params = []
                else:
                    params = [t for t in (_strip_c_param_name(p) for p in params_s.split(",")) if t]
                sigs.append((fn_name, ret, params))
    return sorted(sigs)


def _parse_llvm_abi_sigs(text):
    sigs = []
    for m in re.finditer(r'declare\s+([^\s@]+)\s+@(keel_rt_[A-Za-z0-9_]+)\(([^)]*)\)', text):
        ret, fn_name, params_s = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
        params = [p.strip() for p in params_s.split(",") if p.strip()] if params_s else []
        sigs.append((fn_name, ret, params))
    return sorted(sigs)


def _parse_nm_defined_globals(nm_out):
    syms = set()
    for raw in nm_out.splitlines():
        line = raw.strip()
        if not line or line.endswith(":"):
            continue
        parts = line.split()
        if len(parts) == 3 and parts[1] in ("T", "D", "R", "B"):
            sym = parts[2]
            if sym.startswith("_"):
                sym = sym[1:]
            syms.add(sym)
    return sorted(syms)


CABI_CHECK_SYMBOLS = sorted([
    "keel_cabi_check_flex_align8",
    "keel_cabi_check_module",
    "keel_cabi_check_rune",
    "keel_cabi_check_utf8",
])


def _check_cabi_check_perimeter(clang, rt_dir, tmp):
    checks = 0
    hdr_path = os.path.join(rt_dir, "keel_cabi_check.h")
    src_path = os.path.join(rt_dir, "keel_cabi_check.c")
    hdr_text = open(hdr_path, "r", encoding="utf-8").read()
    declared = []
    for stmt in _iter_c_declarations(hdr_text):
        if "(" in stmt:
            head = stmt[:stmt.index("(")].replace("*", " ").replace("\t", " ").strip()
            parts = head.split()
            if parts:
                declared.append(parts[-1])
    assert sorted(declared) == CABI_CHECK_SYMBOLS, (
        f"keel_cabi_check.h declarations drift: {sorted(declared)} != {CABI_CHECK_SYMBOLS}"
    )
    checks += 1
    for p in (hdr_path, src_path):
        txt = open(p, "r", encoding="utf-8").read()
        assert "..." not in txt, f"variadic forbidden in {p}"
        for bad in ("malloc(", "calloc(", "realloc(", "free(", "abort("):
            assert bad not in txt, f"forbidden call {bad} in {p}"
        checks += 1
        for line in txt.splitlines():
            s = line.strip()
            if s.startswith("#"):
                directive = s[1:].strip()
                if directive.startswith("include"):
                    inc = directive[len("include"):].strip()
                    allowed = {"<stdint.h>", "<stddef.h>", '"keel_rt.h"'}
                    if p.endswith(".c"):
                        allowed = {'"keel_cabi_check.h"'}
                    assert inc in allowed, f"forbidden include {inc} in {p}"
                    checks += 1
    obj = os.path.join(tmp, "keel_cabi_check" + OBJ_EXT)
    run_cmd([clang, "-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-c", src_path, "-o", obj])
    checks += 1
    if not IS_WIN:
        nm_out = run_cmd(["nm", "-g", obj]).stdout.decode("utf-8", "replace")
        syms = _parse_nm_defined_globals(nm_out)
        assert syms == CABI_CHECK_SYMBOLS, f"keel_cabi_check.o global symbols drift: {syms} != {CABI_CHECK_SYMBOLS}"
        checks += 1
    return checks


def _check_gc_core_perimeter(clang, rt_dir, tmp):
    checks = 0
    hdr_path = os.path.join(rt_dir, "keel_gc_core.h")
    src_path = os.path.join(rt_dir, "keel_gc_core.c")
    hdr_text = open(hdr_path, "r", encoding="utf-8").read()
    declared = []
    for stmt in _iter_c_declarations(hdr_text):
        if "(" in stmt:
            head = stmt[:stmt.index("(")].replace("*", " ").replace("\t", " ").strip()
            parts = head.split()
            if parts:
                declared.append(parts[-1])
    assert sorted(declared) == GC_CORE_SYMBOLS, (
        f"keel_gc_core.h declarations drift: {sorted(declared)} != {GC_CORE_SYMBOLS}"
    )
    checks += 1
    for p in (hdr_path, src_path):
        txt = open(p, "r", encoding="utf-8").read()
        assert "..." not in txt, f"variadic forbidden in {p}"
        checks += 1
        for line in txt.splitlines():
            s = line.strip()
            if s.startswith("#"):
                directive = s[1:].strip()
                if directive.startswith("include"):
                    inc = directive[len("include"):].strip()
                    allowed = {"<stdint.h>", "<stddef.h>"}
                    if p.endswith(".c"):
                        allowed |= {'"keel_gc_core.h"', "<string.h>"}
                    assert inc in allowed, f"forbidden include {inc} in {p}"
                    checks += 1
    gc_obj = os.path.join(tmp, "keel_gc_core" + OBJ_EXT)
    run_cmd([clang, "-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-c", src_path, "-o", gc_obj])
    checks += 1
    if not IS_WIN:
        nm_out = run_cmd(["nm", "-g", gc_obj]).stdout.decode("utf-8", "replace")
        syms = _parse_nm_defined_globals(nm_out)
        assert syms == GC_CORE_SYMBOLS, f"keel_gc_core.o global symbols drift: {syms} != {GC_CORE_SYMBOLS}"
        checks += 1
    return checks


_GC_LARGE_POOL_TEST_C = (
    '#include "keel_rt_internal.h"\n'
    '#include <stdio.h>\n'
    '#include <stdlib.h>\n'
    '#define ASSERT(cond, msg) do { if (!(cond)) { fprintf(stderr, "FAIL: %s\\n", (msg)); return 1; } } while (0)\n'
    'int main(void) {\n'
    '    KeelRt *rt = keel_rt_create(NULL, 512, false);\n'
    '    ASSERT(!rt->gc_stress_enabled && rt->nursery_cap == (32u * 1024u * 1024u), "explicit 32MiB nursery");\n'
    '    KeelObjByteBuf *b256 = keel_alloc_byte_buf(rt, 262144u);\n'
    '    ASSERT((b256->hdr.flags & KEEL_GC_OLD) != 0, "256KiB leaf byte buf pretenured");\n'
    '    ASSERT(rt->gc_stats.old_direct_allocs == 1 && keel_rt_nursery_used(rt) == 0, "no nursery use for 256KiB leaf");\n'
    '    uintptr_t b256_addr = (uintptr_t)b256;\n'
    '    size_t b256_sz = b256->hdr.obj_size;\n'
    '    KeelObjByteBuf *b128 = keel_alloc_byte_buf(rt, 131072u);\n'
    '    ASSERT((b128->hdr.flags & KEEL_GC_OLD) == 0, "128KiB leaf stays in nursery");\n'
    '    KeelObjValArray *va = keel_alloc_val_array(rt, 32768u);\n'
    '    ASSERT((va->hdr.flags & KEEL_GC_OLD) == 0, "512KiB pointer-bearing ValArray stays in nursery");\n'
    '    size_t mark = rt->temp_root_count;\n'
    '    size_t r64 = keel_gc_root_push(rt, keel_val_obj(&keel_alloc_byte_buf(rt, 65536u)->hdr));\n'
    '    keel_gc_minor(rt);\n'
    '    KeelObjHdr *b64 = keel_val_as_obj(rt->temp_roots[r64]);\n'
    '    ASSERT(b64 && (b64->flags & KEEL_GC_OLD) != 0, "64KiB promoted to old gen");\n'
    '    size_t b64_sz = b64->obj_size;\n'
    '    keel_gc_root_pop(rt, mark);\n'
    '    /* Also allocate a distinct size in the same bucket (300KiB) to test exact-size matching + interior unlink. */\n'
    '    KeelObjByteBuf *b300 = keel_alloc_byte_buf(rt, 307200u);\n'
    '    uintptr_t b300_addr = (uintptr_t)b300;\n'
    '    size_t b300_sz = b300->hdr.obj_size;\n'
    '    keel_gc_major(rt);\n'
    '    ASSERT(rt->old_large_pool_bytes == b64_sz + b256_sz + b300_sz, "all three dead large blocks pooled");\n'
    '    /* Inspect bucket 10 head and deliberately request the OTHER size first to guarantee interior unlink. */\n'
    '    KeelObjHdr *b10_head = rt->old_large_freelist[10];\n'
    '    ASSERT(b10_head && b10_head->gc_next && !b10_head->gc_next->gc_next, "bucket 10 holds both 256KiB and 300KiB");\n'
    '    if (b10_head->obj_size == b256_sz) {\n'
    '        KeelObjByteBuf *b300_2 = keel_alloc_byte_buf(rt, 307200u);\n'
    '        ASSERT((uintptr_t)b300_2 == b300_addr, "interior 300KiB reused from bucket 10");\n'
    '        ASSERT(rt->old_large_freelist[10] == b10_head && rt->old_large_freelist[10]->gc_next == NULL, "head 256KiB preserved after interior unlink");\n'
    '        KeelObjByteBuf *b256_2 = keel_alloc_byte_buf(rt, 262144u);\n'
    '        ASSERT((uintptr_t)b256_2 == b256_addr, "remaining head 256KiB reused");\n'
    '    } else {\n'
    '        KeelObjByteBuf *b256_2 = keel_alloc_byte_buf(rt, 262144u);\n'
    '        ASSERT((uintptr_t)b256_2 == b256_addr, "interior 256KiB reused from bucket 10");\n'
    '        ASSERT(rt->old_large_freelist[10] == b10_head && rt->old_large_freelist[10]->gc_next == NULL, "head 300KiB preserved after interior unlink");\n'
    '        KeelObjByteBuf *b300_2 = keel_alloc_byte_buf(rt, 307200u);\n'
    '        ASSERT((uintptr_t)b300_2 == b300_addr, "remaining head 300KiB reused");\n'
    '    }\n'
    '    ASSERT(rt->old_large_pool_bytes == b64_sz, "remaining 64KiB block intact after bucket 10 reuse");\n'
    '    /* Demand-bounded retention: sweep 3 x 256KiB + 300KiB, reuse only 1, verify exact upper & lower retention bounds. */\n'
    '    (void)keel_alloc_byte_buf(rt, 262144u);\n'
    '    (void)keel_alloc_byte_buf(rt, 262144u);\n'
    '    keel_gc_major(rt);\n'
    '    ASSERT(rt->old_large_pool_bytes == 3u * b256_sz + b300_sz, "unused 64KiB drained; 3x256KiB + 300KiB cached");\n'
    '    KeelObjByteBuf *one_hit = keel_alloc_byte_buf(rt, 262144u);\n'
    '    ASSERT(one_hit != NULL && rt->old_large_pool_bytes == 2u * b256_sz + b300_sz, "single hit removes exactly one 256KiB block");\n'
    '    keel_gc_major(rt);\n'
    '    /* Before sweep: 3 idle blocks remained with hits == 1 -> trimmed to 1 idle block, then 1 swept (256KiB). */\n'
    '    ASSERT(rt->old_large_pool_bytes == 2u * b256_sz || rt->old_large_pool_bytes == b256_sz + b300_sz,\n'
    '           "single hit retains exactly one idle block plus one swept block");\n'
    '    keel_gc_major(rt);\n'
    '    ASSERT(rt->old_large_pool_bytes == 0u, "idle bucket fully drained after 0-hit major GC");\n'
    '    rt->gc_stress_enabled = true;\n'
    '    keel_rt_sync_nursery_limit(rt);\n'
    '    KeelObjHdr *old_s = keel_gc_alloc_old(rt, KEEL_OBJ_BYTE_BUF, 262176u);\n'
    '    ASSERT(old_s != NULL, "direct old alloc in stress mode");\n'
    '    keel_gc_major(rt);\n'
    '    ASSERT(rt->old_large_pool_bytes == 0u, "stress mode bypasses large recycle pool");\n'
    '    keel_rt_destroy(rt);\n'
    '    return 0;\n'
    '}\n'
)


def _gc_smoke_srcs(rt_dir):
    return [
        os.path.join(rt_dir, f)
        for f in sorted(os.listdir(rt_dir))
        if f.startswith("test_gc_") and f.endswith(".c")
    ]


def _run_native_c_sanitized(mode):
    """Run C runtime ABI/GC smoke suites under ASan+UBSan+LSan ('asan') or TSan ('tsan')."""
    assert mode in ("asan", "tsan"), f"unsupported sanitizer mode: {mode}"
    clang = shutil.which("clang")
    assert clang, f"clang required for native_c_runtime_{mode}"
    rt_dir = os.path.join(REPO, "runtime/native")
    rt_c = [
        os.path.join(rt_dir, f)
        for f in sorted(os.listdir(rt_dir))
        if f.endswith(".c") and not f.startswith("test_")
    ]
    rt_c_no_cabi = [f for f in rt_c if os.path.basename(f) != "keel_cabi.c"]
    if mode == "asan":
        san_flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        run_env_extra = {
            "ASAN_OPTIONS": "detect_leaks=1:abort_on_error=1:halt_on_error=1",
            "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1",
        }
    else:
        san_flags = ["-fsanitize=thread"]
        run_env_extra = {
            "TSAN_OPTIONS": "halt_on_error=1:second_deadlock_stack=1",
        }
    base_cflags = ["-std=c11", "-O1", "-g", "-fno-omit-frame-pointer", *san_flags, f"-I{rt_dir}"]
    lp_env_extra = {
        **run_env_extra,
        "KEEL_GC_STRESS": "0",
        "KEEL_GC_NURSERY_BYTES": str(32 * 1024 * 1024),
        "KEEL_GC_MAJOR_BYTES": str(64 * 1024 * 1024),
    }

    checks = 0
    with tempfile.TemporaryDirectory(prefix=f"keel_sh_{mode}_") as tmp:
        lp_src = os.path.join(tmp, "test_gc_large_pool.c")
        write_file(lp_src, _GC_LARGE_POOL_TEST_C)

        def _compile_obj(cf, dbg=False):
            tag = "dbg_" if dbg else "rt_"
            obj = os.path.join(tmp, f"{tag}{os.path.basename(cf)}{OBJ_EXT}")
            extra = ["-DKEEL_DEBUG_GC"] if dbg else []
            run_cmd([clang, *base_cflags, *extra, "-c", cf, "-o", obj])
            return cf, obj

        compile_jobs = [lambda cf=cf: ("rt", _compile_obj(cf, dbg=False)) for cf in rt_c]
        if mode == "asan":
            compile_jobs.extend(lambda cf=cf: ("dbg", _compile_obj(cf, dbg=True)) for cf in [*rt_c, *_gc_smoke_srcs(rt_dir)])
        obj_map = {}
        dbg_objs = []
        for kind, (_, obj) in parallel_call(compile_jobs):
            if kind == "rt":
                obj_map[os.path.basename(obj)[3:-len(OBJ_EXT)]] = obj
            else:
                dbg_objs.append(obj)
        rt_objs = [obj_map[os.path.basename(cf)] for cf in rt_c_no_cabi]
        rt_all_objs = [obj_map[os.path.basename(cf)] for cf in rt_c]

        def _run_gc_smoke():
            bin_path = os.path.join(tmp, f"test_gc_smoke_{mode}{EXE_EXT}")
            run_cmd([clang, *base_cflags, *_gc_smoke_srcs(rt_dir), *rt_all_objs, "-o", bin_path, *LINK_LIBS])
            c_norm = os.path.join(tmp, "gc_norm")
            c_stress = os.path.join(tmp, "gc_stress")
            os.makedirs(c_norm, exist_ok=True)
            os.makedirs(c_stress, exist_ok=True)
            parallel_call([
                lambda: run_cmd([bin_path], cwd=c_norm, env=make_env(run_env_extra)),
                lambda: run_cmd([bin_path], cwd=c_stress, env=make_env({**run_env_extra, "KEEL_GC_STRESS": "1"})),
            ])
            return 2

        def _run_gc_large_pool():
            bin_path = os.path.join(tmp, f"test_gc_large_pool_{mode}{EXE_EXT}")
            run_cmd([clang, *base_cflags, lp_src, *rt_objs, "-o", bin_path, *LINK_LIBS])
            run_cmd([bin_path], cwd=tmp, env=make_env(lp_env_extra))
            return 1

        tasks = [_run_gc_smoke, _run_gc_large_pool]
        if mode == "asan":
            def _run_abi_v05():
                abi_cwd = os.path.join(tmp, "abi_v05")
                os.makedirs(abi_cwd, exist_ok=True)
                bin_path = os.path.join(tmp, "test_abi_v05_asan" + EXE_EXT)
                run_cmd([clang, *base_cflags, os.path.join(rt_dir, "test_abi_v05.c"), *rt_objs, "-o", bin_path, *LINK_LIBS])
                out = run_cmd([bin_path], cwd=abi_cwd, env=make_env(run_env_extra)).stdout.decode("utf-8", "replace")
                assert "test_abi_v05_c:" in out, f"unexpected test_abi_v05 output under ASan: {out!r}"
                return 1

            def _run_gc_dbg():
                bin_path = os.path.join(tmp, "test_gc_smoke_dbg_asan" + EXE_EXT)
                dbg_cwd = os.path.join(tmp, "gc_dbg")
                os.makedirs(dbg_cwd, exist_ok=True)
                run_cmd([clang, *base_cflags, "-DKEEL_DEBUG_GC", *dbg_objs, "-o", bin_path, *LINK_LIBS])
                run_cmd([bin_path], cwd=dbg_cwd, env=make_env({**run_env_extra, "KEEL_GC_STRESS": "1", "KEEL_GC_SHADOW_CHECK": "1"}))
                return 1

            tasks.extend([_run_abi_v05, _run_gc_dbg])
        checks += sum(parallel_call(tasks))
    return checks


def suite_native_c_runtime():
    checks = 0
    clang = shutil.which("clang")
    assert clang, "clang required for native C runtime tests"
    rt_dir = os.path.join(REPO, "runtime/native")
    rt_c = [
        os.path.join(rt_dir, f)
        for f in sorted(os.listdir(rt_dir))
        if f.endswith(".c") and not f.startswith("test_")
    ]
    rt_c_no_cabi = [f for f in rt_c if os.path.basename(f) != "keel_cabi.c"]

    # 1. Frozen keel_rt.h BLAKE2b-256 + C<->LLVM 55-signature parity
    rt_h = open(os.path.join(rt_dir, "keel_rt.h"), "r", encoding="utf-8").read()
    rt_h_lines = [ln[:-1] if ln.endswith("\r") else ln for ln in rt_h.split("\n")]
    assert "#define KEEL_NATIVE_ABI_VERSION 2" in [ln.strip() for ln in rt_h_lines], "missing KEEL_NATIVE_ABI_VERSION 2"
    rt_h_norm = "\n".join(rt_h_lines).encode("utf-8")
    rt_h_hash = hashlib.blake2b(rt_h_norm, digest_size=32).hexdigest()
    assert rt_h_hash == FROZEN_KEEL_RT_H_BLAKE256, (
        f"keel_rt.h hash drift: {rt_h_hash} != {FROZEN_KEEL_RT_H_BLAKE256}"
    )
    llvm_abi_src = open(os.path.join(REPO, "compiler/llvm/llvm_abi.keel"), "r", encoding="utf-8").read()
    assert "pub const abi_version: Int = 2" in llvm_abi_src, "compiler/llvm/llvm_abi.keel abi_version != 2"
    c_sigs = _parse_c_header_sigs(rt_h)
    ll_sigs = _parse_llvm_abi_sigs(llvm_abi_src)
    assert len(c_sigs) >= 50, f"expected >= 50 keel_rt_* signatures, got {len(c_sigs)}"
    assert c_sigs == ll_sigs, f"C/LLVM ABI signature mismatch: C={len(c_sigs)} vs LLVM={len(ll_sigs)}"
    checks += 4 + len(c_sigs)

    with tempfile.TemporaryDirectory(prefix="keel_sh_crt_") as tmp:
        # 2. Compile all runtime .c files in parallel (strict -Wall -Wextra -Werror -O1 for non-cabi)
        # alongside frozen perimeter checks, then reuse compiled objects across ABI/C++/nm/GC tests.
        def _compile_rt_obj(cf):
            obj = os.path.join(tmp, "rt_" + os.path.basename(cf) + OBJ_EXT)
            flags = ["-std=c11", "-O1", f"-I{rt_dir}", "-c", cf, "-o", obj]
            if os.path.basename(cf) != "keel_cabi.c":
                flags = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-O1", f"-I{rt_dir}", "-c", cf, "-o", obj]
            run_cmd([clang, *flags])
            return cf, obj

        def _build_and_run_gc_dbg():
            dbg_objs = []
            def _compile_dbg(cf):
                obj = os.path.join(tmp, "dbg_" + os.path.basename(cf) + OBJ_EXT)
                run_cmd([clang, "-std=c11", "-O1", "-DKEEL_DEBUG_GC", f"-I{rt_dir}", "-c", cf, "-o", obj])
                return obj
            dbg_srcs = [*_gc_smoke_srcs(rt_dir), *rt_c]
            dbg_objs = parallel_call([lambda s=s: _compile_dbg(s) for s in dbg_srcs])
            gc_dbg_bin = os.path.join(tmp, "test_gc_smoke_dbg" + EXE_EXT)
            run_cmd([clang, "-std=c11", "-O1", *dbg_objs, "-o", gc_dbg_bin, *LINK_LIBS])
            run_cmd([gc_dbg_bin], cwd=tmp, env=make_env({"KEEL_GC_STRESS": "1", "KEEL_GC_SHADOW_CHECK": "1"}))
            return 1

        phase1_tasks = [
            lambda: ("perim", _check_gc_core_perimeter(clang, rt_dir, tmp)),
            lambda: ("perim", _check_cabi_check_perimeter(clang, rt_dir, tmp)),
            lambda: ("gc_dbg", _build_and_run_gc_dbg()),
            *[lambda cf=cf: ("obj", _compile_rt_obj(cf)) for cf in rt_c],
        ]
        obj_map = {}
        for kind, val in parallel_call(phase1_tasks):
            if kind in ("perim", "gc_dbg"):
                checks += val
            else:
                cf, obj = val
                obj_map[cf] = obj
        rt_objs = [obj_map[cf] for cf in rt_c_no_cabi]
        rt_all_objs = [obj_map[cf] for cf in rt_c]

        # 3-6. Run test_abi_v05, C++17 linkage, POSIX nm -g, and test_gc_smoke in parallel.
        def _run_abi_v05():
            abi_cwd = os.path.join(tmp, "run_abi_v05")
            os.makedirs(abi_cwd, exist_ok=True)
            abi_bin = os.path.join(tmp, "test_abi_v05" + EXE_EXT)
            run_cmd([clang, "-std=c11", "-Wall", "-Wextra", "-Werror", "-O1", f"-I{rt_dir}",
                     os.path.join(rt_dir, "test_abi_v05.c"), *rt_objs, "-o", abi_bin, *LINK_LIBS])
            abi_out = run_cmd([abi_bin], cwd=abi_cwd).stdout.decode("utf-8", "replace")
            assert "test_abi_v05_c:" in abi_out, f"unexpected test_abi_v05_c output: {abi_out!r}"
            return 2

        def _run_cpp_linkage():
            clangxx = shutil.which("clang++") or os.path.join(os.path.dirname(clang), "clang++" + EXE_EXT)
            if not os.path.isfile(clangxx):
                return 0
            cpp_cwd = os.path.join(tmp, "run_cpp")
            os.makedirs(cpp_cwd, exist_ok=True)
            cpp_src = os.path.join(tmp, "abi_cpp.cpp")
            cpp_bin = os.path.join(tmp, "abi_cpp" + EXE_EXT)
            write_file(
                cpp_src,
                '#include "keel_rt.h"\n'
                'static_assert(KEEL_NATIVE_ABI_VERSION == 2, "v2");\n'
                'static_assert(sizeof(KeelVal) == 16, "val16");\n'
                'int main() { char *argv[] = { nullptr }; return keel_rt_main(nullptr, 0, argv) == 2 ? 0 : 1; }\n',
            )
            run_cmd([clangxx, "-std=c++17", "-Wall", "-Wextra", "-Werror", f"-I{rt_dir}",
                     cpp_src, *rt_objs, "-o", cpp_bin, *LINK_LIBS])
            run_cmd([cpp_bin], cwd=cpp_cwd)
            return 1

        def _run_nm_surface():
            if IS_WIN:
                return 0
            nm_out = run_cmd(["nm", "-g", *rt_objs]).stdout.decode("utf-8", "replace")
            syms = _parse_nm_defined_globals(nm_out)
            assert len(syms) >= 50, f"expected >= 50 runtime globals, got {len(syms)}"
            for sym in syms:
                assert sym.startswith("keel_"), f"runtime global missing keel_ prefix: {sym}"
            public_rt_names = {n for (n, _, _) in c_sigs}
            for pub in public_rt_names:
                assert pub in syms, f"runtime missing public ABI symbol: {pub}"
            for sym in syms:
                if sym.startswith("keel_rt_") and sym not in public_rt_names:
                    assert sym in ALLOWED_PRIVATE_KEEL_RT, f"unlisted private keel_rt_* global: {sym}"
            return 3

        def _run_gc_smoke():
            gc_bin = os.path.join(tmp, "test_gc_smoke" + EXE_EXT)
            run_cmd([clang, "-std=c11", "-O1", f"-I{rt_dir}", *_gc_smoke_srcs(rt_dir),
                     *rt_all_objs, "-o", gc_bin, *LINK_LIBS])
            cwd_norm = os.path.join(tmp, "gc_smoke_norm")
            cwd_stress = os.path.join(tmp, "gc_smoke_stress")
            os.makedirs(cwd_norm, exist_ok=True)
            os.makedirs(cwd_stress, exist_ok=True)
            parallel_call([
                lambda: run_cmd([gc_bin], cwd=cwd_norm),
                lambda: run_cmd([gc_bin], cwd=cwd_stress, env=make_env({"KEEL_GC_STRESS": "1"})),
            ])
            return 2

        def _run_gc_large_pool():
            lp_src = os.path.join(tmp, "test_gc_large_pool.c")
            lp_bin = os.path.join(tmp, "test_gc_large_pool" + EXE_EXT)
            write_file(lp_src, _GC_LARGE_POOL_TEST_C)
            run_cmd([clang, "-std=c11", "-Wall", "-Wextra", "-Werror", "-O1", f"-I{rt_dir}",
                     lp_src, *rt_objs, "-o", lp_bin, *LINK_LIBS])
            lp_env = make_env({
                "KEEL_GC_STRESS": "0",
                "KEEL_GC_NURSERY_BYTES": str(32 * 1024 * 1024),
                "KEEL_GC_MAJOR_BYTES": str(64 * 1024 * 1024),
            })
            run_cmd([lp_bin], cwd=tmp, env=lp_env)
            return 1

        checks += sum(parallel_call([_run_abi_v05, _run_cpp_linkage, _run_nm_surface, _run_gc_smoke, _run_gc_large_pool]))

    # 7. Golden KMI v1 hex fixture: exact 827 bytes, KMI1 magic, version=1, and valid BLAKE2b-256 trailer.
    golden_hex = open(os.path.join(REPO, "test/fixtures/golden_kmi_v1.hex"), "r", encoding="utf-8").read().strip()
    golden_bytes = bytes.fromhex(golden_hex)
    assert len(golden_bytes) == 827, f"golden_kmi_v1.hex expected 827 bytes, got {len(golden_bytes)}"
    assert golden_bytes[:4] == b"KMI1", "golden_kmi_v1.hex missing KMI1 magic"
    assert int.from_bytes(golden_bytes[4:8], "little") == 1, "golden_kmi_v1.hex expected format version 1"
    expected_digest = hashlib.blake2b(golden_bytes[:-32], digest_size=32).digest()
    assert golden_bytes[-32:] == expected_digest, "golden_kmi_v1.hex BLAKE2b-256 trailer mismatch"
    checks += 4
    return checks


# ---- 3. Keel Unit Test Suite (tests/self_hosted) ----

def suite_keel_tests(keel):
    proj_dir = os.path.join(REPO, "tests/self_hosted")
    src_dir = os.path.join(proj_dir, "src")
    test_files = sorted(f for f in os.listdir(src_dir) if f.endswith("_test.keel"))
    with tempfile.TemporaryDirectory(prefix="keel_sh_unit_unified_") as tmp:
        shared_cache = os.path.join(tmp, "bcache")
        uhome = os.path.join(tmp, "home")
        os.makedirs(uhome, exist_ok=True)
        jobs = max(1, min(64, ctx.get_keel_test_jobs()))
        res = run_cmd(
            [keel, "test", "--build-cache", shared_cache, "--project", proj_dir, "-j", str(jobs)],
            cwd=REPO,
            env=make_env({"KEEL_HOME": uhome}),
            # Observed 598-602s on 4-vCPU ubuntu-24.04 runners (-j 4); keep ~1.8x headroom.
            timeout=1080,
            cpu_permits=jobs,
        )
        out = res.stdout.decode("utf-8", "replace")
        assert "test result: ok." in out, f"unexpected test output for tests/self_hosted: {out}"
        m = re.search(r"\b([1-9]\d*) passed;\s*0 failed;", out)
        assert m, f"unified tests/self_hosted ran zero tests or had failures: {out}"
        assert int(m.group(1)) >= len(test_files), (
            f"expected >= {len(test_files)} passed tests across {len(test_files)} files, got {m.group(1)}: {out}"
        )
        missing_files = [fn for fn in test_files if f"PASS src/{fn}::" not in out]
        assert not missing_files, f"test file(s) produced no passing tests: {missing_files}\n{out}"
    return 1
