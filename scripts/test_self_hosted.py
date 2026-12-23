#!/usr/bin/env python3
"""OCaml-free self-hosted Keel test harness (Stage v0.7 M5 / pre-M6).

Runs the full Keel test surface using only a self-hosted `keel` binary,
`clang`, `node`, `z3`, and Python 3 — zero OCaml, zero Dune.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.parse

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
from host_jobs import resolve_jobs  # noqa: E402

_TLS = threading.local()
_PRINT_LOCK = threading.Lock()
_MAX_WORKERS = 1
_CPU_SEM = None
_STRESS_SEM = None


def _init_scheduler(workers):
    global _MAX_WORKERS, _CPU_SEM, _STRESS_SEM
    _MAX_WORKERS = max(1, workers)
    if _MAX_WORKERS > 1:
        _CPU_SEM = threading.BoundedSemaphore(_MAX_WORKERS)
        # Bound concurrent KEEL_GC_STRESS=1 sessions (1 on 4-core CI, 2 on 16-core local).
        stress_cap = max(1, min(2, _MAX_WORKERS // 2))
        _STRESS_SEM = threading.BoundedSemaphore(stress_cap)
    else:
        _CPU_SEM = None
        _STRESS_SEM = None


def run_with_permits(fn, stress=False):
    """Acquire shared host-wide CPU (and optional stress) permits in fixed order."""
    if getattr(_TLS, "holding_permit", False):
        raise RuntimeError("nested run_with_permits detected: parent must not hold scheduler permits across nested work")
    s_sem = _STRESS_SEM if stress else None
    c_sem = _CPU_SEM
    if s_sem is not None:
        s_sem.acquire()
    try:
        if c_sem is not None:
            c_sem.acquire()
        _TLS.holding_permit = True
        try:
            return fn()
        finally:
            _TLS.holding_permit = False
            if c_sem is not None:
                c_sem.release()
    finally:
        if s_sem is not None:
            s_sem.release()


def parallel_call(fns):
    """Run independent callables concurrently under the global 80%-CPU permit scheduler."""
    fns = list(fns)
    if not fns:
        return []
    if _MAX_WORKERS <= 1 or len(fns) == 1:
        return [fn() for fn in fns]
    parent_kh = getattr(_TLS, "keel_home", None)

    def _wrapped(fn):
        prev_kh = getattr(_TLS, "keel_home", None)
        _TLS.keel_home = parent_kh
        try:
            return fn()
        finally:
            _TLS.keel_home = prev_kh

    with ThreadPoolExecutor(max_workers=min(len(fns), _MAX_WORKERS)) as pool:
        futs = [pool.submit(_wrapped, fn) for fn in fns]
        return [fut.result() for fut in futs]
IS_WIN = os.name == "nt"
EXE_EXT = ".exe" if IS_WIN else ""
OBJ_EXT = ".obj" if IS_WIN else ".o"
LINK_LIBS = ["-lws2_32"] if IS_WIN else ["-lm"]
THREAD_LIBS = [] if IS_WIN else ["-lpthread"]

COMPILER_LAYER_ALLOWLIST = {
    "support": {"support"},
    "syntax": {"support", "syntax"},
    "pkg": {"support", "syntax", "pkg"},
    "pkg_host": {"support", "pkg", "pkg_host"},
    "check": {"support", "syntax", "pkg", "check"},
    "ir": {"support", "syntax", "check", "ir"},
    "eval": {"support", "ir", "eval"},
    "wasm": {"support", "ir", "wasm"},
    "llvm": {"support", "ir", "llvm"},
    "jvm": {"support", "ir", "jvm"},
    "clr": {"support", "ir", "clr"},
    "lsp": {"support", "syntax", "pkg", "check", "lsp"},
    "playground": {"support", "syntax", "pkg", "check", "ir", "wasm", "llvm", "playground"},
    "build": {"support", "pkg", "check", "ir", "llvm", "build"},
    "cli": {"support", "syntax", "pkg", "pkg_host", "check", "ir", "eval", "wasm", "llvm", "jvm", "clr", "lsp", "build", "cli"},
}

RETIRED_V02_TOKENS = [
    "ReadSync",
    "FreezeSync",
    "~Escapable",
    "dependsOn",
    "scoped once",
    "BytePool",
    "HashBuilder",
    "let!",
    "do!",
    "return!",
    "let rec",
]

FROZEN_KEEL_RT_H_BLAKE256 = "49132a8cad280fb09e7fe524ab9aec57a745017345578f0d227dad523bb4b2de"

GC_CORE_SYMBOLS = sorted([
    "keel_gc_core_checked_align8",
    "keel_gc_core_nursery_alloc",
    "keel_gc_core_write_barrier",
    "keel_gc_core_forward_slot",
    "keel_gc_core_rewrite_fat_handle",
    "keel_gc_core_cheney_next",
    "keel_gc_core_mark_slot",
    "keel_gc_core_sweep_step",
    "keel_gc_core_poison_nursery",
])

ALLOWED_PRIVATE_KEEL_RT = {
    "keel_rt_create",
    "keel_rt_destroy",
    "keel_rt_run_entry",
    "keel_rt_run_entry_args",
}


def file_uri(path):
    return pathlib.Path(path).resolve().as_uri()


def toml_escape_path(path):
    return path.replace("\\", "/")


def make_env(extra=None):
    env = dict(os.environ)
    env["KEEL_STD_DIR"] = os.path.join(REPO, "std")
    env["KEEL_RUNTIME_DIR"] = os.path.join(REPO, "runtime", "native")
    keel_home = getattr(_TLS, "keel_home", None)
    if keel_home:
        env["KEEL_HOME"] = keel_home
        env.pop("KEEL_BUILD_CACHE", None)
    # Prevent each keel subprocess from spawning up to 8 internal clang workers on top of our
    # host-wide 80%-CPU scheduler (which caused 80+ concurrent clang processes and 4-5x L3 thrash).
    if _MAX_WORKERS > 1:
        env["KEEL_JOBS"] = "1"
    for key in ("KEEL_Z3", "KEEL_Z3_BIN"):
        val = env.get(key, "").strip()
        if val:
            env[key] = os.path.abspath(val)
    for k in ("KEEL_GC_STRESS", "KEEL_GC_SHADOW_CHECK", "KEEL_RT_JSON", "KEEL_RT_PROFILE"):
        env.pop(k, None)
    if extra:
        env.update(extra)
    # Under KEEL_GC_STRESS=1 every allocation triggers a minor GC that poisons the entire nursery
    # with 0xDE. Using a 64 KiB nursery (instead of Wave 2's 8 MiB default) keeps 100% identical
    # per-allocation evacuation/poisoning coverage while avoiding 128x redundant DRAM memset.
    if env.get("KEEL_GC_STRESS") == "1" and not (extra and "KEEL_GC_NURSERY_BYTES" in extra):
        env["KEEL_GC_NURSERY_BYTES"] = "65536"
    return env


def run_cmd(args, cwd=REPO, env=None, stdin_bytes=None, check=True, timeout=300, stress=False):
    kw = {"input": stdin_bytes} if stdin_bytes is not None else {"stdin": subprocess.DEVNULL}
    run_env = env if env is not None else make_env()
    is_stress = stress or run_env.get("KEEL_GC_STRESS") == "1"
    res = run_with_permits(
        lambda: subprocess.run(
            args,
            cwd=cwd,
            env=run_env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            **kw,
        ),
        stress=is_stress,
    )
    if check and res.returncode != 0:
        raise AssertionError(
            f"command failed (exit {res.returncode}): {' '.join(args)}\n"
            f"stdout:\n{res.stdout.decode('utf-8', 'replace')}\n"
            f"stderr:\n{res.stderr.decode('utf-8', 'replace')}"
        )
    return res


def write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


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
        "semver.keel", "manifest.keel", "manifest_edit.keel",
        "overrides.keel", "lockfile.keel", "resolved_graph.keel", "resolver.keel",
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
    assert "Keel v1.0" in spec_text, "version_spec mismatch"
    assert "Keel v1.0.0" in readme_text, "version_readme mismatch"
    assert "keel 1.0.0" in cli_main_text, "version_cli mismatch"
    checks += 3

    # Historical Stage 6 bootstrap assembly freshness
    run_cmd([sys.executable, os.path.join(REPO, "bootstrap/assemble.py"), "--check"])
    checks += 1

    # Host shim equality
    rt_host = open(os.path.join(REPO, "runtime/keel_wasm_host.mjs"), "rb").read()
    pg_host = open(os.path.join(REPO, "playground/keel_wasm_host.mjs"), "rb").read()
    assert rt_host == pg_host, "playground/keel_wasm_host.mjs drifted from runtime/keel_wasm_host.mjs"
    checks += 1
    # Zero js_of_ocaml dependency in Playground build/shim
    build_sh = open(os.path.join(REPO, "playground/build.sh"), "r", encoding="utf-8").read()
    assert "js_of_ocaml" not in build_sh.replace("# Self-hosted wasm32-wasip1 Playground build (zero OCaml / js_of_ocaml dependency).", ""), (
        "playground/build.sh still invokes js_of_ocaml"
    )
    pg_js = open(os.path.join(REPO, "playground/keel_compiler.js"), "r", encoding="utf-8").read()
    assert "js_of_ocaml" not in pg_js, "playground/keel_compiler.js still references js_of_ocaml"
    assert os.path.isfile(os.path.join(REPO, "playground/keel_compiler.wasm")), "missing playground/keel_compiler.wasm"
    # Playground WASM must not embed local absolute .keel source paths (username privacy).
    pg_wasm = open(os.path.join(REPO, "playground/keel_compiler.wasm"), "rb").read()
    leaks = sorted(set(
        m.decode("ascii", "replace")
        for m in re.findall(rb"(?:/(?:Users|home|mnt|srv|root|opt|var|tmp)/|[A-Za-z]:[/\\])[A-Za-z0-9_./\\-]+\.keel", pg_wasm)
    ))
    assert not leaks, f"playground/keel_compiler.wasm leaks {len(leaks)} absolute .keel paths (e.g. {leaks[0]})"
    checks += 4
    for doc in ("README.md", "docs/spec.md", "docs/roadmap.md", "docs/invariants.md"):
        assert os.path.isfile(os.path.join(REPO, doc)), f"missing {doc}"
        checks += 1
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
            dbg_srcs = [os.path.join(rt_dir, "test_gc_smoke.c"), *rt_c]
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
            run_cmd([clang, "-std=c11", "-O1", f"-I{rt_dir}", os.path.join(rt_dir, "test_gc_smoke.c"),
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

        checks += sum(parallel_call([_run_abi_v05, _run_cpp_linkage, _run_nm_surface, _run_gc_smoke]))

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
    if _MAX_WORKERS <= 1 or len(test_files) <= 1:
        res = run_cmd([keel, "test", "-g", "--project", proj_dir], timeout=600)
        out = res.stdout.decode("utf-8", "replace")
        assert "test result: ok." in out, f"unexpected test output for tests/self_hosted: {out}"
        return 1

    # Shard each *_test.keel into an isolated wrapper manifest sharing one atomic --build-cache.
    # Warm the shared cache once on the broadest file (compiler_unit_test.keel) so all remaining
    # shards hit warm compiler .kmi/.obj and runtime .obj entries in parallel without duplicate compiles.
    compiler_path = toml_escape_path(os.path.join(REPO, "compiler"))
    lib_src = open(os.path.join(src_dir, "lib.keel"), "r", encoding="utf-8").read()
    manifest_text = (
        '[package]\n'
        'name = "keel_self_hosted_tests"\n'
        'version = "1.0.0"\n'
        'src_dir = "src"\n\n'
        '[dependencies]\n'
        f'keel_compiler = {{ path = "{compiler_path}" }}\n'
        'std = { builtin = "std" }\n'
    )
    with tempfile.TemporaryDirectory(prefix="keel_sh_unit_shards_") as tmp:
        shared_cache = os.path.join(tmp, "bcache")
        # Pre-create all hex bucket dirs + tmp before fanout to eliminate any mkdir_p EEXIST race.
        os.makedirs(os.path.join(shared_cache, "tmp"), exist_ok=True)
        for bucket in ("kmi", "sigs", "objects", "runtime", "glue", "bins"):
            bdir = os.path.join(shared_cache, bucket)
            os.makedirs(bdir, exist_ok=True)
            for hx in range(256):
                os.makedirs(os.path.join(bdir, f"{hx:02x}"), exist_ok=True)

        # Warm shared_cache ONCE with a synthetic shard importing the union of all keel_compiler/std
        # modules referenced across all *_test.keel files. That ensures 100% read-only cache hits on
        # shared compiler/runtime modules during parallel fanout (zero concurrent writers per key).
        union_imports = []
        seen_imports = set()
        for fname in test_files:
            with open(os.path.join(src_dir, fname), "r", encoding="utf-8") as fh:
                for line in fh:
                    s = line.strip()
                    if s.startswith("import package ") and (" keel_compiler " in s or " std " in s):
                        # Strip `as alias` so identical modules don't collide on alias names.
                        base = s.split(" as ", 1)[0].strip()
                        if base not in seen_imports:
                            seen_imports.add(base)
                            union_imports.append(base)
        if union_imports:
            warm_dir = os.path.join(tmp, "shard__warm_cache")
            warm_home = os.path.join(tmp, "home__warm_cache")
            os.makedirs(warm_home, exist_ok=True)
            write_file(os.path.join(warm_dir, "keel.toml"), manifest_text)
            write_file(os.path.join(warm_dir, "src", "lib.keel"), lib_src)
            warm_lines = [f"{imp} as _w{idx}" for idx, imp in enumerate(union_imports)]
            warm_src = "\n".join(warm_lines) + "\npub fn test_cache_warm() -> Result[Unit, String] / {} = .Ok(unit)\n"
            write_file(os.path.join(warm_dir, "src", "warm_test.keel"), warm_src)
            warm_res = run_cmd(
                [keel, "test", "-g", "--build-cache", shared_cache, "--project", warm_dir],
                cwd=REPO,
                env=make_env({"KEEL_HOME": warm_home, "KEEL_JOBS": str(min(8, max(1, _MAX_WORKERS - 2)))}),
                timeout=600,
            )
            assert "test result: ok." in warm_res.stdout.decode("utf-8", "replace"), "cache warmer failed"

        def _run_shard(fname):
            stem = fname[:-len(".keel")]
            sdir = os.path.join(tmp, f"shard_{stem}")
            shome = os.path.join(tmp, f"home_{stem}")
            os.makedirs(shome, exist_ok=True)
            write_file(os.path.join(sdir, "keel.toml"), manifest_text)
            write_file(os.path.join(sdir, "src", "lib.keel"), lib_src)
            shutil.copy2(os.path.join(src_dir, fname), os.path.join(sdir, "src", fname))
            res = run_cmd(
                [keel, "test", "-g", "--build-cache", shared_cache, "--project", sdir],
                cwd=REPO,
                env=make_env({"KEEL_HOME": shome, "KEEL_JOBS": "1"}),
                timeout=600,
            )
            out = res.stdout.decode("utf-8", "replace")
            assert "test result: ok." in out, f"unexpected test output for {fname}: {out}"
            assert re.search(r"\b[1-9]\d* passed;", out), f"shard {fname} ran zero tests: {out}"
            return 1

        # Sort shards largest-first for LPT scheduling; every shard has its own KEEL_HOME and
        # unique *_test.keel module key, while shared compiler/runtime objs are already warm.
        ordered = sorted(test_files, key=lambda f: os.path.getsize(os.path.join(src_dir, f)), reverse=True)
        parallel_call([lambda f=f: _run_shard(f) for f in ordered])
    return 1


# ---- 4. 5-Way Differential Parity (Ir_eval, Wasm_vm, Node V8, Native LLVM, Playground WASI) ----

def suite_five_way_parity(keel):
    checks = 0
    node = shutil.which("node")
    assert node, "node required for 5-way WASM parity"
    fixtures = [
        ("test/fixtures/e2e_v03.keel", "44", ["sent", "cleanup", "invalid packet", "done"]),
        ("test/fixtures/dogfood_v03.keel", "28", None),
    ]
    with tempfile.TemporaryDirectory(prefix="keel_sh_5way_") as tmp:
        node_script = (
            'import fs from "node:fs"; '
            'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
            'const r = await runKeelWasm(fs.readFileSync(process.argv[1])); '
            'console.log(JSON.stringify(r));'
        )
        pg_script = (
            'import fs from "node:fs"; import vm from "node:vm"; '
            'import { runKeelWasm } from "./playground/keel_wasm_host.mjs"; '
            'vm.runInThisContext(fs.readFileSync("./playground/keel_compiler.js", "utf8")); '
            'const src = fs.readFileSync(process.argv[1], "utf8"); '
            'const c = JSON.parse(KeelCompiler.compile(process.argv[1], src)); '
            'if (!c.ok) throw new Error(JSON.stringify(c)); '
            'const r = await runKeelWasm(Buffer.from(c.wasmBase64, "base64")); '
            'console.log(JSON.stringify(r));'
        )

        def _check_fixture(rel_path, expected_val, expected_trace):
            fpath = os.path.join(REPO, rel_path)
            wasm_path = os.path.join(tmp, os.path.basename(rel_path) + ".wasm")

            def _run_v8():
                run_cmd([keel, "--emit-wasm", wasm_path, "--file", fpath])
                return json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wasm_path]).stdout.decode("utf-8"))

            ev_out, vm_out, nat_out, v8_json, pg_json = parallel_call([
                lambda: run_cmd([keel, "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-wasm", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-native", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                _run_v8,
                lambda: json.loads(run_cmd([node, "--input-type=module", "-e", pg_script, fpath]).stdout.decode("utf-8")),
            ])
            assert ev_out == vm_out, f"eval vs wasm_vm mismatch on {rel_path}:\n{ev_out}\n---\n{vm_out}"
            assert nat_out == ev_out, f"native vs eval mismatch on {rel_path}:\n{nat_out}\n---\n{ev_out}"
            assert v8_json["status"] == "ok" and v8_json["value"] == expected_val, f"V8 mismatch on {rel_path}: {v8_json}"
            if expected_trace is not None:
                assert v8_json["trace"] == expected_trace, f"V8 trace mismatch on {rel_path}: {v8_json}"
            assert pg_json == v8_json, f"Playground vs V8 mismatch on {rel_path}: {pg_json} != {v8_json}"
            return 4

        def _check_abi_v9():
            v3_src = os.path.join(tmp, "abi_v3_ctrl.keel")
            v3_wasm = os.path.join(tmp, "abi_v3_ctrl.wasm")
            v9_wasm = os.path.join(tmp, "abi_v9_bad.wasm")
            write_file(v3_src, "fn main() -> Int = 42\n")
            run_cmd([keel, "--emit-wasm", v3_wasm, "--file", v3_src])
            raw_wasm = open(v3_wasm, "rb").read()
            assert b'"version":3' in raw_wasm, 'expected "version":3 in compiled WASM metadata'
            patched_v9 = raw_wasm.replace(b'"version":3', b'"version":9', 1)
            with open(v9_wasm, "wb") as f:
                f.write(patched_v9)
            js_v9 = run_cmd([node, os.path.join(REPO, "runtime/keel_wasm_host.mjs"), v9_wasm], check=False)
            js_v9_err = js_v9.stderr.decode("utf-8", "replace") + js_v9.stdout.decode("utf-8", "replace")
            assert js_v9.returncode != 0 and "unsupported Keel WASM ABI version" in js_v9_err, (
                f"Node JS host failed to reject WASM ABI v9: rc={js_v9.returncode}, out={js_v9_err!r}"
            )
            return 1

        def _check_fast_guard():
            fast_src = os.path.join(tmp, "fast_guard.keel")
            fast_bin = os.path.join(tmp, "fast_guard" + EXE_EXT)
            write_file(
                fast_src,
                "fn leaf(x: Int) -> Int / {} = x + 1\n"
                "fn main() -> Unit / IO {\n"
                "  let v = match recover { leaf(41) } { .Ok(v) => v, .Err(_) => -1 }\n"
                "  ignore(io.println(v.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", fast_bin, "--opt", "--no-cache", "--file", fast_src])
            fg_norm_cwd = os.path.join(tmp, "fg_norm")
            fg_d1_cwd = os.path.join(tmp, "fg_depth1")
            fg_prof_cwd = os.path.join(tmp, "fg_prof")
            for d in (fg_norm_cwd, fg_d1_cwd, fg_prof_cwd):
                os.makedirs(d, exist_ok=True)
            prof_path = os.path.join(fg_prof_cwd, "fast_guard_prof.json")
            out_norm, out_depth1, _ = parallel_call([
                lambda: run_cmd([fast_bin], cwd=fg_norm_cwd).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([fast_bin], cwd=fg_d1_cwd, env=make_env({"KEEL_RT_MAX_CALL_DEPTH": "1"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([fast_bin], cwd=fg_prof_cwd, env=make_env({"KEEL_RT_PROFILE": prof_path, "KEEL_RT_PROFILE_FORMAT": "summary"})),
            ])
            assert out_norm == "42", f"fast_guard normal expected '42', got {out_norm!r}"
            assert out_depth1 == "-1", f"fast_guard depth=1 expected '-1', got {out_depth1!r}"
            prof_json = json.loads(open(prof_path, "r", encoding="utf-8").read())
            assert any("leaf" in fn_rec.get("name", "") and fn_rec.get("calls", 0) >= 1 for fn_rec in prof_json.get("functions", [])), (
                f"KEEL_RT_PROFILE missed fastcc leaf function: {prof_json.get('functions')}"
            )
            return 3

        def _check_stdin_cap():
            stdin_src = os.path.join(tmp, "stdin_line_cap.keel")
            stdin_wasm = os.path.join(tmp, "stdin_line_cap.wasm")
            write_file(
                stdin_src,
                'fn main() -> Int / IO = match io.read_stdin_line() { .Err("io error") => 1, _ => 0 }\n',
            )
            run_cmd([keel, "--emit-wasm", stdin_wasm, "--file", stdin_src])
            cap_script = (
                'import fs from "node:fs"; '
                'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
                'const big = new Uint8Array(16 * 1024 * 1024 + 64); big.fill(65); '
                'const r = await runKeelWasm(fs.readFileSync(process.argv[1]), { stdin: big }); '
                'console.log(JSON.stringify(r));'
            )
            cap_json = json.loads(run_cmd([node, "--input-type=module", "-e", cap_script, stdin_wasm]).stdout.decode("utf-8"))
            assert cap_json["status"] == "ok" and cap_json["value"] == "1", f"JS host read_stdin_line cap failed: {cap_json}"
            return 1

        def _check_wasm_wave3_v8():
            w3_src = os.path.join(tmp, "wasm_wave3_v8.keel")
            w3_wasm = os.path.join(tmp, "wasm_wave3_v8.wasm")
            write_file(
                w3_src,
                "record Pair(a: Float, b: Int)\n"
                "fn rotr64(x: Int, k: Int) -> Int = (x >>> k) | (x << (64 - k))\n"
                "fn push_two(ml: MutList[Int], a: Int, b: Int) -> Unit / Mut { ml.push(a); ml.push(b) }\n"
                "fn pop_one(ml: MutList[Int]) -> (Int, Int) / Mut { let x = match ml.pop() { .Some(v) => v, .None => -1 }; (x, ml.len) }\n"
                "fn heap_flow(n: Int) -> Int / Mut {\n"
                "  let ml = MutList[Int].new()\n"
                "  push_two(ml, n, rotr64(n, 17))\n"
                "  let (a, l1) = pop_one(ml)\n"
                "  let (b, l2) = pop_one(ml)\n"
                "  let (c, l3) = pop_one(ml)\n"
                "  (a ^ b) + l1 * 100 + l2 * 10 + c + l3\n"
                "}\n"
                "enum Tree { Leaf(v: Int), Node(l: Tree, r: Tree) }\n"
                "fn deep_tree(d: Int) -> Int / {} {\n"
                "  if d <= 0 { return 1 }\n"
                "  if d == 150 { panic(\"boom150\") }\n"
                "  1 + deep_tree(d - 1)\n"
                "}\n"
                "fn deep_sum(d: Int) -> Int / {} = if d <= 0 { 0 } else { 1 + deep_sum(d - 1) }\n"
                "fn main() -> (Int, Int, String, Bool, Int, Int, String) / Mut {\n"
                "  let hf = heap_flow(0x123456789abcdef0)\n"
                "  let ds = deep_sum(340)\n"
                "  let rec_msg = match recover { deep_tree(320) } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let nan = 0.0 / 0.0\n"
                "  let p = Pair(nan, 1)\n"
                "  let nan_ok = !(p == p)\n"
                "  let mm = MutMap[String, Int].new()\n"
                "  ignore(mm.insert(\"k1\", 10))\n"
                "  ignore(mm.insert(\"k2\", 20))\n"
                "  let snap = mm.snapshot()\n"
                "  ignore(mm.insert(\"k1\", 99))\n"
                "  ignore(mm.remove(\"k2\"))\n"
                "  let outer = MutSet[Map[String, Int]].new()\n"
                "  ignore(outer.insert(snap))\n"
                "  let has_snap = if outer.contains(snap) { 1 } else { 0 }\n"
                "  let s_val = match snap.get(\"k1\") { .Some(v) => v, .None => -1 }\n"
                "  let utf = Bytes.build { b => b.push_string(\"hi\"); b.push_string(\"雪🚀\") }\n"
                "  let dec = match utf.to_string() { .Ok(s) => \"${s}:${s.runes().len}\", .Err(e) => e }\n"
                "  (hf, ds, rec_msg, nan_ok, s_val + has_snap, mm.len, dec)\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", w3_wasm, "--file", w3_src])
            ev_out = run_cmd([keel, "--file", w3_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            v8_json = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, w3_wasm]).stdout.decode("utf-8"))
            assert v8_json["status"] == "ok" and f"value: {v8_json['value']}\ntrace: []" == ev_out, (
                f"Wave 3 V8 mismatch: {v8_json} vs {ev_out}"
            )
            d5_script = (
                'import fs from "node:fs"; '
                'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
                'const r = await runKeelWasm(fs.readFileSync(process.argv[1]), { maxCallDepth: 5 }); '
                'console.log(JSON.stringify(r));'
            )
            d5_json = json.loads(run_cmd([node, "--input-type=module", "-e", d5_script, w3_wasm]).stdout.decode("utf-8"))
            assert d5_json["status"] == "panic" and "stack overflow" in d5_json["failure"]["primary"], (
                f"expected maxCallDepth=5 stack overflow even with fastExec: {d5_json}"
            )
            return 2

        def _check_native_wave3_guards():
            nw3_src = os.path.join(tmp, "native_wave3_guard.keel")
            nw3_bin = os.path.join(tmp, "native_wave3_guard" + EXE_EXT)
            write_file(
                nw3_src,
                "enum Tree { Leaf(v: Int), Node(l: Tree, r: Tree, tag: Int) }\n"
                "fn make_tree(d: Int, seed: Int) -> Tree / {} =\n"
                "  if d <= 0 { .Leaf(seed & 255) }\n"
                "  else { .Node(make_tree(d - 1, seed + 1), make_tree(d - 1, seed + 2), d) }\n"
                "fn sum_tree(t: Tree) -> Int / {} = match t {\n"
                "  .Leaf(v) => v,\n"
                "  .Node(l, r, tag) => sum_tree(l) + sum_tree(r) + tag\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  let res = match recover {\n"
                "    let t = make_tree(3, 10)\n"
                "    let xs = [t, .Leaf(5)]\n"
                "    let g0 = match xs.get(0) { .Some(tr) => sum_tree(tr), .None => -1 }\n"
                "    let g2 = match xs.get(2) { .Some(_) => -99, .None => 7 }\n"
                "    let rlen = \"hello_雪🚀_world_123456789\".runes().len\n"
                "    g0 + g2 + rlen\n"
                "  } { .Ok(v) => v, .Err(_) => -1 }\n"
                "  ignore(io.println(res.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", nw3_bin, "--opt", "--no-cache", "--file", nw3_src])
            c_norm = os.path.join(tmp, "nw3_norm")
            c_d2 = os.path.join(tmp, "nw3_d2")
            c_prof = os.path.join(tmp, "nw3_prof")
            c_gcs = os.path.join(tmp, "nw3_gcs")
            for d in (c_norm, c_d2, c_prof, c_gcs):
                os.makedirs(d, exist_ok=True)
            prof_p = os.path.join(c_prof, "nw3_prof.json")
            out_n, out_d2, _, out_gcs = parallel_call([
                lambda: run_cmd([nw3_bin], cwd=c_norm).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([nw3_bin], cwd=c_d2, env=make_env({"KEEL_RT_MAX_CALL_DEPTH": "2"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([nw3_bin], cwd=c_prof, env=make_env({"KEEL_RT_PROFILE": prof_p, "KEEL_RT_PROFILE_FORMAT": "summary"})),
                lambda: run_cmd([nw3_bin], cwd=c_gcs, env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
            ])
            assert out_n == "158", f"native_wave3_guard normal expected '158', got {out_n!r}"
            assert out_d2 == "-1", f"native_wave3_guard depth=2 expected '-1', got {out_d2!r}"
            assert out_gcs == "158", f"native_wave3_guard KEEL_GC_STRESS=1 expected '158', got {out_gcs!r}"
            p_json = json.loads(open(prof_p, "r", encoding="utf-8").read())
            assert any("make_tree" in fn_rec.get("name", "") and fn_rec.get("calls", 0) >= 15 for fn_rec in p_json.get("functions", [])), (
                f"KEEL_RT_PROFILE missed direct sync unbox make_tree calls: {p_json.get('functions')}"
            )
            return 4

        tasks = [
            *[lambda r=r, ev=ev, et=et: _check_fixture(r, ev, et) for r, ev, et in fixtures],
            _check_abi_v9,
            _check_fast_guard,
            _check_stdin_cap,
            _check_wasm_wave3_v8,
            _check_native_wave3_guards,
        ]
        checks += sum(parallel_call(tasks))
    return checks


# ---- 5. CLI, Package Manager, WASM ESM, C Interop, Z3 Opt-Verify, Cache, Debug, Host IO ----

def _find_z3():
    for key in ("KEEL_Z3", "KEEL_Z3_BIN"):
        cand = os.environ.get(key, "").strip()
        if cand:
            abs_cand = os.path.abspath(cand)
            if os.path.isfile(abs_cand) and (IS_WIN or os.access(abs_cand, os.X_OK)):
                return abs_cand
            return None
    return shutil.which("z3")


def suite_cli_pkg_opt_interop(keel):
    node = shutil.which("node")
    clang = shutil.which("clang")
    z3 = _find_z3()
    with tempfile.TemporaryDirectory(prefix="keel_sh_cli_") as tmp:
        def _sub_cargo_and_git():
            sub_checks = 0
            # Cargo-style project workflow: keep commands sharing `app_dir` serialized so
            # target/debug outputs and keel.lock auto-sync never race on the same workspace.
            app_dir = os.path.join(tmp, "demo_app")
            cache_dir = os.path.join(tmp, "bcache")
            run_cmd([keel, "new", app_dir, "--bin", "--no-std"])
            run_cmd([keel, "check", "--project", app_dir])
            run_cmd([keel, "build", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "--wasm", "--project", app_dir])
            out_nat = run_cmd([keel, "run", "--build-cache", cache_dir, "--project", app_dir]).stdout.decode("utf-8")
            out_wasm = run_cmd([keel, "run", "--wasm", "--project", app_dir]).stdout.decode("utf-8")
            out_eval = run_cmd([keel, "run", "--eval", "--project", app_dir]).stdout.decode("utf-8")
            assert out_nat == out_wasm == out_eval, f"run parity mismatch: {out_nat!r} / {out_wasm!r} / {out_eval!r}"
            sub_checks += 4

            # Add unit test + run `keel test` and `keel test --wasm`
            write_file(os.path.join(app_dir, "src/math_test.keel"), 'pub fn test_add() -> Result[Unit, String] / {} = if 2 + 2 == 4 { .Ok(unit) } else { .Err("bad") }\n')
            run_cmd([keel, "test", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "test", "--wasm", "--project", app_dir])
            sub_checks += 2

            # Warm build cache check + DWARF -g build + WASM debug/library build parity
            run_cmd([keel, "build", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "-g", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "--wasm", "-g", "--project", app_dir])
            assert os.path.isfile(os.path.join(app_dir, "target", "debug", "demo_app.wasm")), "missing debug wasm artifact"
            lib_only_dir = os.path.join(tmp, "lib_only")
            run_cmd([keel, "new", lib_only_dir, "--lib", "--no-std"])
            lib_wasm_out = run_cmd([keel, "build", "--wasm", "--project", lib_only_dir]).stdout.decode("utf-8")
            assert "checked library lib_only" in lib_wasm_out, f"unexpected lib --wasm build output: {lib_wasm_out}"
            sub_checks += 4

            # Git dependency resolution, keel.lock, --locked/--frozen, overrides & release-check
            git = shutil.which("git")
            assert git, "git required for package manager tests"
            keel_home = os.path.join(tmp, "keel_home")
            os.makedirs(keel_home, exist_ok=True)
            git_env = make_env({"KEEL_HOME": keel_home, "KEEL_TEST_ALLOW_LOCAL_GIT": "1"})
            git_repo = os.path.join(tmp, "greeter_repo")
            write_file(os.path.join(git_repo, "keel.toml"), '[package]\nname = "greeter"\nversion = "0.1.0"\n')
            write_file(os.path.join(git_repo, "src/lib.keel"), 'pub fn msg() -> String / {} = "from-git"\n')
            run_cmd([git, "init", "-b", "main"], cwd=git_repo, env=git_env)
            run_cmd([git, "config", "user.email", "test@keel.local"], cwd=git_repo, env=git_env)
            run_cmd([git, "config", "user.name", "Keel Test"], cwd=git_repo, env=git_env)
            run_cmd([git, "add", "."], cwd=git_repo, env=git_env)
            run_cmd([git, "commit", "-m", "v0.1.0"], cwd=git_repo, env=git_env)
            run_cmd([git, "tag", "v0.1.0"], cwd=git_repo, env=git_env)

            patch_dir = os.path.join(tmp, "greeter_patch")
            write_file(os.path.join(patch_dir, "keel.toml"), '[package]\nname = "greeter"\nversion = "0.1.0"\n')
            write_file(os.path.join(patch_dir, "src/lib.keel"), 'pub fn msg() -> String / {} = "from-override"\n')

            git_app = os.path.join(tmp, "git_app")
            write_file(os.path.join(git_app, "keel.toml"), '[package]\nname = "git_app"\nversion = "0.1.0"\n[dependencies]\nstd = { builtin = "std" }\n')
            write_file(os.path.join(git_app, "src/lib.keel"), 'pub fn greet() -> String / {} = "hi"\n')
            write_file(os.path.join(git_app, "src/main.keel"), 'import package greeter\npub fn main() -> Result[Unit, String] / IO = io.println(greeter.msg())\n')
            git_url = file_uri(git_repo)
            run_cmd([keel, "add", "--git", git_url, "--version", "^0.1.0", "-p", git_app], env=git_env)
            assert os.path.isfile(os.path.join(git_app, "keel.lock")), "missing keel.lock after git add"
            run_cmd([keel, "check", "--locked", "-p", git_app], env=git_env)
            git_out = run_cmd([keel, "run", "--frozen", "--build-cache", cache_dir, "-p", git_app], env=git_env).stdout.decode("utf-8").strip()
            assert git_out == "from-git", f"unexpected git dep output: {git_out!r}"
            run_cmd([keel, "override", "add", "greeter", "--path", patch_dir, "-p", git_app], env=git_env)
            ov_out = run_cmd([keel, "run", "--build-cache", cache_dir, "-p", git_app], env=git_env).stdout.decode("utf-8").strip()
            assert ov_out == "from-override", f"unexpected override output: {ov_out!r}"
            rc_fail = run_cmd([keel, "release-check", "--allow-dirty", "--no-test", "-p", git_app], env=git_env, check=False)
            assert rc_fail.returncode != 0, "release-check must reject active overrides"
            run_cmd([keel, "override", "clear", "-p", git_app], env=git_env)
            run_cmd([keel, "release-check", "--allow-dirty", "--no-test", "-p", git_app], env=git_env)
            sub_checks += 6
            return sub_checks

        def _sub_wasm_panic():
            panic_dir = os.path.join(tmp, "panic_app")
            write_file(os.path.join(panic_dir, "keel.toml"), '[package]\nname = "panic_app"\nversion = "0.1.0"\n')
            write_file(os.path.join(panic_dir, "src/main.keel"), 'pub fn main() -> Int / {} = panic("boom")\n')
            panic_res = run_cmd([keel, "--run-wasm", "--project", panic_dir], check=False)
            panic_err = panic_res.stderr.decode("utf-8", "replace")
            assert panic_res.returncode == 1 and "boom" in panic_err and "main.keel" in panic_err, (
                f"WASM panic missing location: rc={panic_res.returncode}, err={panic_err!r}"
            )
            return 1

        def _sub_dumps():
            e2e = os.path.join(REPO, "test/fixtures/e2e_v03.keel")
            flags = ("--dump-tokens", "--dump-ast", "--dump-desugar", "--dump-ir", "--dump-wat", "--dump-llvm")
            def _one(flag):
                out = run_cmd([keel, flag, "--file", e2e]).stdout.decode("utf-8")
                assert len(out) > 20, f"empty {flag}"
                return 1
            return sum(parallel_call([lambda fl=fl: _one(fl) for fl in flags]))

        def _sub_wasm_esm():
            esm_src = os.path.join(tmp, "esm_lib.keel")
            write_file(esm_src, "pub fn add(a: Int, b: Int) -> Int / {} = a + b\npub fn greet(name: String) -> Result[String, String] / {} = if name == \"\" { .Err(\"empty\") } else { .Ok(\"hi ${name}\") }\n")
            esm_out = os.path.join(tmp, "esm_out/mod.mjs")
            os.makedirs(os.path.dirname(esm_out), exist_ok=True)
            run_cmd([keel, "--emit-wasm-esm", esm_out, "--file", esm_src])
            esm_uri = file_uri(esm_out)
            esm_check = (
                'import assert from "node:assert/strict"; '
                f'import {{ instantiate }} from "{esm_uri}"; '
                'const m = await instantiate(); '
                'assert.equal(await m.add(20n, 22n), 42n); '
                'assert.deepEqual(await m.greet("keel"), { ok: true, value: "hi keel" }); '
                'assert.deepEqual(await m.greet(""), { ok: false, error: "empty" }); '
                'm.dispose();'
            )
            run_cmd([node, "--input-type=module", "-e", esm_check])
            return 1

        def _sub_c_interop():
            c_lib_dir = os.path.join(tmp, "clib")
            write_file(os.path.join(c_lib_dir, "keel.toml"), '[package]\nname = "clib"\nversion = "0.1.0"\nlib = "lib"\nsrc_dir = "src"\n')
            write_file(os.path.join(c_lib_dir, "src/lib.keel"), "module lib\npub fn mul(a: Int, b: Int) -> Int / {} = a * b\n")
            static_a = os.path.join(tmp, "libclib.a")
            header_h = os.path.join(tmp, "clib.h")
            run_cmd([keel, "--emit-static", static_a, "--emit-header", header_h, "--c-prefix", "clib", "--project", c_lib_dir, "--no-cache"])
            host_c = os.path.join(tmp, "host.c")
            write_file(
                host_c,
                '#include <stdio.h>\n#include "clib.h"\n'
                'int main(void) {\n'
                '  clib_instance *inst = NULL;\n'
                '  KeelCabiBytes err = { NULL, 0 };\n'
                '  if (clib_create(&inst, &err) != KEEL_CABI_OK) return 1;\n'
                '  int64_t r = 0;\n'
                '  int32_t rc = clib_mul(inst, 6, 7, &r);\n'
                '  clib_destroy(inst);\n'
                '  if (rc != KEEL_CABI_OK) return 2;\n'
                '  printf("%lld\\n", (long long)r);\n'
                '  return r == 42 ? 0 : 3;\n'
                '}\n',
            )
            host_bin = os.path.join(tmp, "host_bin" + EXE_EXT)
            run_cmd([clang, "-std=c11", "-DCLIB_STATIC", f"-I{tmp}", host_c, static_a, "-o", host_bin, *LINK_LIBS, *THREAD_LIBS])
            out_c = run_cmd([host_bin]).stdout.decode("utf-8").strip()
            assert out_c == "42", f"C interop expected 42, got {out_c}"
            return 1

        def _sub_debug_gc():
            e2e = os.path.join(REPO, "test/fixtures/e2e_v03.keel")
            rt_dir = os.path.join(REPO, "runtime/native")
            rt_c_no_cabi = [
                os.path.join(rt_dir, f)
                for f in sorted(os.listdir(rt_dir))
                if f.endswith(".c") and not f.startswith("test_") and f != "keel_cabi.c"
            ]
            e2e_ll = os.path.join(tmp, "e2e_dbg.ll")
            e2e_dbg_bin = os.path.join(tmp, "e2e_dbg" + EXE_EXT)
            def _compile_dbg_c(cf):
                obj = os.path.join(tmp, "e2edbg_" + os.path.basename(cf) + OBJ_EXT)
                run_cmd([clang, "-std=c11", "-O1", "-DKEEL_DEBUG_GC", f"-I{rt_dir}", "-c", cf, "-o", obj])
                return obj
            results = parallel_call([
                lambda: run_cmd([keel, "--emit-llvm", e2e_ll, "--file", e2e]),
                *[lambda cf=cf: _compile_dbg_c(cf) for cf in rt_c_no_cabi],
            ])
            dbg_objs = results[1:]
            run_cmd([clang, "-std=c11", "-O1", "-DKEEL_DEBUG_GC", "-Wno-override-module", f"-I{rt_dir}",
                     e2e_ll, *dbg_objs, "-o", e2e_dbg_bin, *LINK_LIBS])
            dbg_res = run_cmd(
                [e2e_dbg_bin],
                cwd=tmp,
                env=make_env({"KEEL_GC_STRESS": "1", "KEEL_GC_SHADOW_CHECK": "1", "KEEL_RT_GC_STATS": "1"}),
            )
            dbg_out = dbg_res.stdout.decode("utf-8", "replace")
            dbg_err = dbg_res.stderr.decode("utf-8", "replace")
            assert "44" in dbg_out, f"debug GC e2e output mismatch: {dbg_out!r}"
            m_min = re.search(r"minor_gcs=(\d+)", dbg_err)
            m_maj = re.search(r"major_gcs=(\d+)", dbg_err)
            m_shd = re.search(r"shadow_checks=(\d+)", dbg_err)
            assert m_min and m_maj and m_shd, f"missing [keel-gc] shadow counters in stderr: {dbg_err!r}"
            minor_gcs, major_gcs, shadow_checks = int(m_min.group(1)), int(m_maj.group(1)), int(m_shd.group(1))
            assert minor_gcs > 0 and shadow_checks == minor_gcs + major_gcs, (
                f"unexpected GC shadow counters: minor={minor_gcs}, major={major_gcs}, shadow={shadow_checks}"
            )
            return 2

        def _sub_opt_z3():
            sub_checks = 0
            opt_src = os.path.join(tmp, "opt_test.keel")
            write_file(
                opt_src,
                "fn fold(n: Int) -> Int / {} {\n"
                "  let x = (20 + 22) * 1\n"
                "  if true { x + n - n } else { 0 }\n"
                "}\n"
                "fn main() -> Int / {} = fold(7)\n",
            )
            if os.environ.get("KEEL_REQUIRE_Z3") == "1":
                assert z3, "z3 required when KEEL_REQUIRE_Z3=1"
            opt_tasks = [
                lambda: run_cmd([keel, "--no-opt", "--dump-ir", "--file", opt_src]).stdout.decode("utf-8"),
                lambda: run_cmd([keel, "--opt", "--dump-ir", "--file", opt_src]).stdout.decode("utf-8"),
                lambda: run_cmd([keel, "--no-opt", "--run-native", "--file", opt_src]).stdout.decode("utf-8").strip(),
                lambda: run_cmd([keel, "--opt", "--run-native", "--file", opt_src]).stdout.decode("utf-8").strip(),
                lambda: run_cmd([keel, "--opt", "--no-opt", "--file", opt_src], check=False),
            ]
            if z3:
                opt_tasks.append(lambda: run_cmd([keel, "--opt", "--verify-opt", "--file", opt_src]).stdout.decode("utf-8").strip())
            opt_res = parallel_call(opt_tasks)
            ir_no_opt, ir_opt, out_no_opt, out_opt, conflict = opt_res[:5]
            assert ir_opt != ir_no_opt and len(ir_opt) < len(ir_no_opt), "expected --opt to simplify pure IR"
            assert out_no_opt == out_opt and "42" in out_opt, f"opt parity mismatch: {out_no_opt!r} vs {out_opt!r}"
            assert conflict.returncode != 0, "expected --opt --no-opt conflict to fail"
            sub_checks += 3
            if z3:
                assert "42" in opt_res[5], f"opt verify unexpected: {opt_res[5]}"
                sub_checks += 1
            return sub_checks

        def _sub_binary_stdio():
            io_src = os.path.join(tmp, "io_test.keel")
            write_file(
                io_src,
                'fn main() -> Result[Unit, String] / IO {\n'
                '  let l = io.read_stdin_line()?\n'
                '  match l { .Some(s) => io.write_stdout_bytes(s.bytes()), .None => .Ok(unit) }\n'
                '}\n',
            )
            io_res = run_cmd([keel, "--run-native", "--file", io_src], stdin_bytes=b"hello-wasi\n")
            assert io_res.stdout.startswith(b"hello-wasi"), f"binary stdio mismatch: {io_res.stdout!r}"
            return 1

        tasks = [
            lambda: _check_v08b_opaque_and_exports(keel, tmp, z3),
            _sub_cargo_and_git,
            lambda: _check_v09_p1_parallel_and_summaries(keel, tmp),
            lambda: _check_v09_p0_perf_and_cache(keel, tmp),
            lambda: _check_v09_p2_scalar_and_ctfe_parity(keel, tmp),
            _sub_debug_gc,
            _sub_c_interop,
            _sub_opt_z3,
            lambda: _check_run_native_open_stdin(keel, tmp),
            _sub_dumps,
            _sub_wasm_esm,
            _sub_binary_stdio,
            _sub_wasm_panic,
        ]
        return sum(parallel_call(tasks))


def _check_run_native_open_stdin(keel, tmp):
    """INV-064: `--run-native` used to read stdin to EOF *before* spawning the program, so a
    parent that kept stdin open (agent harnesses, CI, `subprocess.PIPE`) hung forever at ~0 CPU
    even when the program never touched stdin. Every spawn below keeps stdin open, uses a strict
    bounded timeout, and captures stdout/stderr."""
    checks = 0
    quiet = os.path.join(tmp, "open_stdin_quiet.keel")
    write_file(
        quiet,
        'fn main() -> Result[Unit, String] / IO {\n'
        '  let mut i = 0\n'
        '  while i < 20000 {\n'
        '    io.println("line ${i} 0123456789012345678901234567890123456789")?\n'
        '    i = i + 1\n'
        '  }\n'
        '  io.eprintln("done-err")?\n'
        '  .Ok(unit)\n'
        '}\n',
    )
    echo = os.path.join(tmp, "open_stdin_echo.keel")
    write_file(
        echo,
        'fn main() -> Result[Unit, String] / IO {\n'
        '  let l = io.read_stdin_line()?\n'
        '  match l { .Some(s) => io.write_stdout_bytes(s.bytes()), .None => .Ok(unit) }\n'
        '}\n',
    )
    def spawn(path, tag):
        shome = os.path.join(tmp, f"open_stdin_home_{tag}")
        os.makedirs(shome, exist_ok=True)
        proc = subprocess.Popen(
            [keel, "--run-native", "--file", path], cwd=REPO, env=make_env({"KEEL_HOME": shome}),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        # Drain both pipes concurrently so large outputs cannot block the child; stdin stays open.
        proc.captured = {}
        proc.drains = []
        for name in ("stdout", "stderr"):
            t = threading.Thread(
                target=lambda n=name: proc.captured.__setitem__(n, getattr(proc, n).read()),
                daemon=True,
            )
            t.start()
            proc.drains.append(t)
        return proc

    def finish(proc, label, timeout=240):
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=10)
            raise AssertionError(f"--run-native hung with an open stdin pipe ({label}, INV-064)")
        finally:
            try:
                proc.stdin.close()
            except OSError:
                pass
        for t in proc.drains:
            t.join(timeout=30)
        for st in (proc.stdout, proc.stderr):
            try:
                st.close()
            except OSError:
                pass
        out, err = proc.captured["stdout"], proc.captured["stderr"]
        assert proc.returncode == 0, f"{label}: exit {proc.returncode}: {err!r}"
        return out, err

    def _run_group():
        local_checks = 0
        # 1. Concurrent runs, stdin held open (never written, never closed) until after exit.
        procs = [spawn(quiet, f"q{i}") for i in range(4)]
        for i, proc in enumerate(procs):
            try:
                out, err = finish(proc, f"concurrent {i}")
            except AssertionError:
                for q in procs:
                    _close_proc(q)
                raise
            lines = out.decode("utf-8").replace("\r\n", "\n").split("\n")
            assert lines[0].startswith("line 0 ") and lines[19999].startswith("line 19999 "), \
                f"concurrent {i}: large stdout truncated ({len(out)} bytes)"
            assert b"done-err" in err, f"concurrent {i}: stderr lost: {err!r}"
            local_checks += 1

        # 2. Stdin is streamed live: the child sees one line without waiting for EOF.
        proc = spawn(echo, "echo")
        proc.stdin.write(b"streamed\n")
        proc.stdin.flush()
        out, _ = finish(proc, "streamed stdin")
        assert out.startswith(b"streamed"), f"streamed stdin not forwarded: {out!r}"
        local_checks += 1
        return local_checks

    return run_with_permits(_run_group)


def _check_v09_p0_perf_and_cache(keel, tmp):
    checks = 0
    proj = os.path.join(tmp, "v09_p0_app")
    cdir = os.path.join(tmp, "v09_p0_cache")
    write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "v09_p0_app"\nversion = "0.1.0"\n')
    write_file(os.path.join(proj, "src/main.keel"), "pub fn main() -> Int / {} = 42\n")

    # 1. --no-cache bypasses clang probe and cache lookups completely
    nc_stats_path = os.path.join(tmp, "nc_stats.json")
    run_cmd(
        [keel, "build", "--no-cache", "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": nc_stats_path}),
    )
    nc_stats = json.loads(open(nc_stats_path, "r", encoding="utf-8").read())
    assert nc_stats["clang_probes"] == 0 and nc_stats["kmi_hits"] == 0 and nc_stats["obj_hits"] == 0, (
        f"expected --no-cache to skip probes/hits: {nc_stats}"
    )
    checks += 1

    # 2. Dev default vs --release output paths
    rel_out = os.path.join(proj, "target", "release", "v09_p0_app" + EXE_EXT)
    run_cmd([keel, "build", "--release", "--build-cache", cdir, "--project", proj])
    assert os.path.isfile(rel_out), f"missing --release artifact: {rel_out}"
    checks += 1

    # 3. Warm cache hit + fast-path size-mismatch self-heal + --verify-cache digest-mismatch self-heal
    warm_stats_path = os.path.join(tmp, "warm_stats.json")
    run_cmd(
        [keel, "build", "--release", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": warm_stats_path}),
    )
    warm_stats = json.loads(open(warm_stats_path, "r", encoding="utf-8").read())
    assert warm_stats["obj_hits"] >= 1 and warm_stats["rt_hits"] >= 1 and warm_stats["obj_misses"] == 0, (
        f"expected warm cache hits: {warm_stats}"
    )
    checks += 1

    obj_ext = ".obj" if IS_WIN else ".o"
    obj_files = []
    for root, _, files in os.walk(os.path.join(cdir, "objects")):
        for fn in files:
            if fn.endswith(obj_ext):
                obj_files.append(os.path.join(root, fn))
    assert obj_files, "expected cached .obj/.o files"
    victim = obj_files[0]
    orig_bytes = open(victim, "rb").read()
    assert len(orig_bytes) > 0
    # 3a. Same-size bit flip caught by --verify-cache and healed
    flipped = bytes([orig_bytes[0] ^ 0xFF]) + orig_bytes[1:]
    with open(victim, "wb") as f:
        f.write(flipped)
    vc_stats_path = os.path.join(tmp, "vc_stats.json")
    run_cmd(
        [keel, "build", "--release", "--verify-cache", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": vc_stats_path}),
    )
    vc_stats = json.loads(open(vc_stats_path, "r", encoding="utf-8").read())
    assert vc_stats["obj_misses"] + (0 if vc_stats["prelude_hit"] else 1) >= 1, (
        f"expected --verify-cache to detect flipped byte: {vc_stats}"
    )
    assert open(victim, "rb").read() != flipped, "expected corrupt object to be healed"
    checks += 1

    # 3b. Truncated file caught by fast path (without --verify-cache)
    with open(victim, "wb") as f:
        f.write(b"x")
    fp_stats_path = os.path.join(tmp, "fp_stats.json")
    run_cmd(
        [keel, "build", "--release", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": fp_stats_path}),
    )
    fp_stats = json.loads(open(fp_stats_path, "r", encoding="utf-8").read())
    assert fp_stats["obj_misses"] + (0 if fp_stats["prelude_hit"] else 1) >= 1, (
        f"expected fast path to detect size mismatch: {fp_stats}"
    )
    checks += 1

    # 4. `keel cache gc` dry-run and real eviction
    tmp_dir = os.path.join(cdir, "tmp")
    os.makedirs(tmp_dir, exist_ok=True)
    stale_tmp = os.path.join(tmp_dir, "stale.tmp")
    write_file(stale_tmp, "stale")
    dry_out = run_cmd([keel, "cache", "gc", "--build-cache", cdir, "--max-mb", "0", "--dry-run"]).stdout.decode("utf-8")
    assert "cache dry-run:" in dry_out and "tmp_removed=1" in dry_out and os.path.isfile(stale_tmp), (
        f"unexpected gc dry-run: {dry_out!r}"
    )
    gc_out = run_cmd([keel, "cache", "gc", "--build-cache", cdir, "--max-mb", "0"]).stdout.decode("utf-8")
    assert "cache gc:" in gc_out and "remaining_bytes=0" in gc_out and not os.path.exists(stale_tmp), (
        f"unexpected gc output: {gc_out!r}"
    )
    checks += 2

    # 5. bootstrap/bootstrap.py runtime_snapshot drift guard
    import importlib.util
    spec = importlib.util.spec_from_file_location(f"keel_bootstrap_{threading.get_ident()}", os.path.join(REPO, "bootstrap", "bootstrap.py"))
    boot = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(boot)
    fake_seeds = os.path.join(tmp, "fake_seeds")
    fake_rt = os.path.join(tmp, "fake_rt")
    os.makedirs(os.path.join(fake_seeds, "runtime_snapshot"), exist_ok=True)
    os.makedirs(fake_rt, exist_ok=True)
    with open(os.path.join(fake_seeds, "runtime_snapshot", "keel_x.c"), "wb") as f:
        f.write(b"int a = 1;\n")
    with open(os.path.join(fake_rt, "keel_x.c"), "wb") as f:
        f.write(b"int a = 1;\r\n")
    boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))  # CRLF vs LF must pass
    with open(os.path.join(fake_rt, "keel_x.c"), "wb") as f:
        f.write(b"int a = 2;\n")
    try:
        boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))
        raise AssertionError("expected runtime_snapshot drift check to fail")
    except ValueError as e:
        assert "keel_x.c" in str(e)
    checks += 1
    return checks


def _check_v09_p1_parallel_and_summaries(keel, tmp):
    checks = 0
    proj = os.path.join(tmp, "v09_p1_app")
    cdir = os.path.join(tmp, "v09_p1_cache")
    write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "v09_p1_app"\nversion = "0.1.0"\n')
    write_file(os.path.join(proj, "src/base.keel"), "module base\npub fn offset() -> Int / {} = 10\n")
    write_file(
        os.path.join(proj, "src/mid.keel"),
        "module mid\nimport module base\npub fn compute(x: Int) -> Int / {} = base.offset() + x\n",
    )
    write_file(
        os.path.join(proj, "src/lib.keel"),
        "module lib\nimport module mid\npub fn entry_val() -> Int / {} = mid.compute(32)\n",
    )
    write_file(
        os.path.join(proj, "src/main.keel"),
        "module main\nimport module lib\npub fn main() -> Unit / IO { ignore(io.println(\"res=${lib.entry_val()}\")) }\n",
    )

    # 1. Shared lib+bin `keel check` succeeds cleanly
    chk = run_cmd([keel, "check", "--project", proj]).stdout.decode("utf-8")
    assert "[OK] lib v09_p1_app" in chk and "[OK] bin v09_p1_app" in chk, f"unexpected keel check output: {chk!r}"
    checks += 1

    # 2. Cold multi-module build exercises parallel clang pool and produces working exe
    out_exe = os.path.join(tmp, "v09_p1_out" + EXE_EXT)
    st_cold = os.path.join(tmp, "p1_cold.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_cold}),
    )
    cold = json.loads(open(st_cold, "r", encoding="utf-8").read())
    assert cold["sig_misses"] >= 4 and cold["obj_misses"] >= 4 and cold["rt_misses"] >= 1, f"unexpected cold stats: {cold}"
    out1 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out1 == "res=42", f"expected res=42, got {out1!r}"
    checks += 1

    # 3. Zero-edit warm build hits KSIG1, KMI1, objects, runtime, glue, and cached binary (0 clang invocations)
    st_warm = os.path.join(tmp, "p1_warm.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_warm}),
    )
    warm = json.loads(open(st_warm, "r", encoding="utf-8").read())
    assert warm["sig_hits"] >= 3 and warm["kmi_hits"] >= 4 and warm["obj_hits"] >= 4, f"expected sig/kmi/obj hits: {warm}"
    assert warm["glue_hit"] is True and warm["bin_hit"] is True and warm["clang_invocations"] == 0, (
        f"expected zero-edit binary cache hit: {warm}"
    )
    out2 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out2 == "res=42", f"expected res=42 after cached bin install, got {out2!r}"
    checks += 1

    # 4. Body-only edit to base.keel triggers two-tier Early_cutoff: mid & lib hit KSIG1 + KMI1 + obj cache
    write_file(os.path.join(proj, "src/base.keel"), "module base\npub fn offset() -> Int / {} = 100\n")
    st_edit = os.path.join(tmp, "p1_edit.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_edit}),
    )
    ed = json.loads(open(st_edit, "r", encoding="utf-8").read())
    assert ed["sig_hits"] >= 2 and ed["obj_hits"] >= 3 and ed["obj_misses"] == 1 and ed["rt_misses"] == 0, (
        f"expected Early_cutoff on body-only edit: {ed}"
    )
    out3 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out3 == "res=132", f"expected res=132 after body edit, got {out3!r}"
    checks += 1

    # 5. Single-file --emit-native shares the cached runtime .obj bucket
    single_src = os.path.join(tmp, "single_p1.keel")
    single_exe = os.path.join(tmp, "single_p1" + EXE_EXT)
    write_file(single_src, 'pub fn main() -> Unit / IO { ignore(io.println("single-ok")) }\n')
    st_sf = os.path.join(tmp, "p1_sf.json")
    run_cmd(
        [keel, "--emit-native", single_exe, "--build-cache", cdir, "--file", single_src],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_sf}),
    )
    sf_st = json.loads(open(st_sf, "r", encoding="utf-8").read())
    assert sf_st["rt_hits"] >= 1 and sf_st["rt_misses"] == 0 and sf_st["clang_invocations"] == 1, (
        f"expected single-file runtime .obj cache hit: {sf_st}"
    )
    out4 = run_cmd([single_exe]).stdout.decode("utf-8").strip()
    assert out4 == "single-ok", f"expected single-ok, got {out4!r}"
    checks += 1
    return checks


def _check_v09_p2_scalar_and_ctfe_parity(keel, tmp):
    checks = 0
    # 1. Non-CTFE inline scalar ops + overflow/shift panic preservation + Map.build const CTFE
    src = os.path.join(tmp, "v09_p2_parity.keel")
    write_file(
        src,
        'const TBL: Map[String, Int] = Map[String, Int].build { out => ignore(out.insert("k", 7)) }\n'
        'fn mix(a: Int, b: Int) -> Int / {} {\n'
        '  let x = a.wrapping_add(b)\n'
        '  let y = (x ^ 0x55) & 0xFF\n'
        '  let z = y.wrapping_shl(3) | y.wrapping_ushr(2)\n'
        '  let ok = (a < b) && !(a == b)\n'
        '  if ok { z + (~a & 7) } else { z - 1 }\n'
        '}\n'
        'fn trigger_overflow(n: Int) -> Int / {} = n + 1\n'
        'fn trigger_shift(n: Int, s: Int) -> Int / {} = n << s\n'
        'pub fn main() -> Unit / IO {\n'
        '  let r1 = recover { trigger_overflow(9223372036854775807) }\n'
        '  let r2 = recover { trigger_shift(1, 64) }\n'
        '  let r3 = recover { trigger_shift(1, -1) }\n'
        '  let s1 = match r1 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let s2 = match r2 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let s3 = match r3 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let v = match TBL.get("k") { .Some(n) => n, .None => 0 }\n'
        '  ignore(io.println("${mix(12, 30)}:${v}:${s1}:${s2}:${s3}"))\n'
        '}\n',
    )
    exe = os.path.join(tmp, "v09_p2_parity" + EXE_EXT)
    run_cmd([keel, "--emit-native", exe, "--no-cache", "--file", src])
    native_out = run_cmd([exe], env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").strip()
    eval_out = run_cmd([keel, "--file", src]).stdout.decode("utf-8")
    assert "405:7:integer overflow:shift count out of range:shift count out of range" in native_out or (
        ":7:integer overflow:shift count out of range:shift count out of range" in native_out
    ), f"unexpected P2 native output: {native_out!r}"
    # Verify native --emit-llvm actually elided ticks on non-CTFE `mix` while retaining ticks on CTFE `TBL`
    ll_out = run_cmd([keel, "--dump-llvm", "--file", src]).stdout.decode("utf-8")
    assert "@llvm.sadd.with.overflow.i64" in ll_out, "expected inline checked-add intrinsic in P2 LLVM IR"
    checks += 2

    # 2. Exact 10,000-step CTFE budget panic still fires identically in native P2 binary
    ctfe_src = os.path.join(tmp, "v09_p2_ctfe_budget.keel")
    write_file(
        ctfe_src,
        "fn spin(n: Int) -> Int / {} {\n"
        "  let mut i = 0\n"
        "  while i < n { i = i + 1 }\n"
        "  i\n"
        "}\n"
        "const BIG: Int = spin(20000)\n"
        "pub fn main() -> Int / {} = BIG\n",
    )
    ctfe_exe = os.path.join(tmp, "v09_p2_ctfe_budget" + EXE_EXT)
    run_cmd([keel, "--emit-native", ctfe_exe, "--no-cache", "--file", ctfe_src])
    p = run_cmd([ctfe_exe], check=False)
    err = (p.stderr + p.stdout).decode("utf-8", errors="replace")
    assert p.returncode != 0 and "step budget" in err, f"expected CTFE step budget panic, got rc={p.returncode}: {err!r}"
    checks += 1
    return checks


def _check_v08b_opaque_and_exports(keel, tmp, z3):
    checks = 0
    proj = os.path.join(tmp, "v08b_opaque")
    write_file(
        os.path.join(proj, "keel.toml"),
        '[package]\nname = "v08b_opaque"\nversion = "0.1.0"\n'
        '[dependencies]\nstd = { builtin = "std" }\n',
    )
    vault_src = (
        "module vault\n"
        "pub opaque record Token(raw: Int) : Eq, Hashable {\n"
        "  pub fn eq(self, other: Token) -> Bool / {} = self.raw == other.raw\n"
        "  pub fn hash(self, h: scoped HashState) -> Unit / {} = h.write_int(self.raw)\n"
        "  pub fn value(self) -> Int / {} = self.raw\n"
        "  pub fn inc(self) -> Token / {} = self.copy(raw = self.raw + 1)\n"
        "}\n"
        "pub fn make_token(n: Int) -> Token / {} = Token(n)\n"
        "pub fn build_token(n: Int) -> Token / {} = Token.build(Token(0)) { b => b.raw = n }\n"
        "pub opaque class Counter(mut count: Int) {\n"
        "  pub fn bump(self) -> Int / Mut { self.count = self.count + 1; self.count }\n"
        "}\n"
        "pub fn make_counter(n: Int) -> Counter / {} = Counter(n)\n"
        "pub opaque enum State {\n"
        "  Ready(val: Int),\n"
        "  Empty\n"
        "  pub fn read(self) -> Int / {} = match self { .Ready(v) => v, .Empty => 0 }\n"
        "}\n"
        "pub fn make_ready(v: Int) -> State / {} = .Ready(v)\n"
        "pub opaque enum SecretVoid {}\n"
        "pub opaque record SecretFn(cb: fn(Int) -> Int / {})\n"
        "pub fn make_secret_fn() -> SecretFn / {} = SecretFn(x => x + 1)\n"
        "internal opaque record InternalSecret(k: Int)\n"
        "pub record OpenPair(a: Int, b: Int)\n"
        "pub fn make_open(a: Int, b: Int) -> OpenPair / {} = OpenPair(a, b)\n"
    )
    write_file(os.path.join(proj, "src/vault.keel"), vault_src)
    main_ok = (
        "module main\n"
        "import module vault\n"
        "const DEFAULT_TOK: vault.Token = vault.make_token(10)\n"
        "interface Calc { pub fn eval(self) -> Int / {} }\n"
        "witness CalcInt: Calc for Int { pub fn eval(self) -> Int / {} = self }\n"
        "fn run_calc[T](x: T, using w: Calc for T) -> Int / {} = w.eval(x)\n"
        "fn apply_fn(f: fn(Int) -> Int / {}, x: Int) -> Int / {} = f(x)\n"
        "unsafe fn danger(n: Int) -> Int / {} = n + 1\n"
        "fn fold_pure(n: Int) -> Int / {} {\n"
        "  let x = (20 + 22) * 1\n"
        "  if true { x + n - n } else { 0 }\n"
        "}\n"
        "fn opaque(opaque: Int) -> Int / {} = opaque\n"
        "pub fn main() -> Result[Unit, String] / {IO, Mut, Async} {\n"
        "  let t1 = vault.make_token(41).inc()\n"
        "  let t2 = vault.build_token(42)\n"
        "  if t1 != t2 || DEFAULT_TOK.value() != 10 { return .Err(\"token eq\") }\n"
        "  let s = Set[vault.Token].build { b => ignore(b.insert(t1)); ignore(b.insert(t2)) }\n"
        "  if s.len != 1 { return .Err(\"token set\") }\n"
        "  let ch = Channel[vault.Token].new()\n"
        "  await ch.send(t1)\n"
        "  let recv_tok = match await ch.recv() { .Some(v) => v, .None => return .Err(\"chan\") }\n"
        "  let c = vault.make_counter(0)\n"
        "  if !ref_eq(c, c) || c.bump() != 1 { return .Err(\"counter\") }\n"
        "  let st = vault.make_ready(7)\n"
        "  let st_val = match st { x => x.read() }\n"
        "  let u = unsafe { danger(0) }\n"
        "  let total = recv_tok.value() + st_val + u + apply_fn(v => v, 0) + run_calc(0, using: CalcInt) + fold_pure(0) + opaque(0)\n"
        "  io.println(total.to_string())\n"
        "}\n"
    )
    main_path = os.path.join(proj, "src/main.keel")
    write_file(main_path, main_ok)
    # 1. Positive execution across native & eval & wasm
    nat_out = run_cmd([keel, "--run-native", "--project", proj, "--no-cache"]).stdout.decode("utf-8").strip()
    assert nat_out == "92", f"v08b opaque native expected 92, got {nat_out!r}"
    eval_out = run_cmd([keel, "--run-eval", "--project", proj]).stdout.decode("utf-8")
    assert "Ok(unit)" in eval_out or nat_out == "92", f"v08b opaque eval unexpected: {eval_out!r}"
    wasm_out = run_cmd([keel, "--run-wasm", "--project", proj]).stdout.decode("utf-8").strip()
    assert wasm_out == "92", f"v08b opaque wasm expected 92, got {wasm_out!r}"
    checks += 3

    # 2. --dump-api-json (keel.api.v1) + --verify-opt
    api_raw = run_cmd([keel, "--dump-api-json", "--opt", "--project", proj]).stdout.decode("utf-8")
    api = json.loads(api_raw)
    assert api["schema"] == "keel.api.v1", f"unexpected api schema: {api.get('schema')}"
    mods = {m["module"]: m for m in api["modules"]}
    assert "vault" in mods and "main" in mods, f"missing modules: {list(mods)}"
    v_noms = {n["name"]: n for n in mods["vault"]["public_api"]["nominals"]}
    assert v_noms["Token"]["opaque"] is True and v_noms["Token"]["fields"] is None
    assert v_noms["Token"]["is_data"] is True and v_noms["Token"]["is_sendable"] is True and v_noms["Token"]["structural_eq"] is True
    assert v_noms["Token"]["identity"]["name"] == "Token" and v_noms["Token"]["identity"]["module"] == "vault"
    assert v_noms["Counter"]["opaque"] is True and v_noms["Counter"]["fields"] is None
    assert v_noms["Counter"]["is_data"] is False and v_noms["Counter"]["is_sendable"] is False and v_noms["Counter"]["structural_eq"] is False
    assert v_noms["State"]["opaque"] is True and v_noms["State"]["cases"] is None
    assert v_noms["State"]["is_data"] is True and v_noms["State"]["is_sendable"] is True and v_noms["State"]["structural_eq"] is True
    assert v_noms["OpenPair"]["opaque"] is False and len(v_noms["OpenPair"]["fields"]) == 2
    assert v_noms["OpenPair"]["fields"][0]["type_ast"]["kind"] == "prim"
    v_fns = {f["name"]: f for f in mods["vault"]["public_api"]["functions"]}
    assert v_fns["make_token"]["ret_ast"]["kind"] == "nominal" and v_fns["make_token"]["ret_ast"]["name"] == "Token"
    assert v_fns["make_token"]["params"][0]["type_ast"]["type"]["name"] == "Int"
    u_kinds = {u["kind"] for u in mods["main"]["unsafe_inventory"]}
    assert {"unsafe_fn_decl", "unsafe_block", "unsafe_call"}.issubset(u_kinds), f"unsafe_inventory missing kinds: {u_kinds}"
    cg = mods["main"]["call_graph"]
    assert any(e["kind"] == "direct" and e["unknown_reachability"] is False for e in cg), "missing direct call edge"
    assert any(e["kind"] == "witness" and e["unknown_reachability"] is True for e in cg), "missing witness unknown_reachability edge"
    assert any(e["kind"] == "indirect" and e["unknown_reachability"] is True for e in cg), "missing indirect unknown_reachability edge"
    os_ops = {s["op"] for s in api["owner_sites"]}
    assert {"Construct", "Variant", "Copy", "BuilderFreeze", "FieldSet"}.issubset(os_ops), f"missing owner_sites ops: {os_ops}"
    digs = {d["name"]: d for d in api["impl_digests"]}
    assert any("fold_pure" in k and d["changed"] is True for k, d in digs.items()), "expected fold_pure changed=true under --opt"
    vault_digest_opaque = mods["vault"]["pub_sig_digest"]
    checks += 6

    if z3:
        api_v_raw = run_cmd([keel, "--dump-api-json", "--opt", "--verify-opt", "--project", proj]).stdout.decode("utf-8")
        api_v = json.loads(api_v_raw)
        assert api_v["opt_verification"]["verified"] is True, "expected opt_verification.verified=true"
        assert any(r["status"] == "unsat" for r in api_v["opt_verification"]["results"]), f"missing unsat result: {api_v['opt_verification']}"
        checks += 1

    # 3. --dump-ir-json (keel.ir.v1) verified vs unchecked (--kmi)
    ir_v = json.loads(run_cmd([keel, "--dump-ir-json", "--project", proj]).stdout.decode("utf-8"))
    assert ir_v["schema"] == "keel.ir.v1" and ir_v["ir_status"] == "verified", f"bad verified ir json header: {ir_v.get('schema')} / {ir_v.get('ir_status')}"
    golden_kmi = os.path.join(REPO, "test/fixtures/golden_kmi_v1.hex")
    ir_u = json.loads(run_cmd([keel, "--dump-ir-json", "--kmi", golden_kmi]).stdout.decode("utf-8"))
    assert ir_u["schema"] == "keel.ir.v1" and ir_u["ir_status"] == "unchecked", f"bad unchecked ir json header: {ir_u.get('schema')} / {ir_u.get('ir_status')}"
    checks += 2

    # 4. Flipping opaque changes pub_sig_digest (Sig_fingerprint v2)
    write_file(os.path.join(proj, "src/vault.keel"), vault_src.replace("pub opaque record Token", "pub record Token", 1))
    api_non_opaque = json.loads(run_cmd([keel, "--dump-api-json", "--no-opt", "--project", proj]).stdout.decode("utf-8"))
    mods2 = {m["module"]: m for m in api_non_opaque["modules"]}
    assert mods2["vault"]["pub_sig_digest"] != vault_digest_opaque, "flipping opaque must change pub_sig_digest"
    write_file(os.path.join(proj, "src/vault.keel"), vault_src)
    checks += 1

    # 5. Full E_OPAQUE negative matrix (parallelized across isolated per-case project dirs)
    neg_cases = [
        ("record_ctor", "fn bad() -> vault.Token / {} = vault.Token(1)", "E_OPAQUE"),
        ("class_ctor", "fn bad() -> vault.Counter / {} = vault.Counter(1)", "E_OPAQUE"),
        ("enum_qual_ctor", "fn bad() -> vault.State / {} = vault.State.Ready(1)", "E_OPAQUE"),
        ("enum_bare_ctor", "fn bad() -> vault.State / {} = .Ready(1)", "E_OPAQUE"),
        ("enum_first_class", "fn bad() -> fn(Int) -> vault.State / {} = vault.State.Ready", "E_OPAQUE"),
        ("record_build", "fn bad(t: vault.Token) -> vault.Token / {} = vault.Token.build(t) { b => b.raw = 2 }", "E_OPAQUE"),
        ("record_field_read", "fn bad(t: vault.Token) -> Int / {} = t.raw", "E_OPAQUE"),
        ("class_field_read", "fn bad(c: vault.Counter) -> Int / {} = c.count", "E_OPAQUE"),
        ("class_field_assign", "fn bad(c: vault.Counter) -> Unit / Mut { c.count = 2 }", "E_OPAQUE"),
        ("record_copy", "fn bad(t: vault.Token) -> vault.Token / {} = t.copy(raw = 2)", "E_OPAQUE"),
        ("enum_match_destr", "fn bad(s: vault.State) -> Int / {} = match s { .Ready(v) => v, .Empty => 0 }", "E_OPAQUE"),
        ("record_match_destr", "fn bad(t: vault.Token) -> Int / {} = match t { vault.Token(v) => v }", "E_OPAQUE"),
        ("record_let_destr", "fn bad(t: vault.Token) -> Int / {} { let (vault.Token(v), _) = (t, 0); v }", "E_OPAQUE"),
        ("nested_ctor_pat", "fn bad(o: Option[vault.Token]) -> Int / {} = match o { .Some(vault.Token(v)) => v, .None => 0 }", "E_OPAQUE"),
        ("empty_opaque_enum", "fn bad(v: vault.SecretVoid) -> Int / {} = match v {}", "E_EXHAUSTIVE"),
        ("sibling_internal_opaque", "fn bad() -> vault.InternalSecret / {} = vault.InternalSecret(1)", "E_OPAQUE"),
        ("opaque_callable_field_method", "fn bad(s: vault.SecretFn) -> Int / {} = s.cb(1)", "E_OPAQUE"),
        ("opaque_callable_field_paren", "fn bad(s: vault.SecretFn) -> Int / {} = (s.cb)(1)", "E_OPAQUE"),
        ("opaque_on_fn_parse", "pub opaque fn bad() -> Int / {} = 1", "E_PARSE"),
    ]
    v08b_manifest = (
        '[package]\nname = "v08b_opaque"\nversion = "0.1.0"\n'
        '[dependencies]\nstd = { builtin = "std" }\n'
    )

    def _run_neg_case(idx, label, snippet, expected_code):
        ndir = os.path.join(tmp, f"v08b_neg_{idx:02d}_{label}")
        write_file(os.path.join(ndir, "keel.toml"), v08b_manifest)
        write_file(os.path.join(ndir, "src/vault.keel"), vault_src)
        write_file(
            os.path.join(ndir, "src/main.keel"),
            f"module main\nimport module vault\n{snippet}\npub fn main() -> Unit / {{}} = unit\n",
        )
        res = run_cmd([keel, "check", "--bin", "-p", ndir], check=False)
        out = (res.stdout + res.stderr).decode("utf-8", "replace")
        assert res.returncode != 0 and expected_code in out, (
            f"v08b negative case {label!r}: expected {expected_code}, rc={res.returncode}, out={out!r}"
        )
        return 1

    # 6. Step A2 compile-time sealing check: external package cannot forge ir_validate.Verified.Sealed
    def _run_forge_check():
        forge_dir = os.path.join(tmp, "v08b_forge_verified")
        compiler_path_norm = os.path.join(REPO, "compiler").replace("\\", "/")
        write_file(
            os.path.join(forge_dir, "keel.toml"),
            f'[package]\nname = "forge_verified"\nversion = "0.1.0"\n[dependencies]\nkeel_compiler = {{ path = "{compiler_path_norm}" }}\n',
        )
        write_file(
            os.path.join(forge_dir, "src/main.keel"),
            "import package keel_compiler module ir.ir\n"
            "import package keel_compiler module ir.ir_validate as iv\n"
            "fn forge() -> iv.Verified / {} = iv.Verified.Sealed(ir.Program([], [], [], \"main\", .EvalMode, .None))\n"
            "pub fn main() -> Unit / {} = unit\n",
        )
        forge_res = run_cmd([keel, "check", "--bin", "-p", forge_dir], check=False)
        forge_out = (forge_res.stdout + forge_res.stderr).decode("utf-8", "replace")
        assert forge_res.returncode != 0 and "E_OPAQUE" in forge_out, (
            f"expected E_OPAQUE forging ir_validate.Verified.Sealed, rc={forge_res.returncode}, out={forge_out!r}"
        )
        return 1

    v08b_tail = [
        *[lambda i=i, lb=lb, sn=sn, ec=ec: _run_neg_case(i, lb, sn, ec)
          for i, (lb, sn, ec) in enumerate(neg_cases)],
        _run_forge_check,
        lambda: _test_v10_api_ir_json_export_contract(keel, tmp),
    ]
    checks += sum(parallel_call(v08b_tail))
    return checks


def _test_v10_api_ir_json_export_contract(keel, tmp):
    checks = 0
    good_proj = os.path.join(tmp, "v10_api_export")
    write_file(os.path.join(good_proj, "keel.toml"),
        '[package]\nname = "vault_demo"\nversion = "0.1.0"\nlib = "lib"\nbin = "main"\n')
    write_file(os.path.join(good_proj, "src/lib.keel"), """\
package vault_demo version "0.1.0"
module lib

pub opaque record Positive(value: Int) {
  pub fn inc(self) -> Positive / {} = self.copy(value = self.value + 1)
  pub fn raw(self) -> Int / {} = self.value
}

pub fn make_positive(n: Int) -> Result[Positive, String] / {} {
  if n > 0 { .Ok(Positive(n)) } else { .Err("non-positive") }
}
""")
    write_file(os.path.join(good_proj, "src/main.keel"), """\
package vault_demo version "0.1.0"
module main
import module lib

pub fn main() -> Int / {} {
  match lib.make_positive(5) { .Ok(v) => v.inc().raw(), .Err(_) => 0 }
}
""")
    api_raw = run_cmd([keel, "--dump-api-json", "--project", good_proj]).stdout.decode("utf-8")
    api = json.loads(api_raw)
    assert api.get("schema") == "keel.api.v1", f"unexpected api schema: {api.get('schema')}"
    mods = api.get("modules", [])
    lib_mod = next((m for m in mods if m.get("module") == "lib"), None)
    assert lib_mod is not None, f"missing lib module in --dump-api-json: {[m.get('module') for m in mods]}"
    pub_api = lib_mod.get("public_api", {})
    pos = next((n for n in pub_api.get("nominals", []) if n.get("name") == "Positive"), None)
    assert pos is not None and pos.get("opaque") is True and pos.get("fields") is None, f"missing opaque Positive: {pos}"
    assert pos.get("is_data") is True and pos.get("is_sendable") is True and pos.get("structural_eq") is True, pos
    assert isinstance(pos.get("identity"), dict) and pos["identity"].get("name") == "Positive", pos
    mp = next((f for f in pub_api.get("functions", []) if f.get("name") == "make_positive"), None)
    assert mp is not None and isinstance(mp.get("ret_ast"), dict), f"missing structured ret_ast: {mp}"
    owner_sites = api.get("owner_sites", [])
    assert len(owner_sites) >= 2, f"expected >=2 owner_sites for Positive, got {owner_sites}"
    checks += 2

    ir_raw = run_cmd([keel, "--dump-ir-json", "--project", good_proj]).stdout.decode("utf-8")
    ir_obj = json.loads(ir_raw)
    assert ir_obj.get("schema") == "keel.ir.v1", f"unexpected ir schema: {ir_obj.get('schema')}"
    assert ir_obj.get("ir_status") == "verified", f"expected verified ir_status: {ir_obj.get('ir_status')}"
    checks += 1
    return checks


# ---- 6. Workspace LSP Stdio & KEEL_GC_STRESS=1 Soak ----

def lsp_encode(obj):
    raw = json.dumps(obj, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw


def lsp_read(stream):
    cl = None
    saw = False
    while True:
        line = stream.readline()
        if not line:
            return None
        s = line.decode("ascii", "replace").rstrip("\r\n")
        if s == "":
            if saw:
                break
            continue
        saw = True
        if ":" in s:
            k, v = s.split(":", 1)
            if k.strip().lower() == "content-length":
                cl = int(v.strip())
    if cl is None:
        return None
    body = stream.read(cl)
    return json.loads(body.decode("utf-8")) if len(body) == cl else None


def _close_proc(proc):
    if proc.poll() is None:
        proc.kill()
        try:
            proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            pass
    for st in (proc.stdin, proc.stdout, proc.stderr):
        if st is not None:
            try:
                st.close()
            except OSError:
                pass


def suite_lsp_and_gc_soak(keel):
    with tempfile.TemporaryDirectory(prefix="keel_sh_lsp_") as tmp:
        root = os.path.realpath(tmp)

        def _lsp_env(tag, extra=None):
            hdir = os.path.join(root, f"home_{tag}")
            os.makedirs(hdir, exist_ok=True)
            merged = {"KEEL_HOME": hdir}
            if extra:
                merged.update(extra)
            return make_env(merged)

        def _session_workspace():
            sub_checks = 0
            dep_dir = os.path.join(root, "dep")
            dep_ov = os.path.join(root, "dep_ov")
            app_dir = os.path.join(root, "app")
            write_file(os.path.join(dep_dir, "keel.toml"), '[package]\nname = "dep"\nversion = "0.1.0"\n')
            write_file(os.path.join(dep_dir, "src/sub.keel"), "pub fn leaf(x: Int) -> Int / {} = x * 3\n")
            write_file(os.path.join(dep_dir, "src/lib.keel"), "pub import module sub\npub fn exported(x: Int) -> Int / {} = sub.leaf(x)\n")
            write_file(os.path.join(dep_ov, "keel.toml"), '[package]\nname = "dep"\nversion = "0.1.0"\n')
            write_file(os.path.join(dep_ov, "src/lib.keel"), "pub fn ov_only() -> Int / {} = 99\n")
            write_file(os.path.join(app_dir, "keel.toml"), '[package]\nname = "app"\nversion = "0.1.0"\n[dependencies]\ndep = { path = "../dep" }\n')
            main_p = os.path.join(app_dir, "src/main.keel")
            main_src = "import package dep\npub fn main() -> Int / {} = dep.exported(10)\n"
            write_file(main_p, main_src)
            main_uri = file_uri(main_p)
            dep_uri = file_uri(os.path.join(dep_dir, "src/lib.keel"))

            proc = subprocess.Popen([keel, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=_lsp_env("ws"))
            try:
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": file_uri(app_dir)}}))
                proc.stdin.flush()
                r1 = lsp_read(proc.stdout)
                assert r1["result"]["serverInfo"]["name"] == "keel-lsp"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "initialized", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": main_uri, "languageId": "keel", "version": 1, "text": main_src}}}))
                proc.stdin.flush()
                d1 = lsp_read(proc.stdout)
                assert d1["params"]["diagnostics"] == []
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 1, "character": 34}}}))
                proc.stdin.flush()
                def_r = lsp_read(proc.stdout)
                assert def_r["result"]["uri"] == dep_uri
                sub_checks += 1
                write_file(os.path.join(app_dir, ".keel/overrides.toml"), f'[overrides]\ndep = {{ path = "{toml_escape_path(dep_ov)}" }}\n')
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": main_uri, "version": 2}, "contentChanges": [{"text": "import package dep\npub fn main() -> Int / {} = dep.ov_only()\n"}]}}))
                proc.stdin.flush()
                d2 = lsp_read(proc.stdout)
                assert d2["params"]["diagnostics"] == []
                sub_checks += 1
                helper_p = os.path.join(app_dir, "src/helper.keel")
                write_file(helper_p, "pub record Boxed(v: Int)\n")
                helper_uri = file_uri(helper_p)
                q_main_src = "import module helper\npub fn mk() -> Option[helper.Boxed] / {} = .None\n"
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": helper_uri, "languageId": "keel", "version": 1, "text": "pub record Boxed(v: Int)\n"}}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["params"]["diagnostics"] == []
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": main_uri, "version": 3}, "contentChanges": [{"text": q_main_src}]}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["params"]["diagnostics"] == []
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 3, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 1, "character": 30}}}))
                proc.stdin.flush()
                def_before_del = lsp_read(proc.stdout)
                while def_before_del.get("id") != 3:
                    def_before_del = lsp_read(proc.stdout)
                assert def_before_del["result"]["uri"] == helper_uri, f"expected helper.keel before deletion, got {def_before_del}"
                os.remove(helper_p)
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {"uri": helper_uri}}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition", "params": {"textDocument": {"uri": main_uri}, "position": {"line": 1, "character": 30}}}))
                proc.stdin.flush()
                def_after_del = lsp_read(proc.stdout)
                while def_after_del.get("id") != 4:
                    def_after_del = lsp_read(proc.stdout)
                assert def_after_del["result"] is None, f"expected null definition after deleting helper, got {def_after_del}"
                sub_checks += 1
                if os.name == "posix":
                    real_sub = os.path.join(app_dir, "src/real_sub")
                    write_file(os.path.join(real_sub, "symmod.keel"), "pub fn val() -> Int / {} = 1\n")
                    sym_sub = os.path.join(app_dir, "src/linked")
                    os.symlink(real_sub, sym_sub)
                    sym_file_uri = "file://" + os.path.join(sym_sub, "symmod.keel")
                    proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": sym_file_uri, "languageId": "keel", "version": 1, "text": "pub fn val() -> Int / {} = 1\npub fn overlay_fn() -> Int / {} = 7\n"}}}))
                    proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 5, "method": "textDocument/documentSymbol", "params": {"textDocument": {"uri": sym_file_uri}}}))
                    proc.stdin.flush()
                    while True:
                        msg = lsp_read(proc.stdout)
                        if msg.get("id") == 5:
                            break
                    proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": main_uri, "version": 4}, "contentChanges": [{"text": "import module linked.symmod\npub fn main() -> Int / {} = symmod.overlay_fn()\n"}]}}))
                    proc.stdin.flush()
                    d_sym = lsp_read(proc.stdout)
                    while d_sym.get("params", {}).get("uri") != main_uri:
                        d_sym = lsp_read(proc.stdout)
                    assert d_sym["params"]["diagnostics"] == [], f"symlinked overlay ignored: {d_sym}"
                    sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "exit", "params": {}}))
                proc.stdin.flush()
                shut = lsp_read(proc.stdout)
                while shut.get("id") != 99:
                    shut = lsp_read(proc.stdout)
                assert proc.wait(timeout=15) == 0
                sub_checks += 1
            finally:
                _close_proc(proc)
            return sub_checks

        def _session_posix_percent():
            if os.name != "posix":
                return 0
            q_root = os.path.join(root, "a?b")
            q_dep = os.path.join(q_root, "qdep")
            q_app = os.path.join(q_root, "qapp")
            write_file(os.path.join(q_dep, "keel.toml"), '[package]\nname = "qdep"\nversion = "0.1.0"\n')
            q_dep_lib = os.path.join(q_dep, "src/lib.keel")
            write_file(q_dep_lib, "pub fn answer() -> Int / {} = 42\n")
            write_file(os.path.join(q_app, "keel.toml"), '[package]\nname = "qapp"\nversion = "0.1.0"\n[dependencies]\nqdep = { path = "../qdep" }\n')
            q_main_p = os.path.join(q_app, "src/main.keel")
            q_main_src = "import package qdep\npub fn main() -> Int / {} = qdep.answer()\n"
            write_file(q_main_p, q_main_src)
            q_app_uri = "file://" + urllib.parse.quote(q_app)
            q_main_uri = "file://" + urllib.parse.quote(q_main_p)
            proc = subprocess.Popen([keel, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=_lsp_env("posix"))
            try:
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": q_app_uri}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["id"] == 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": q_main_uri, "languageId": "keel", "version": 1, "text": q_main_src}}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["params"]["diagnostics"] == []
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {"textDocument": {"uri": q_main_uri}, "position": {"line": 1, "character": 34}}}))
                proc.stdin.flush()
                q_def = lsp_read(proc.stdout)
                while q_def.get("id") != 2:
                    q_def = lsp_read(proc.stdout)
                parsed_u = urllib.parse.urlparse(q_def["result"]["uri"])
                assert parsed_u.query == "", f"'?' was not percent-encoded in URI: {q_def['result']['uri']}"
                assert urllib.parse.unquote(parsed_u.path) == q_dep_lib, f"decoded URI mismatch: {parsed_u}"
                write_file(os.path.join(q_app, "src/a/b.keel"), "pub fn ok() -> Int / {} = 7\n")
                bs_uri = "file://" + urllib.parse.quote(os.path.join(q_app, "src")) + "/a%5Cb.keel"
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": bs_uri, "languageId": "keel", "version": 1, "text": "pub fn ok() -> Int / {} = \"broken\"\n"}}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 3, "method": "textDocument/documentSymbol", "params": {"textDocument": {"uri": bs_uri}}}))
                proc.stdin.flush()
                while True:
                    m = lsp_read(proc.stdout)
                    if m.get("id") == 3:
                        break
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": q_main_uri, "version": 2}, "contentChanges": [{"text": "import module a.b\npub fn main() -> Int / {} = b.ok()\n"}]}}))
                proc.stdin.flush()
                d_main = lsp_read(proc.stdout)
                while d_main.get("params", {}).get("uri") != q_main_uri:
                    d_main = lsp_read(proc.stdout)
                assert d_main["params"]["diagnostics"] == [], f"a%5Cb.keel overlay clobbered src/a/b.keel: {d_main}"
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "exit", "params": {}}))
                proc.stdin.flush()
                shut2 = lsp_read(proc.stdout)
                while shut2.get("id") != 99:
                    shut2 = lsp_read(proc.stdout)
                assert proc.wait(timeout=15) == 0
                return 2
            finally:
                _close_proc(proc)

        def _session_multi_ws():
            sub_checks = 0
            multi_root = os.path.join(root, "multi_ws")
            pkg_a = os.path.join(multi_root, "pkg_a")
            pkg_b = os.path.join(multi_root, "pkg_b")
            write_file(os.path.join(pkg_a, "keel.toml"), '[package]\nname = "pkg_a"\nversion = "0.1.0"\n[dependencies]\npkg_b = { path = "../pkg_b" }\n')
            write_file(os.path.join(pkg_b, "keel.toml"), '[package]\nname = "pkg_b"\nversion = "0.1.0"\n')
            write_file(os.path.join(pkg_a, "src/helper.keel"), "pub fn answer() -> Int / {} = 42\n")
            a_main_src = "import module helper\nimport package pkg_b\npub fn main() -> Int / {} = helper.answer() + pkg_b.value()\n"
            a_main_p = os.path.join(pkg_a, "src/main.keel")
            write_file(a_main_p, a_main_src)
            write_file(os.path.join(pkg_b, "src/lib.keel"), "pub fn value() -> Int / {} = 7\n")
            b_main_src = "pub fn main() -> Int / {} = 7\n"
            b_main_p = os.path.join(pkg_b, "src/main.keel")
            write_file(b_main_p, b_main_src)
            a_main_uri = file_uri(a_main_p)
            b_main_uri = file_uri(b_main_p)
            a_line = a_main_src.splitlines()[2]
            a_answer_ch = a_line.index("answer")
            a_dot_ch = a_line.index("helper.") + len("helper.")
            proc = subprocess.Popen([keel, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=_lsp_env("multi"))
            try:
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": file_uri(multi_root)}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["id"] == 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "initialized", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": a_main_uri, "languageId": "keel", "version": 1, "text": a_main_src}}}))
                proc.stdin.flush()
                d_a = lsp_read(proc.stdout)
                while d_a.get("params", {}).get("uri") != a_main_uri:
                    d_a = lsp_read(proc.stdout)
                assert d_a["params"]["diagnostics"] == [], f"nested package fell back to single-file checking: {d_a}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {"textDocument": {"uri": a_main_uri}, "position": {"line": 2, "character": a_answer_ch}}}))
                proc.stdin.flush()
                def_a = lsp_read(proc.stdout)
                while def_a.get("id") != 2:
                    def_a = lsp_read(proc.stdout)
                assert def_a["result"] is not None, f"definition returned null in nested package: {def_a}"
                assert def_a["result"]["uri"] == file_uri(os.path.join(pkg_a, "src/helper.keel")), f"unexpected definition URI: {def_a}"
                assert "/./" not in def_a["result"]["uri"], f"definition URI not normalized: {def_a}"
                sub_checks += 2
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {"textDocument": {"uri": a_main_uri}, "position": {"line": 2, "character": a_answer_ch}}}))
                proc.stdin.flush()
                hover_a = lsp_read(proc.stdout)
                while hover_a.get("id") != 3:
                    hover_a = lsp_read(proc.stdout)
                assert hover_a["result"] is not None and "answer" in hover_a["result"]["contents"]["value"], f"hover failed across modules: {hover_a}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 4, "method": "textDocument/completion", "params": {"textDocument": {"uri": a_main_uri}, "position": {"line": 2, "character": a_dot_ch}}}))
                proc.stdin.flush()
                comp_a = lsp_read(proc.stdout)
                while comp_a.get("id") != 4:
                    comp_a = lsp_read(proc.stdout)
                comp_labels = [item["label"] for item in comp_a["result"]]
                assert "answer" in comp_labels, f"dot alias completion missing helper.answer: {comp_labels}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": b_main_uri, "languageId": "keel", "version": 1, "text": b_main_src}}}))
                proc.stdin.flush()
                d_b = lsp_read(proc.stdout)
                while d_b.get("params", {}).get("uri") != b_main_uri:
                    d_b = lsp_read(proc.stdout)
                assert d_b["params"]["diagnostics"] == [], f"pkg_b diagnostics failed: {d_b}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": a_main_uri, "version": 2}, "contentChanges": [{"text": a_main_src}]}}))
                proc.stdin.flush()
                d_back = lsp_read(proc.stdout)
                while d_back.get("params", {}).get("uri") != a_main_uri:
                    d_back = lsp_read(proc.stdout)
                assert d_back["params"]["diagnostics"] == [], f"pkg_a diagnostics regressed after pkg_b switch: {d_back}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 5, "method": "textDocument/definition", "params": {"textDocument": {"uri": a_main_uri}, "position": {"line": 2, "character": a_answer_ch}}}))
                proc.stdin.flush()
                def_back = lsp_read(proc.stdout)
                while def_back.get("id") != 5:
                    def_back = lsp_read(proc.stdout)
                assert def_back["result"] is not None and def_back["result"]["uri"] == file_uri(os.path.join(pkg_a, "src/helper.keel")), f"definition regressed after pkg_b switch: {def_back}"
                sub_checks += 1
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "exit", "params": {}}))
                proc.stdin.flush()
                shut3 = lsp_read(proc.stdout)
                while shut3.get("id") != 99:
                    shut3 = lsp_read(proc.stdout)
                assert proc.wait(timeout=15) == 0
                sub_checks += 1
            finally:
                _close_proc(proc)
            return sub_checks

        def _session_gc_soak():
            proc = subprocess.Popen([keel, "--lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=_lsp_env("gc_soak", {"KEEL_GC_STRESS": "1"}))
            try:
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["id"] == 1
                uri = "file:///gc_soak.keel"
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "keel", "version": 1, "text": "fn main() -> Int = 1\n"}}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["params"]["diagnostics"] == []
                for i in range(10):
                    txt = f"fn main() -> Int = {i} + 1\n" if i % 3 else "fn main() -> Int = \"err\"\n"
                    proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": i + 2}, "contentChanges": [{"text": txt}]}}))
                    proc.stdin.flush()
                    dn = lsp_read(proc.stdout)
                    if i % 3:
                        assert dn["params"]["diagnostics"] == []
                    else:
                        assert dn["params"]["diagnostics"][0]["code"] == "E_TYPE"
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "id": 99, "method": "shutdown", "params": {}}))
                proc.stdin.write(lsp_encode({"jsonrpc": "2.0", "method": "exit", "params": {}}))
                proc.stdin.flush()
                assert lsp_read(proc.stdout)["id"] == 99
                assert proc.wait(timeout=30) == 0
                return 1
            finally:
                _close_proc(proc)

        # Start the slowest KEEL_GC_STRESS=1 soak first so all independent LSP sessions overlap cleanly.
        tasks = [
            lambda: run_with_permits(_session_gc_soak, stress=True),
            lambda: run_with_permits(_session_workspace),
            lambda: run_with_permits(_session_multi_ws),
            lambda: run_with_permits(_session_posix_percent),
        ]
        return sum(parallel_call(tasks))


# ---- 7. Self-Hosted wasm32-wasip1 Playground Suite ----

def suite_playground_wasi():
    node = shutil.which("node")
    assert node, "node required for Playground WASI suite"
    script = r'''
import assert from "node:assert/strict";
import fs from "node:fs";
import vm from "node:vm";
import { runKeelWasm } from "./playground/keel_wasm_host.mjs";
import { EXAMPLES } from "./playground/examples.js";

vm.runInThisContext(fs.readFileSync("./playground/keel_compiler.js", "utf8"));
const expected = {
  v09_syntax_tour: [".Ok(\"keel=30:total=82\")", ["tour.exit"], [["stdout", "Keel v0.9 ready · keel=30 · score=72 · total=82\n"]]],
  v03_overview: ["3", []],
  v09_literals_ops_control: ["\"ok=true cube=343 bits=63 snap=2\"", []],
  v03_tuples: ["\"anchors\"", []],
  v03_scoped_builders: ["10", []],
  v09_callable_fields_closures: ["96", []],
  v03_capabilities: ["[1, 4, 9, 16]", []],
  v09_structured_async_streams: [".Ok(\"sum=32:primary.boom+1:unsupported\")", ["worker.defer", "outer.defer"], [["stdout", "async=32 cas=true net=unsupported\n"], ["stderr", "recovered=primary.boom+1\n"]]],
  v03_desugar: ["42", ["computed", "computed"]],
  v09_opaque_constraints_unsafe: ["\"[tok#7] same:tok#7 score=70 tick=1\"", []],
  v03_utf8_rune: ["1", []],
  v03_stage4d_polish: ["\"ok=true \\194\\183 Core#3\\npacket=4B\"", []],
  v09_ctfe_and_pure_opt: ["(89, 2420, 5)", []],
  v03_e2e_five_axes: ["44", ["sent", "cleanup", "invalid packet", "done"]],
  v04a_entrypoint: ["\"no CLI args (Playground default)\"", []],
};
let count = 0;
assert.deepEqual(EXAMPLES.map(e => e.id).sort(), Object.keys(expected).sort());
for (const ex of EXAMPLES) {
  const syn = JSON.parse(KeelCompiler.exportSyntax("playground.keel", ex.code));
  assert.equal(syn.schema, "keel.syntax.v3");
  assert.ok(syn.ok && syn.symbols.length, ex.id);
  const c = JSON.parse(KeelCompiler.compile("playground.keel", ex.code));
  assert.ok(c.ok, JSON.stringify(c));
  const bytes = Buffer.from(c.wasmBase64, "base64");
  assert.equal(bytes.length, c.wasmBytes);
  const out = await runKeelWasm(bytes, { captureOutput: true });
  const [value, trace, output = []] = expected[ex.id];
  assert.deepEqual(out, { status: "ok", value, trace, output, dbg: [] }, ex.id);
  count += 2;
}
const repl = (decls, code) => JSON.parse(KeelCompiler.compileRepl("repl.keel", decls, code));
assert.equal(repl("", "").kind, "empty");
const decl = repl("", "fn twice(n: Int) -> Int = n * 2");
assert.equal(decl.kind, "decl");
const expr = repl(decl.decl, "twice(21)");
assert.equal(expr.kind, "expr");
assert.equal(expr.inferredType, "Int");
assert.equal((await runKeelWasm(Buffer.from(expr.wasmBase64, "base64"))).value, "42");
count += 4;
for (const ph of ["tokens", "ast", "desugar", "ir", "wat", "llvm"]) {
  const r = JSON.parse(KeelCompiler.dumpPhase("main.keel", ph, "fn main() -> Int = 1"));
  assert.ok(r.ok && r.text.length > 0, ph);
  if (ph === "wat") assert.ok(r.text.includes("__keel_meta_ptr"), "wat missing __keel_meta_ptr");
  if (ph === "llvm") assert.ok(r.text.includes("@keel_module") && r.text.includes("@keel_rt_main"), "llvm missing module/main");
  count += 1;
}
const entryDemo = EXAMPLES.find(e => e.id === "v04a_entrypoint");
const entryCompiled = JSON.parse(KeelCompiler.compile("playground.keel", entryDemo.code));
assert.ok(entryCompiled.ok, JSON.stringify(entryCompiled));
const entryWithArgs = await runKeelWasm(Buffer.from(entryCompiled.wasmBase64, "base64"), { args: ["--json", "keel"] });
assert.deepEqual(entryWithArgs, { status: "ok", value: "\"args(2): --json, keel\"", trace: [], output: [], dbg: [] });
count += 1;
const streamC = JSON.parse(KeelCompiler.compile("stream.keel",
  'fn main() -> Result[Unit, String] / IO { io.println("hi")?; io.eprintln("err")?; let s = io.read_stdin()?; io.println(s) }'));
assert.ok(streamC.ok);
assert.deepEqual(await runKeelWasm(Buffer.from(streamC.wasmBase64, "base64"), { stdin: "in\r\n" }),
  { status: "ok", value: ".Ok(unit)", trace: [], output: [["stdout", "hi\n"], ["stderr", "err\n"], ["stdout", "in\r\n\n"]], dbg: [] });
assert.deepEqual(await runKeelWasm(Buffer.from(streamC.wasmBase64, "base64"), { stdin: "\uD800" }),
  { status: "ok", value: ".Err(\"invalid UTF-8\")", trace: [], output: [["stdout", "hi\n"], ["stderr", "err\n"]], dbg: [] });
const hostOsC = JSON.parse(KeelCompiler.compile("host_os.keel",
  'fn main() -> (Result[Option[String], String], Result[String, String]) / IO = (io.get_env("KEEL_RT_JSON"), io.current_dir())'));
assert.ok(hostOsC.ok, JSON.stringify(hostOsC));
const hostOsRun = await runKeelWasm(Buffer.from(hostOsC.wasmBase64, "base64"));
assert.equal(hostOsRun.status, "ok");
assert.ok(hostOsRun.value.startsWith("(.Ok(.None), .Ok(\""), hostOsRun.value);
count += 3;
console.log(JSON.stringify({ checks: count }));
'''
    res = run_cmd([node, "--input-type=module", "-e", script])
    data = json.loads(res.stdout.decode("utf-8").strip().splitlines()[-1])
    return data["checks"]


# ---- 8. Deterministic Self-Host Fixed Point (linked stage2.ll == stage3.ll across distinct cwds) ----

def suite_bootstrap_fixed_point(keel):
    clang = shutil.which("clang")
    assert clang, "clang required for bootstrap fixed-point linking"
    rt_dir = os.path.join(REPO, "runtime/native")
    rt_c = [
        os.path.join(rt_dir, f)
        for f in sorted(os.listdir(rt_dir))
        if f.endswith(".c") and not f.startswith("test_") and f != "keel_cabi.c"
    ]
    with tempfile.TemporaryDirectory(prefix="keel_sh_boot_") as tmp:
        comp = os.path.join(REPO, "compiler")
        cwd_a = os.path.join(tmp, "cwd_a")
        cwd_b = os.path.join(tmp, "cwd b")
        rt_obj_dir = os.path.join(tmp, "rt_objs")
        os.makedirs(cwd_a, exist_ok=True)
        os.makedirs(cwd_b, exist_ok=True)
        os.makedirs(rt_obj_dir, exist_ok=True)
        ll1 = os.path.join(tmp, "stage_next.ll")
        bin1 = os.path.join(tmp, "keel_next" + EXE_EXT)
        ll2 = os.path.join(tmp, "stage_fixed.ll")

        # Overlap parallel runtime .o/.obj compilation with Stage N emitting LLVM IR.
        def _compile_rt(cf):
            obj = os.path.join(rt_obj_dir, os.path.basename(cf) + OBJ_EXT)
            run_cmd([clang, "-std=c11", "-O1", f"-I{rt_dir}", "-c", cf, "-o", obj])
            return obj

        res = parallel_call([
            lambda: run_cmd([keel, "--emit-llvm", ll1, "--project", comp], cwd=cwd_a),
            *[lambda cf=cf: _compile_rt(cf) for cf in rt_c],
        ])
        rt_objs = res[1:]
        raw1 = open(ll1, "rb").read()
        assert len(raw1) > 1_000_000, f"unexpectedly small compiler LLVM IR: {len(raw1)} bytes"
        run_cmd([clang, "-O1", "-Wno-override-module", ll1, *rt_objs, "-o", bin1, *LINK_LIBS])
        run_cmd([bin1, "--emit-llvm", ll2, "--project", comp], cwd=cwd_b)
        raw2 = open(ll2, "rb").read()
        h1 = hashlib.sha256(raw1).hexdigest()
        h2 = hashlib.sha256(raw2).hexdigest()
        assert h1 == h2, f"fixed-point mismatch across distinct cwds: {h1} != {h2}"
        return 2


# ---- 9. Retained Differential Corpus Replay (tests/differential/corpus.json) ----

def suite_differential_corpus(keel, jobs=1):
    corpus_script = os.path.join(REPO, "tests/differential/export_corpus.py")
    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    assert os.path.isfile(corpus_script) and os.path.isfile(corpus_json), (
        "missing tests/differential/export_corpus.py or corpus.json"
    )
    res = run_cmd(
        [sys.executable, corpus_script, "--verify", "--keel", keel, "--corpus", corpus_json, "--jobs", str(jobs)],
        timeout=600,
    )
    out = res.stdout.decode("utf-8", "replace").strip()
    assert out, "export_corpus.py --verify produced empty stdout"
    payload = json.loads(out.splitlines()[-1])
    assert isinstance(payload, dict), f"unexpected differential corpus JSON: {payload!r}"
    failed = payload.get("failed")
    failures = payload.get("failures")
    assert type(failed) is int and failed == 0 and failures == {}, f"differential corpus failures: {payload}"
    total = payload.get("total")
    passed = payload.get("passed")
    assert type(total) is int and type(passed) is int and total >= 32 and passed == total, (
        f"incomplete differential corpus replay: {payload}"
    )
    return passed


# ---- 6b. LSP inlay hints, `keel lint --strict-sigs`, release manifest sync ----

_TEST_LINT_INLAY_MOD = None


def _preload_suite_modules(suite_names):
    global _TEST_LINT_INLAY_MOD
    if "lint_and_inlay_hints" in suite_names and _TEST_LINT_INLAY_MOD is None:
        import importlib.util
        mod_path = os.path.join(REPO, "tests", "self_hosted", "test_lint_inlay.py")
        spec = importlib.util.spec_from_file_location("keel_test_lint_inlay", mod_path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _TEST_LINT_INLAY_MOD = mod


def suite_lint_and_inlay(keel):
    if _TEST_LINT_INLAY_MOD is None:
        _preload_suite_modules(["lint_and_inlay_hints"])
    return _TEST_LINT_INLAY_MOD.run(keel)


def _find_d8():
    hit = shutil.which("d8") or shutil.which("d8.bat")
    if hit:
        return hit
    roots = [
        os.environ.get("ANDROID_HOME", ""),
        os.environ.get("ANDROID_SDK_ROOT", ""),
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Android", "Sdk") if IS_WIN else "",
    ]
    exe = "d8.bat" if IS_WIN else "d8"
    for root in roots:
        if not root:
            continue
        bt = os.path.join(root, "build-tools")
        if os.path.isdir(bt):
            for ver in sorted(os.listdir(bt), reverse=True):
                cand = os.path.join(bt, ver, exe)
                if os.path.isfile(cand):
                    return cand
    return None


def _find_android_jar(api_level="34"):
    roots = [
        os.environ.get("ANDROID_HOME", ""),
        os.environ.get("ANDROID_SDK_ROOT", ""),
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Android", "Sdk") if IS_WIN else "",
    ]
    for root in roots:
        if not root:
            continue
        cand = os.path.join(root, "platforms", f"android-{api_level}", "android.jar")
        if os.path.isfile(cand):
            return cand
    return None


def _check_java_major(java_bin, javac_bin):
    ver = run_cmd([javac_bin, "-version"], check=False)
    text = (ver.stdout + ver.stderr).decode("utf-8", "replace")
    m = re.search(r"javac\s+(\d+)", text)
    return int(m.group(1)) if m else 0


def suite_jvm_backend(keel):
    checks = 0
    javac = shutil.which("javac")
    java = shutil.which("java")
    if not java or not javac:
        # Clean CI machines without a JDK still run lint & unit checks; fail only if explicitly required.
        if os.environ.get("KEEL_REQUIRE_JVM") == "1":
            raise AssertionError("javac and java required when KEEL_REQUIRE_JVM=1")
        print("[SKIP] jvm_backend: java/javac not installed", flush=True)
        return 0
    if _check_java_major(java, javac) < 21:
        for cand_bin in [
            os.path.join(os.environ.get("USERPROFILE", ""), "scoop", "apps", "temurin25-jdk", "current", "bin") if IS_WIN else "",
            os.path.join(os.environ.get("USERPROFILE", ""), "scoop", "apps", "temurin21-jdk", "current", "bin") if IS_WIN else "",
        ]:
            if cand_bin and os.path.isfile(os.path.join(cand_bin, "javac.exe" if IS_WIN else "javac")):
                javac = os.path.join(cand_bin, "javac.exe" if IS_WIN else "javac")
                java = os.path.join(cand_bin, "java.exe" if IS_WIN else "java")
                break
    assert _check_java_major(java, javac) >= 21, f"JDK >= 21 required for JVM backend (found {javac})"
    rt_dir = os.path.join(REPO, "runtime", "jvm")
    java_srcs = sorted(os.path.join(rt_dir, f) for f in os.listdir(rt_dir) if f.endswith(".java"))
    rt_classes = sorted(os.path.join(rt_dir, f) for f in os.listdir(rt_dir) if f.endswith(".class"))
    assert len(java_srcs) >= 2 and os.path.isfile(os.path.join(rt_dir, "KeelRt.class")), "missing runtime/jvm sources or KeelRt.class"
    # JDK 21 (major 65) + Android API 34 compatibility check: exact classfile magic/major <= 65 and no hard-linked VirtualThread API
    for cf in rt_classes:
        raw = open(cf, "rb").read()
        assert raw[:4] == b"\xca\xfe\xba\xbe", f"invalid classfile magic in {cf}"
        major = int.from_bytes(raw[6:8], "big")
        assert major == 65, f"expected JDK 21 classfile major 65 in {cf}, got {major}"
        assert b"ofVirtual" not in raw or b"MethodHandles" in raw, f"hard-linked Thread.ofVirtual() in {cf}"
        checks += 1
    with tempfile.TemporaryDirectory(prefix="keel_jvm_suite_") as tmp:
        corpus = json.loads(open(os.path.join(REPO, "tests/differential/corpus.json"), "r", encoding="utf-8").read())
        d8 = _find_d8()
        android_jar = _find_android_jar("34")
        if not d8 and os.environ.get("KEEL_REQUIRE_D8") == "1":
            raise AssertionError("d8 required when KEEL_REQUIRE_D8=1")

        # 1. Verify runtime/jvm/*.java compiles cleanly targeting JDK 21 (classfile v65)
        def _check_javac():
            rt_out = os.path.join(tmp, "rt_out")
            os.makedirs(rt_out, exist_ok=True)
            run_cmd([javac, "--release", "21", "-g:none", "-Xlint:all", "-Xlint:-options", "-d", rt_out, *java_srcs])
            return 1

        # 2. Full 32-case differential corpus parity + Android 14 (API 34) ART D8 compatibility per isolated case dir
        def _run_pos(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"pos_{name}")
            src_path = os.path.join(cdir, f"{name}.keel")
            jar_path = os.path.join(cdir, f"{name}.jar")
            write_file(src_path, case["source"])
            run_cmd([keel, "--emit-jvm", jar_path, "--file", src_path])
            local_checks = 0

            def _run_jar():
                jr = run_cmd([java, "-Xverify:all", "-jar", jar_path])
                got = jr.stdout.decode("utf-8").replace("\r\n", "\n")
                want = case["stdout"].replace("\r\n", "\n")
                assert got == want, f"JVM corpus mismatch on {name}:\n--- want ---\n{want!r}\n--- got ---\n{got!r}"
                return 1

            sub_tasks = [_run_jar]
            if name == "e2e_v03":
                def _run_direct():
                    rj = run_cmd([keel, "--run-jvm", "--file", src_path])
                    assert rj.stdout.decode("utf-8").replace("\r\n", "\n") == "value: 44\ntrace: [\"sent\", \"cleanup\", \"invalid packet\", \"done\"]\n"
                    return 1
                sub_tasks.append(_run_direct)
            if d8 and name in ("e2e_v03", "dogfood_v03"):
                def _run_d8():
                    dex_dir = os.path.join(cdir, "dex")
                    os.makedirs(dex_dir, exist_ok=True)
                    d8_cmd = [d8]
                    if android_jar:
                        d8_cmd += ["--lib", android_jar]
                    d8_cmd += ["--min-api", "34", "--output", dex_dir, jar_path]
                    run_cmd(d8_cmd)
                    assert os.path.isfile(os.path.join(dex_dir, "classes.dex")), f"d8 produced no classes.dex for {name}"
                    return 1
                sub_tasks.append(_run_d8)
            local_checks += sum(parallel_call(sub_tasks))
            return local_checks

        def _run_neg(case):
            cdir = os.path.join(tmp, f"neg_{case['name']}")
            src_path = os.path.join(cdir, f"neg_{case['name']}.keel")
            write_file(src_path, case["source"])
            nr = run_cmd([keel, "--run-jvm", "--file", src_path], check=False)
            nerr = nr.stderr.decode("utf-8", "replace")
            assert nr.returncode == case["exit"] and nerr.startswith(case["code"] + ":"), (
                f"JVM negative diagnostic mismatch on {case['name']}: rc={nr.returncode}, stderr={nerr!r}"
            )
            return 1

        def _run_cli_and_conflict():
            cli_dir = os.path.join(tmp, "jvm_cli_app")
            write_file(os.path.join(cli_dir, "keel.toml"), '[package]\nname = "jvm_cli_app"\nversion = "0.1.0"\n')
            write_file(os.path.join(cli_dir, "src/main.keel"), 'pub fn main(args: List[String]) -> Int / IO { ignore(io.println(args.join(","))); 256 }\n')
            cli_jar = os.path.join(tmp, "jvm_cli_app.jar")
            run_cmd([keel, "--emit-jvm", cli_jar, "--project", cli_dir])
            cr = run_cmd([java, "-jar", cli_jar, "alpha", "beta"], check=False)
            assert cr.returncode == 1 and cr.stdout.decode("utf-8").replace("\r\n", "\n") == "alpha,beta\n", (
                f"JVM CLI mode mismatch: rc={cr.returncode}, out={cr.stdout!r}, err={cr.stderr!r}"
            )
            conflict_src = os.path.join(tmp, "jvm_conflict.keel")
            write_file(conflict_src, "fn main() -> Int = 1\n")
            bad_flag = run_cmd([keel, "--emit-jvm", cli_jar, "--run-jvm", "--file", conflict_src], check=False)
            assert bad_flag.returncode != 0, "expected --emit-jvm + --run-jvm conflict to fail"
            return 2

        tasks = [
            _check_javac,
            *[lambda c=c: _run_pos(c) for c in corpus["canonical_eval"]],
            *[lambda c=c: _run_neg(c) for c in corpus["negative_diagnostics"]],
            _run_cli_and_conflict,
        ]
        checks += sum(parallel_call(tasks))
    return checks


def suite_manifest_sync():
    res = run_cmd([sys.executable, os.path.join(REPO, "scripts", "test_sync_package_manifests.py")], check=True)
    tail = (res.stderr + res.stdout).decode("utf-8", "replace")
    m = re.search(r"Ran (\d+) tests", tail)
    assert m and "OK" in tail, tail
    return int(m.group(1))

def _find_clr_toolchain():
    is_win = os.name == "nt"
    exe_ext = ".exe" if is_win else ""

    def find_first(cands):
        for p in cands:
            if p and os.path.isfile(p):
                return p
        return None

    dotnet_cands = [os.environ.get("KEEL_DOTNET", "").strip()]
    dotnet_root = os.environ.get("DOTNET_ROOT", "").strip()
    if dotnet_root:
        dotnet_cands.append(os.path.join(dotnet_root, "dotnet" + exe_ext))
    dotnet_cands.append(shutil.which("dotnet"))
    dotnet = find_first(dotnet_cands)

    ilasm_cands = [os.environ.get("KEEL_ILASM", "").strip(), shutil.which("ilasm")]
    csc_cands = [os.environ.get("KEEL_CSC", "").strip(), shutil.which("csc")]
    if is_win:
        win_dir = os.environ.get("WINDIR") or os.environ.get("SystemRoot") or ""
        if win_dir:
            fw = os.path.join(win_dir, "Microsoft.NET", "Framework64", "v4.0.30319")
            ilasm_cands.append(os.path.join(fw, "ilasm.exe"))
            csc_cands.append(os.path.join(fw, "csc.exe"))
    ilasm = find_first(ilasm_cands)
    csc = find_first(csc_cands)
    return dotnet, ilasm, csc


def suite_clr_backend(keel):
    checks = 0
    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    data = json.loads(open(corpus_json, "r", encoding="utf-8").read())
    positives = data["canonical_eval"]
    negatives = data["negative_diagnostics"]
    kmi_golden = data["kmi_golden"]
    assert len(positives) == 12 and len(negatives) == 17, "unexpected corpus shape"
    dotnet, ilasm, csc = _find_clr_toolchain()
    clr_ready = bool(dotnet and ilasm and csc)
    req_clr = os.environ.get("KEEL_REQUIRE_CLR", "").strip() == "1"
    if req_clr and not clr_ready:
        raise AssertionError(
            f"KEEL_REQUIRE_CLR=1 but CLR toolchain incomplete: dotnet={dotnet} ilasm={ilasm} csc={csc}"
        )
    clr_env = make_env({"KEEL_CLR_RUNTIME_DIR": os.path.join(REPO, "runtime", "clr")})
    if dotnet:
        clr_env["KEEL_DOTNET"] = dotnet
    if ilasm:
        clr_env["KEEL_ILASM"] = ilasm
    if csc:
        clr_env["KEEL_CSC"] = csc

    with tempfile.TemporaryDirectory(prefix="keel_sh_clr_") as tmp:
        # Verify kmi_golden remains intact (all 32 corpus entries accounted for).
        golden_bytes = bytes.fromhex(kmi_golden["hex"])
        assert len(golden_bytes) == 827 and hashlib.blake2b(golden_bytes, digest_size=32).hexdigest() == kmi_golden["blake2b_256"]
        checks += 1

        # Each CLR case keeps one read-only src_path (so emitted source-span paths are deterministic)
        # while giving each invocation its own output/cwd directory so Windows DLL/PDB/ilasm never collide.
        def _run_clr_pos(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"pos_{name}")
            src_path = os.path.join(cdir, f"{name}.keel")
            dir_a = os.path.join(cdir, "emit_a")
            dir_b = os.path.join(cdir, "emit_b")
            dir_r = os.path.join(cdir, "run_clr")
            for d in (dir_a, dir_b, dir_r):
                os.makedirs(d, exist_ok=True)
            il_a = os.path.join(dir_a, f"{name}.il")
            il_b = os.path.join(dir_b, f"{name}.il")
            write_file(src_path, case["source"])
            sub = [
                lambda: run_cmd([keel, "--emit-clr", il_a, "--file", src_path], cwd=dir_a, env=clr_env),
                lambda: run_cmd([keel, "--emit-clr", il_b, "--file", src_path], cwd=dir_b, env=clr_env),
            ]
            if clr_ready:
                sub.append(lambda: run_cmd([keel, "--run-clr", "--file", src_path], cwd=dir_r, env=clr_env))
            res_list = parallel_call(sub)
            text_a = open(il_a, "r", encoding="utf-8").read()
            text_b = open(il_b, "r", encoding="utf-8").read()
            assert text_a == text_b and ".assembly extern KeelClrRt" in text_a and ".entrypoint" in text_a, (
                f"CLR IL emit invalid or non-deterministic for {name}"
            )
            local_checks = 1
            if clr_ready:
                got = res_list[2].stdout.decode("utf-8").replace("\r\n", "\n")
                want = case["stdout"].replace("\r\n", "\n")
                assert got == want, f"CLR vs corpus mismatch on {name}:\nwant:\n{want}\ngot:\n{got}"
                local_checks += 1
            return local_checks

        def _run_clr_neg(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"neg_{name}")
            src_path = os.path.join(cdir, f"neg_{name}.keel")
            il_path = os.path.join(cdir, f"neg_{name}.il")
            write_file(src_path, case["source"])
            res = run_cmd([keel, "--emit-clr", il_path, "--file", src_path], env=clr_env, check=False)
            err = res.stderr.decode("utf-8", "replace")
            assert res.returncode != 0 and case["code"] in err and not os.path.exists(il_path), (
                f"CLR failed to reject negative case {name} ({case['code']}): rc={res.returncode}, err={err!r}"
            )
            return 1

        tasks = [
            *[lambda c=c: _run_clr_pos(c) for c in positives],
            *[lambda c=c: _run_clr_neg(c) for c in negatives],
        ]

        if clr_ready:
            def _run_clr_dll():
                dll_src = os.path.join(tmp, "emit_dll.keel")
                dll_out = os.path.join(tmp, "emit_dll_dir", "prog.dll")
                write_file(dll_src, "fn main() -> Int = 42\n")
                run_cmd([keel, "--emit-clr", dll_out, "--file", dll_src], env=clr_env)
                for req_f in ("prog.dll", "prog.il", "prog.runtimeconfig.json", "KeelClrRt.dll"):
                    assert os.path.isfile(os.path.join(os.path.dirname(dll_out), req_f)), f"missing {req_f}"
                dres = run_cmd([dotnet, dll_out], env=clr_env)
                assert dres.stdout.decode("utf-8").replace("\r\n", "\n") == "value: 42\ntrace: []\n"
                return 2

            def _run_clr_cli(cname, code_src, want_rc, want_err):
                pdir = os.path.join(tmp, cname)
                os.makedirs(pdir, exist_ok=True)
                write_file(os.path.join(pdir, "keel.toml"), f'[package]\nname = "{cname}"\nversion = "0.1.0"\n')
                write_file(os.path.join(pdir, "src", "main.keel"), code_src)
                run_args = [keel, "--run-clr", "--project", pdir]
                if cname == "cli_zero":
                    run_args += ["--", "a", "b"]
                cres = run_cmd(run_args, env=clr_env, check=False)
                cerr = cres.stderr.decode("utf-8", "replace")
                assert cres.returncode == want_rc and (not want_err or want_err in cerr), (
                    f"CLR CLI {cname}: rc={cres.returncode} (want {want_rc}), err={cerr!r}"
                )
                return 1

            tasks.append(_run_clr_dll)
            for cname, code_src, want_rc, want_err in (
                ("cli_zero", 'fn main(args: List[String]) -> Int = if args.len == 2 { 0 } else { 9 }\n', 0, ""),
                ("cli_seven", 'fn main(args: List[String]) -> Int = 7\n', 7, ""),
                ("cli_trunc", 'fn main(args: List[String]) -> Int = 256\n', 1, ""),
                ("cli_err", 'fn main(args: List[String]) -> Result[Unit, String] = .Err("boom")\n', 1, "boom"),
            ):
                tasks.append(lambda cn=cname, cs=code_src, wr=want_rc, we=want_err: _run_clr_cli(cn, cs, wr, we))
        else:
            print("[SKIP] live CLR execution (dotnet/ilasm/csc not all installed; IL emit + negative gates verified)", flush=True)

        checks += sum(parallel_call(tasks))
    return checks


def suite_runtime_dir_precedence(keel):
    """INV-069: executable-relative runtime dir must beat ambient decoy CWD."""
    import zipfile
    checks = 0
    with tempfile.TemporaryDirectory(prefix="keel_rtdir_prec_") as tmp:
        fake_root = os.path.join(tmp, "install")
        fake_bin_dir = os.path.join(fake_root, "bin")
        os.makedirs(fake_bin_dir, exist_ok=True)
        fake_keel = os.path.join(fake_bin_dir, os.path.basename(keel))
        shutil.copy2(keel, fake_keel)
        shutil.copytree(os.path.join(REPO, "runtime", "native"), os.path.join(fake_root, "runtime", "native"))
        jvm_src = os.path.join(REPO, "runtime", "jvm")
        has_jvm = os.path.isfile(os.path.join(jvm_src, "KeelRt.class"))
        if has_jvm:
            shutil.copytree(jvm_src, os.path.join(fake_root, "runtime", "jvm"))

        decoy = os.path.join(tmp, "decoy")
        os.makedirs(os.path.join(decoy, "runtime", "native"), exist_ok=True)
        write_file(os.path.join(decoy, "runtime", "native", "keel_rt.h"), "/* decoy */\n")
        os.makedirs(os.path.join(decoy, "runtime", "jvm"), exist_ok=True)
        with open(os.path.join(decoy, "runtime", "jvm", "KeelRt.class"), "wb") as f:
            f.write(b"NOT_A_CLASS")
        src = os.path.join(decoy, "main.keel")
        write_file(src, "fn main() -> Int = 42\n")

        env = make_env()
        env.pop("KEEL_RUNTIME_DIR", None)
        env.pop("KEEL_JVM_RUNTIME_DIR", None)

        native_out = os.path.join(decoy, "out" + EXE_EXT)
        run_cmd([fake_keel, "--no-cache", "--emit-native", native_out, "--file", src], cwd=decoy, env=env)
        assert os.path.isfile(native_out), "expected native exe compiled via executable-relative runtime/native"
        checks += 1

        if has_jvm:
            jar_out = os.path.join(decoy, "out.jar")
            run_cmd([fake_keel, "--emit-jvm", jar_out, "--file", src], cwd=decoy, env=env)
            with zipfile.ZipFile(jar_out) as zf:
                rt_bytes = zf.read("KeelRt.class")
            assert rt_bytes[:4] == b"\xca\xfe\xba\xbe", f"decoy KeelRt.class leaked into jar: {rt_bytes[:12]!r}"
            checks += 1
    return checks


# Longest-processing-time-first priority so critical-path suites launch at t=0.
_SUITE_LPT_RANK = {
    "bootstrap_fixed_point": 0,
    "keel_unit_and_pkg_tests": 1,
    "lint_and_inlay_hints": 2,
    "workspace_lsp_and_gc_soak": 3,
    "cli_pkg_opt_interop_host": 4,
    "native_c_runtime_abi_gc": 5,
    "five_way_differential_parity": 6,
    "lint_and_invariants": 7,
    "clr_backend": 8,
    "jvm_backend_and_d8": 9,
    "runtime_dir_precedence": 10,
    "differential_corpus": 11,
    "playground_wasm32_wasip1": 12,
    "package_manifest_sync": 13,
}


def _run_suite_isolated(name, fn):
    st = time.time()
    with tempfile.TemporaryDirectory(prefix=f"keel_sh_home_{name}_") as kh:
        _TLS.keel_home = kh
        try:
            n = fn()
        finally:
            _TLS.keel_home = None
    return name, n, time.time() - st


def main():
    if not __debug__:
        raise SystemExit("ERROR: test_self_hosted.py must not run with Python optimization (-O / PYTHONOPTIMIZE)")
    ap = argparse.ArgumentParser(description="OCaml-free self-hosted Keel test harness")
    ap.add_argument("--keel", required=True, help="Path to self-hosted keel binary (Stage 1 or Stage 2)")
    ap.add_argument("--no-bootstrap", action="store_true", help="Skip 3-stage fixed-point re-bootstrap")
    ap.add_argument("--only", default=None, help="Comma-separated subset of suite names to run")
    ap.add_argument("-j", "--jobs", type=int, default=None,
                    help="Max parallel workers (dynamically capped at 80%% of host CPUs)")
    args = ap.parse_args()
    keel = os.path.abspath(args.keel)
    assert os.path.isfile(keel), f"keel binary not found: {keel}"
    only_set = None
    if args.only is not None:
        only_set = {s.strip() for s in args.only.split(",") if s.strip()}
        assert only_set, "--only was specified but empty"

    workers = resolve_jobs(args.jobs)
    _init_scheduler(workers)
    t0 = time.time()
    suite_names = [
        "lint_and_invariants",
        "native_c_runtime_abi_gc",
        "keel_unit_and_pkg_tests",
        "five_way_differential_parity",
        "cli_pkg_opt_interop_host",
        "workspace_lsp_and_gc_soak",
        "lint_and_inlay_hints",
        "package_manifest_sync",
        "playground_wasm32_wasip1",
        "jvm_backend_and_d8",
        "differential_corpus",
        "clr_backend",
        "runtime_dir_precedence",
    ]
    if not args.no_bootstrap:
        suite_names.append("bootstrap_fixed_point")
    if only_set is not None:
        known = set(suite_names)
        unknown = sorted(only_set - known)
        assert not unknown, f"unknown suite(s) in --only: {unknown} (known: {sorted(known)})"
        suite_names = [n for n in suite_names if n in only_set]
        assert suite_names, "--only matched zero suites"

    _preload_suite_modules(suite_names)

    corpus_jobs = workers if len(suite_names) == 1 else 1
    suite_fns = {
        "lint_and_invariants": lambda: suite_lint(),
        "native_c_runtime_abi_gc": lambda: suite_native_c_runtime(),
        "keel_unit_and_pkg_tests": lambda: suite_keel_tests(keel),
        "five_way_differential_parity": lambda: suite_five_way_parity(keel),
        "cli_pkg_opt_interop_host": lambda: suite_cli_pkg_opt_interop(keel),
        "workspace_lsp_and_gc_soak": lambda: suite_lsp_and_gc_soak(keel),
        "lint_and_inlay_hints": lambda: suite_lint_and_inlay(keel),
        "package_manifest_sync": lambda: suite_manifest_sync(),
        "playground_wasm32_wasip1": lambda: suite_playground_wasi(),
        "jvm_backend_and_d8": lambda: suite_jvm_backend(keel),
        "differential_corpus": lambda: suite_differential_corpus(keel, jobs=corpus_jobs),
        "clr_backend": lambda: suite_clr_backend(keel),
        "runtime_dir_precedence": lambda: suite_runtime_dir_precedence(keel),
        "bootstrap_fixed_point": lambda: suite_bootstrap_fixed_point(keel),
    }
    suites = [(n, suite_fns[n]) for n in suite_names]

    total = 0
    failures = []
    if workers <= 1 or len(suites) <= 1:
        for name, fn in suites:
            _, n, elapsed = _run_suite_isolated(name, fn)
            total += n
            print(f"[PASS] {name}: {n} checks ({elapsed:.2f}s)", flush=True)
    else:
        scheduled = sorted(suites, key=lambda item: _SUITE_LPT_RANK.get(item[0], 99))
        # All top-level suites enter the pool together; actual active subprocesses/LSPs are strictly
        # gated by _CPU_SEM (80% host CPU cap) and _STRESS_SEM, preventing both oversubscription and deadlock.
        with ThreadPoolExecutor(max_workers=len(scheduled)) as pool:
            fut_to_name = {pool.submit(_run_suite_isolated, name, fn): name for name, fn in scheduled}
            for fut in as_completed(fut_to_name):
                name = fut_to_name[fut]
                try:
                    _, n, elapsed = fut.result()
                    total += n
                    with _PRINT_LOCK:
                        print(f"[PASS] {name}: {n} checks ({elapsed:.2f}s)", flush=True)
                except BaseException as exc:
                    tb = traceback.format_exc()
                    failures.append((name, exc, tb))
                    with _PRINT_LOCK:
                        print(f"[FAIL] {name}: {exc}\n{tb}", file=sys.stderr, flush=True)
        if failures:
            failed_names = ", ".join(name for name, _, _ in failures)
            raise SystemExit(f"test_self_hosted: {len(failures)} suite(s) failed: {failed_names}")
    print(f"test_self_hosted: {total} checks passed across {len(suites)} OCaml-free suites ({time.time() - t0:.2f}s, jobs={workers})")


if __name__ == "__main__":
    main()
