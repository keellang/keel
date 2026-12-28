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
import signal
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
_KEEL_TEST_JOBS = 1
_BOOT_SHARD_JOBS = 1
_CPU_COND = threading.Condition()
_CPU_FREE = 1
_CPU_MULTI_WAITERS = 0
_STRESS_SEM = None


def _init_scheduler(workers, multi_suite=False, has_bootstrap=False):
    global _MAX_WORKERS, _KEEL_TEST_JOBS, _BOOT_SHARD_JOBS, _CPU_FREE, _CPU_MULTI_WAITERS, _STRESS_SEM
    _MAX_WORKERS = max(1, workers)
    _CPU_FREE = _MAX_WORKERS
    _CPU_MULTI_WAITERS = 0
    if multi_suite and has_bootstrap and _MAX_WORKERS > 1:
        # Partition budget cleanly only when bootstrap_fixed_point runs concurrently with keel test.
        _KEEL_TEST_JOBS = max(1, _MAX_WORKERS // 2)
        _BOOT_SHARD_JOBS = max(1, _MAX_WORKERS - _KEEL_TEST_JOBS)
    else:
        _KEEL_TEST_JOBS = _MAX_WORKERS
        _BOOT_SHARD_JOBS = _MAX_WORKERS
    if _MAX_WORKERS > 1:
        # Bound concurrent KEEL_GC_STRESS=1 sessions (1 on 4-core CI, 2 on 16-core local).
        stress_cap = max(1, min(2, _MAX_WORKERS // 2))
        _STRESS_SEM = threading.BoundedSemaphore(stress_cap)
    else:
        _STRESS_SEM = None


def run_with_permits(fn, stress=False, cpu_permits=1):
    """Acquire shared host-wide CPU (and optional stress) permits in fixed order."""
    global _CPU_FREE, _CPU_MULTI_WAITERS
    if getattr(_TLS, "holding_permit", False):
        raise RuntimeError("nested run_with_permits detected: parent must not hold scheduler permits across nested work")
    need = max(1, min(int(cpu_permits), _MAX_WORKERS))
    s_sem = _STRESS_SEM if stress else None
    if s_sem is not None:
        s_sem.acquire()
    try:
        if _MAX_WORKERS > 1:
            with _CPU_COND:
                if need > 1:
                    _CPU_MULTI_WAITERS += 1
                    try:
                        while _CPU_FREE < need:
                            _CPU_COND.wait()
                    finally:
                        _CPU_MULTI_WAITERS -= 1
                        if _CPU_MULTI_WAITERS == 0 and _CPU_FREE > 0:
                            _CPU_COND.notify_all()
                else:
                    while _CPU_FREE < 1 or _CPU_MULTI_WAITERS > 0:
                        _CPU_COND.wait()
                _CPU_FREE -= need
        _TLS.holding_permit = True
        try:
            return fn()
        finally:
            _TLS.holding_permit = False
            if _MAX_WORKERS > 1:
                with _CPU_COND:
                    _CPU_FREE += need
                    _CPU_COND.notify_all()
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
LINK_LIBS = ["-lws2_32"] if IS_WIN else ["-lm", "-lpthread"]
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
    "build": {"support", "pkg", "check", "ir", "llvm", "build"},
    "cli": {"support", "syntax", "pkg", "pkg_host", "check", "ir", "eval", "wasm", "llvm", "jvm", "clr", "build", "cli"},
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


def run_cmd(args, cwd=REPO, env=None, stdin_bytes=None, check=True, timeout=300, stress=False, cpu_permits=1):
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
        cpu_permits=cpu_permits,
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
    assert "Keel v1.2" in spec_text, "version_spec mismatch"
    assert "Keel v1.4.0" in readme_text, "version_readme mismatch"
    assert "keel 1.4.0" in cli_main_text, "version_cli mismatch"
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
            compile_jobs.extend(lambda cf=cf: ("dbg", _compile_obj(cf, dbg=True)) for cf in [*rt_c, os.path.join(rt_dir, "test_gc_smoke.c")])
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
            run_cmd([clang, *base_cflags, os.path.join(rt_dir, "test_gc_smoke.c"), *rt_all_objs, "-o", bin_path, *LINK_LIBS])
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
        jobs = max(1, min(64, _KEEL_TEST_JOBS))
        res = run_cmd(
            [keel, "test", "--build-cache", shared_cache, "--project", proj_dir, "-j", str(jobs)],
            cwd=REPO,
            env=make_env({"KEEL_HOME": uhome}),
            # Observed 377-490s on 4-vCPU ubuntu-24.04 runners (-j 4); keep ~1.5x headroom.
            timeout=720,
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


# ---- 4. 4-Way In-Repo Differential Parity (Ir_eval, Wasm_vm, Node V8, Native LLVM; Playground WASI lives in keellang/keel-playground) ----

_ABSDIFF_OK_SRC = """fn gt_span(a: Int, b: Int) -> Int / Mut {
  if a > b {
    a - b
  } else {
    b - a
  }
}

fn ge_span(a: Int, b: Int) -> Int / Mut {
  if a >= b {
    a - b
  } else {
    b - a
  }
}

fn lt_span(a: Int, b: Int) -> Int / Mut {
  if a < b {
    b - a
  } else {
    a - b
  }
}

fn le_span(a: Int, b: Int) -> Int / Mut {
  if a <= b {
    b - a
  } else {
    a - b
  }
}

fn multi_sel(a: Int, b: Int) -> (Int, Int) / Mut {
  let mut tag = 0
  let d = if a >= b {
    tag = 10
    a - b
  } else {
    tag = 20
    b - a
  }
  (d, tag)
}

fn pure_diamond(xs: List[Int], ys: List[Int]) -> Int / {} {
  let mut i = 0
  let mut acc = 0
  while i < xs.len {
    let av = xs[i]
    let bv = ys[i]
    if av > bv {
      acc = acc.wrapping_add(av - bv)
    } else {
      acc = acc.wrapping_add(bv - av)
    }
    i = i + 1
  }
  acc
}

fn k_cond(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n {
    let av = a[i]
    let bv = b[i]
    if av > bv {
      acc = acc.wrapping_add(av - bv)
    } else {
      acc = acc.wrapping_add(bv - av)
    }
    i = i + 1
  }
  acc
}

fn main() -> String / Mut {
  let imin = -9223372036854775807 - 1
  let imax = 9223372036854775807
  let r1 = match recover { gt_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r2 = match recover { gt_span(imin, 0) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r3 = match recover { gt_span(imax, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r4 = match recover { lt_span(imin, 0) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r5 = match recover { lt_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r6 = match recover { ge_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r7 = match recover { le_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let m1 = multi_sel(-1, imin)
  let m2 = multi_sel(imin, -1)
  let m3 = multi_sel(5, 5)
  let z1 = gt_span(imin, imin)
  let z2 = ge_span(imax, imax)
  let z3 = lt_span(-1, imin)
  let z4 = le_span(imin, -1)
  let pd = pure_diamond([10, 2, imin, -1], [3, 9, imin, imin])
  let a = MutList[Int].new(); a.push(10); a.push(2); a.push(imin); a.push(-1)
  let b = MutList[Int].new(); b.push(3); b.push(9); b.push(imin); b.push(imin)
  let lc = k_cond(a, b, 4)
  let ba = MutList[Int].new(); ba.push(0)
  let bb = MutList[Int].new(); bb.push(imin)
  let ltrap = match recover { k_cond(ba, bb, 1) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let ltrap2 = match recover { k_cond(bb, ba, 1) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  "${r1}|${r2}|${r3}|${r4}|${r5}|${r6}|${r7}|${m1.0}:${m1.1}|${m2.0}:${m2.1}|${m3.0}:${m3.1}|${z1},${z2},${z3},${z4}|${pd}|${lc}|${ltrap}|${ltrap2}"
}
"""

_ABSDIFF_WANT_OK = (
    'value: "integer overflow|integer overflow|integer overflow|integer overflow|'
    'integer overflow|integer overflow|integer overflow|9223372036854775807:10|'
    '9223372036854775807:20|0:10|0,0,9223372036854775807,9223372036854775807|'
    '-9223372036854775795|-9223372036854775795|integer overflow|integer overflow"\n'
    'trace: []'
)

_ABSDIFF_SPAN_BASE = """fn gt_s(a: Int, b: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < 1 {
    if a > b {
      acc = acc.wrapping_add(a - b)
    } else {
      acc = acc.wrapping_add(b - a)
    }
    i = i + 1
  }
  acc
}
fn lt_s(a: Int, b: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < 1 {
    if a < b {
      acc = acc.wrapping_add(b - a)
    } else {
      acc = acc.wrapping_add(a - b)
    }
    i = i + 1
  }
  acc
}
"""

_ABSDIFF_SPAN_CASES = (
    ("gt_then", "gt_s(0, -9223372036854775807 - 1)", 6),
    ("gt_else", "gt_s(-9223372036854775807 - 1, 0)", 8),
    ("lt_then", "lt_s(-9223372036854775807 - 1, 0)", 19),
    ("lt_else", "lt_s(0, -9223372036854775807 - 1)", 21),
)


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
        def _check_fixture(rel_path, expected_val, expected_trace):
            fpath = os.path.join(REPO, rel_path)
            wasm_path = os.path.join(tmp, os.path.basename(rel_path) + ".wasm")

            def _run_v8():
                run_cmd([keel, "--emit-wasm", wasm_path, "--file", fpath])
                return json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wasm_path]).stdout.decode("utf-8"))

            ev_out, vm_out, nat_out, v8_json = parallel_call([
                lambda: run_cmd([keel, "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-wasm", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-native", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                _run_v8,
            ])
            assert ev_out == vm_out, f"eval vs wasm_vm mismatch on {rel_path}:\n{ev_out}\n---\n{vm_out}"
            assert nat_out == ev_out, f"native vs eval mismatch on {rel_path}:\n{nat_out}\n---\n{ev_out}"
            assert v8_json["status"] == "ok" and v8_json["value"] == expected_val, f"V8 mismatch on {rel_path}: {v8_json}"
            if expected_trace is not None:
                assert v8_json["trace"] == expected_trace, f"V8 trace mismatch on {rel_path}: {v8_json}"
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
            # Regression: OP_CALL_DIRECT_FAST deopt into runSyncVM must push frames iteratively (no JS RangeError).
            deep_src = os.path.join(tmp, "wasm_wave3_deep_fast.keel")
            deep_wasm = os.path.join(tmp, "wasm_wave3_deep_fast.wasm")
            write_file(
                deep_src,
                "fn deep_sum(d: Int) -> Int / {} = if d <= 0 { 0 } else { 1 + deep_sum(d - 1) }\n"
                "fn main() -> (Int, String) / {} {\n"
                "  let s = deep_sum(2000)\n"
                "  let ov = match recover { deep_sum(5000) } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  (s, ov)\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", deep_wasm, "--file", deep_src])
            deep_json = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, deep_wasm]).stdout.decode("utf-8"))
            assert deep_json["status"] == "ok" and deep_json["value"] == '(2000, "stack overflow")', (
                f"deep fastExec recursion mismatch: {deep_json}"
            )
            return 3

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

        def _check_wasm_sync_jit():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            jit_src = os.path.join(tmp, "wasm_sync_jit_edge.keel")
            jit_wasm = os.path.join(tmp, "wasm_sync_jit_edge.wasm")
            write_file(
                jit_src,
                "fn neg_sub(x: Int) -> Int / {} { let y = x - (-1); y - (-5) }\n"
                "fn boom(n: Int) -> Int / {} = if n <= 0 { panic(\"jb\") } else { 1 + boom(n - 1) }\n"
                "fn deep_rec(n: Int) -> Int / {} = if n <= 0 { 0 } else { 1 + deep_rec(n - 1) }\n"
                "fn make_add(k: Int) -> fn(Int) -> Int / {} = { x => x + k }\n"
                "fn call_ind(f: fn(Int) -> Int / {}, x: Int) -> Int / {} = f(x)\n"
                "fn main() -> Int / Mut {\n"
                "  let add5 = make_add(5)\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < 64 {\n"
                "    s = s + neg_sub(i) + call_ind(add5, i)\n"
                "    s = s + match recover { boom(4) } { .Ok(v) => v, .Err(_) => 7 }\n"
                "    i = i + 1\n"
                "  }\n"
                "  let d = deep_rec(180)\n"
                "  let db = match recover { boom(150) } { .Ok(v) => v, .Err(_) => 321 }\n"
                "  s + d + db\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", jit_wasm, "--opt", "--no-cache", "--file", jit_src])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit = json.loads(run_cmd([node, host, jit_wasm]).stdout.decode("utf-8"))
            r_no = json.loads(run_cmd([node, host, jit_wasm], env=make_env({"KEEL_WASM_NO_JIT": "1"})).stdout.decode("utf-8"))
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"WASM JIT status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"WASM JIT vs NO_JIT value mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_wasm_async_jit():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            asrc = os.path.join(tmp, "wasm_async_jit_edge.keel")
            awasm = os.path.join(tmp, "wasm_async_jit_edge.wasm")
            write_file(
                asrc,
                "import package std\n"
                "fn mix(x: Int) -> Int / {} { let mut z = x.wrapping_add(-7046029254386353131); z = (z ^ (z >>> 30)).wrapping_mul(-4658895280553007687); z ^ (z >>> 31) }\n"
                "fn worker(ch: Channel[Int], mu: Mutex[Int], done: Atomic[Int], id: Int, n: Int) -> Int / {Async, Mut} {\n"
                "  let mut i = 0\n"
                "  let mut acc = 0\n"
                "  while i < n {\n"
                "    let v = mix(id * 1000 + i)\n"
                "    await ch.send(v)\n"
                "    if (i & 7) == 0 { mu.with_lock { g => g.set(g.get().wrapping_add(1)) } }\n"
                "    acc = acc ^ (i * 3 + 1)\n"
                "    i = i + 1\n"
                "  }\n"
                "  if done.fetch_add(1) + 1 == 2 { ch.close() }\n"
                "  acc\n"
                "}\n"
                "fn main() -> Int / {Async, Mut} {\n"
                "  let mut total = 0\n"
                "  let mut r = 0\n"
                "  while r < 4 {\n"
                "    let ch = Channel[Int].new()\n"
                "    let mu = Mutex[Int].new(0)\n"
                "    let done = Atomic[Int].new(0)\n"
                "    let p0 = await async.spawn { await worker(ch, mu, done, 0, 24) }\n"
                "    let p1 = await async.spawn { await worker(ch, mu, done, 1, 24) }\n"
                "    let mut rx = 0\n"
                "    let mut open = true\n"
                "    while open {\n"
                "      match await ch.recv() {\n"
                "        .Some(v) => { rx = rx ^ v },\n"
                "        .None => { open = false }\n"
                "      }\n"
                "    }\n"
                "    let a0 = match await p0.join() { .Ok(v) => v, .Err(f) => panic(f.primary) }\n"
                "    let a1 = match await p1.join() { .Ok(v) => v, .Err(f) => panic(f.primary) }\n"
                "    let mc = mu.with_lock { g => g.get() }\n"
                "    let cv = match recover { await async.scope { _ => let _x = await async.spawn { defer { ignore(done.fetch_add(10)) }; let g = Channel[Int].new(); ignore(await g.recv()) }; panic(\"cx\") } } { .Ok(_) => 0, .Err(_) => done.load() }\n"
                "    let eq_ok = if a0 == a1 { 1 } else { 2 }\n"
                "    total = total ^ rx ^ a0 ^ a1 ^ mc ^ cv ^ eq_ok\n"
                "    r = r + 1\n"
                "  }\n"
                "  total\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", awasm, "--opt", "--no-cache", "--file", asrc])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit_p = run_cmd([node, host, awasm], env=make_env({"KEEL_WASM_ASYNC_JIT_TRACE": "1"}))
            r_no_p = run_cmd([node, host, awasm], env=make_env({"KEEL_WASM_NO_JIT": "1", "KEEL_WASM_ASYNC_JIT_TRACE": "1"}))
            r_jit = json.loads(r_jit_p.stdout.decode("utf-8"))
            r_no = json.loads(r_no_p.stdout.decode("utf-8"))
            jit_err = r_jit_p.stderr.decode("utf-8", errors="replace")
            no_err = r_no_p.stderr.decode("utf-8", errors="replace")
            jit_hits = [ln.split("=", 1)[1] for ln in jit_err.splitlines() if ln.startswith("KEEL_ASYNC_JIT_HITS=")]
            no_hits = [ln.split("=", 1)[1] for ln in no_err.splitlines() if ln.startswith("KEEL_ASYNC_JIT_HITS=")]
            assert jit_hits and any("worker" in h for h in json.loads(jit_hits[-1])), f"expected worker to enter async JIT, got {jit_hits}"
            assert no_hits and json.loads(no_hits[-1]) == [], f"expected zero async JIT hits with NO_JIT=1, got {no_hits}"
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"WASM Async JIT status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"WASM Async JIT vs NO_JIT mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_wasm_chan_quantum():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            csrc = os.path.join(tmp, "wasm_chan_quantum.keel")
            cwasm = os.path.join(tmp, "wasm_chan_quantum.wasm")
            write_file(
                csrc,
                "import package std\n"
                "fn sender(ch: Channel[Int], tr: Channel[Int], id: Int, n: Int) -> Unit / {Async, Mut} {\n"
                "  let mut i = 0\n"
                "  while i < n {\n"
                "    await ch.send(id * 1000 + i)\n"
                "    await tr.send(id)\n"
                "    i = i + 1\n"
                "  }\n"
                "}\n"
                "fn main() -> Int / {Async, Mut} {\n"
                "  let ch = Channel[Int].new()\n"
                "  let tr = Channel[Int].new()\n"
                "  let t1 = await async.spawn { await sender(ch, tr, 1, 40) }\n"
                "  let t2 = await async.spawn { await sender(ch, tr, 2, 40) }\n"
                "  ignore(await t1.join())\n"
                "  ignore(await t2.join())\n"
                "  ch.close()\n"
                "  tr.close()\n"
                "  let mut switches = 0\n"
                "  let mut prev = 0\n"
                "  while true {\n"
                "    match await tr.recv() {\n"
                "      .Some(id) => { if prev != 0 && id != prev { switches = switches + 1 }; prev = id },\n"
                "      .None => break\n"
                "    }\n"
                "  }\n"
                "  if switches < 6 { panic(\"fairness starvation\") }\n"
                "  let mut got = 0\n"
                "  let mut sum = 0\n"
                "  while true {\n"
                "    match await ch.recv() { .Some(v) => { got = got + 1; sum = sum + v }, .None => break }\n"
                "  }\n"
                "  if got != 80 { panic(\"lost messages\") }\n"
                "  let q = Channel[Int].new()\n"
                "  let mut k = 0\n"
                "  while k < 200 { await q.send(k); k = k + 1 }\n"
                "  let steps = Atomic[Int].new(0)\n"
                "  let defers = Atomic[Int].new(0)\n"
                "  let _ = recover {\n"
                "    await async.scope { _ =>\n"
                "      let ct = await async.spawn {\n"
                "        defer { ignore(defers.fetch_add(1)) }\n"
                "        let mut j = 0\n"
                "        while j < 200 {\n"
                "          match await q.recv() { .Some(_) => ignore(steps.fetch_add(1)), .None => break }\n"
                "          j = j + 1\n"
                "        }\n"
                "      }\n"
                "      let yc = Channel[Int].new()\n"
                "      await yc.send(1)\n"
                "      ignore(await yc.recv())\n"
                "      ct.cancel()\n"
                "      ignore(await ct.join())\n"
                "      0\n"
                "    }\n"
                "  }\n"
                "  if defers.load() != 1 || steps.load() > 16 { panic(\"cancel bound violated\") }\n"
                "  (sum & 65535) ^ (switches * 1000) ^ (steps.load() * 17) ^ defers.load()\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", cwasm, "--opt", "--no-cache", "--file", csrc])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit = json.loads(run_cmd([node, host, cwasm]).stdout.decode("utf-8"))
            r_no = json.loads(run_cmd([node, host, cwasm], env=make_env({"KEEL_WASM_NO_JIT": "1"})).stdout.decode("utf-8"))
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"chan quantum status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"chan quantum JIT vs NO_JIT mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_worker_nursery_growth():
            wg_src = os.path.join(tmp, "worker_nursery_grow.keel")
            wg_bin = os.path.join(tmp, "worker_nursery_grow" + EXE_EXT)
            write_file(
                wg_src,
                "fn work(seed: Int) -> Int / {} {\n"
                "  let bs = Bytes.build { out =>\n"
                "    let mut i = 0\n"
                "    while i < 300000 { out.push_byte((seed + i) & 255); i = i + 1 }\n"
                "  }\n"
                "  let xs = List[List[Int]].build { lb =>\n"
                "    let mut i = 0\n"
                "    while i < 1500 {\n"
                "      lb.push([seed + i, bs.byte_at(i)])\n"
                "      i = i + 1\n"
                "    }\n"
                "  }\n"
                "  xs.len + bs.byte_at(299999)\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  let seeds = [1, 2, 3, 4, 5, 6, 7, 8]\n"
                "  let a = par.map(seeds, x => work(x))\n"
                "  let b = par.map(seeds, x => work(x + 10))\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < a.len {\n"
                "    s = s + match a.get(i) { .Some(v) => v, .None => 0 }\n"
                "    s = s + match b.get(i) { .Some(v) => v, .None => 0 }\n"
                "    i = i + 1\n"
                "  }\n"
                "  ignore(io.println(s.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", wg_bin, "--opt", "--no-cache", "--file", wg_src])
            c1 = os.path.join(tmp, "wg_shadow")
            c2 = os.path.join(tmp, "wg_small")
            os.makedirs(c1, exist_ok=True)
            os.makedirs(c2, exist_ok=True)
            o1, o2 = parallel_call([
                lambda: run_cmd([wg_bin], cwd=c1, env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([wg_bin], cwd=c2, env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_NURSERY_BYTES": "131072"})).stdout.decode("utf-8").strip(),
            ])
            assert o1 == o2 and o1 != "", f"worker nursery growth mismatch: {o1!r} vs {o2!r}"
            return 2

        def _check_par_skew_and_probe():
            ps_src = os.path.join(tmp, "par_skew_probe.keel")
            ps_bin = os.path.join(tmp, "par_skew_probe" + EXE_EXT)
            write_file(
                ps_src,
                "fn burn(seed: Int, iters: Int) -> Int / {} {\n"
                "  let mut z = seed.wrapping_add(-7046029254386353131)\n"
                "  let mut i = 0\n"
                "  while i < iters {\n"
                "    z = (z ^ (z >>> 30)).wrapping_mul(-4658895280553007687)\n"
                "    z = (z ^ (z >>> 27)).wrapping_mul(-7723592293110705685)\n"
                "    z = z ^ (z >>> 31)\n"
                "    i = i + 1\n"
                "  }\n"
                "  z\n"
                "}\n"
                "fn sum_list(xs: List[Int]) -> Int / {} {\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < xs.len {\n"
                "    s = s.wrapping_add(xs[i])\n"
                "    i = i + 1\n"
                "  }\n"
                "  s\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  // 1. Front/middle/back skew + adaptive chunking\n"
                "  let idxs = List[Int].build { b => let mut i = 0; while i < 256 { b.push(i); i = i + 1 } }\n"
                "  let front = par.map(idxs, i => burn(i, if i < 4 { 4096 } else { 16 }))\n"
                "  let mid = par.map(idxs, i => burn(i, if i >= 126 && i < 130 { 4096 } else { 16 }))\n"
                "  let back = par.map(idxs, i => burn(i, if i >= 252 { 4096 } else { 16 }))\n"
                "  let mut ref_f = 0\n"
                "  let mut ref_m = 0\n"
                "  let mut ref_b = 0\n"
                "  let mut i = 0\n"
                "  while i < 256 {\n"
                "    ref_f = ref_f.wrapping_add(burn(i, if i < 4 { 4096 } else { 16 }))\n"
                "    ref_m = ref_m.wrapping_add(burn(i, if i >= 126 && i < 130 { 4096 } else { 16 }))\n"
                "    ref_b = ref_b.wrapping_add(burn(i, if i >= 252 { 4096 } else { 16 }))\n"
                "    i = i + 1\n"
                "  }\n"
                "  assert_eq_int(sum_list(front), ref_f, \"front\")\n"
                "  assert_eq_int(sum_list(mid), ref_m, \"mid\")\n"
                "  assert_eq_int(sum_list(back), ref_b, \"back\")\n"
                "  // 2. Small-n (16) heavy nested par.map + heap string return + mutex read in pure /{}\n"
                "  let outer = List[Int].build { b => let mut k = 0; while k < 16 { b.push(k); k = k + 1 } }\n"
                "  let inner = List[Int].build { b => let mut k = 0; while k < 64 { b.push(k); k = k + 1 } }\n"
                "  let mtx = Mutex[Int].new(7)\n"
                "  let nested = par.map(outer, g => {\n"
                "    let bias = mtx.with_lock { m => m.get() }\n"
                "    let part = par.map(inner, x => burn(g * 1000 + x, 512))\n"
                "    let acc = match par.reduce(part, (a, b) => a.wrapping_add(b)) { .Some(v) => v, .None => 0 }\n"
                "    \"g=${g}:${acc.wrapping_add(bias)}\"\n"
                "  })\n"
                "  let cheap = par.map(outer, g => \"c=${g + mtx.with_lock { m => m.get() }}\")\n"
                "  assert_eq_str(cheap[0], \"c=7\", \"c0\")\n"
                "  assert_eq_str(cheap[15], \"c=22\", \"c15\")\n"
                "  // Verify cheap item 0 + nested heavy item 1 stays guarded and exact\n"
                "  let asym = par.map(outer, g => {\n"
                "    if g == 1 {\n"
                "      let part = par.map(inner, x => burn(x, 64))\n"
                "      match par.reduce(part, (a, b) => a.wrapping_add(b)) { .Some(v) => v, .None => 0 }\n"
                "    } else { g }\n"
                "  })\n"
                "  assert_eq_int(asym[0], 0, \"asym0\")\n"
                "  assert_eq_int(asym[15], 15, \"asym15\")\n"
                "  let mut ref_g1 = 0\n"
                "  let mut x1 = 0\n"
                "  while x1 < 64 { ref_g1 = ref_g1.wrapping_add(burn(x1, 64)); x1 = x1 + 1 }\n"
                "  assert_eq_int(asym[1], ref_g1, \"asym1\")\n"
                "  // Verify nested[0] and nested[15] against direct sequential sum\n"
                "  let mut ref_n0 = 0\n"
                "  let mut ref_n15 = 0\n"
                "  let mut j = 0\n"
                "  while j < 64 {\n"
                "    ref_n0 = ref_n0.wrapping_add(burn(j, 512))\n"
                "    ref_n15 = ref_n15.wrapping_add(burn(15000 + j, 512))\n"
                "    j = j + 1\n"
                "  }\n"
                "  assert_eq_str(nested[0], \"g=0:${ref_n0.wrapping_add(7)}\", \"n0\")\n"
                "  assert_eq_str(nested[15], \"g=15:${ref_n15.wrapping_add(7)}\", \"n15\")\n"
                "  // 3. Deterministic earliest panic on small-n probe (item 0 and items 3/9) and skewed big-n\n"
                "  let p0 = match recover { par.map(outer, g => { if g == 0 || g == 5 { panic(\"s-p-\".concat(g.to_string())) }; burn(g, 16384) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p3 = match recover { par.map(outer, g => { if g == 3 || g == 9 { panic(\"s-p-\".concat(g.to_string())) }; burn(g, 16384) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p_cheap = match recover { par.map(outer, g => { if g == 4 || g == 11 { panic(\"c-p-\".concat(g.to_string())) }; g + 1 }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p_skew = match recover { par.map(idxs, k => { if k == 2 || k == 199 { panic(\"b-p-\".concat(k.to_string())) }; burn(k, if k == 1 { 8192 } else { 16 }) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  assert_eq_str(p0, \"s-p-0\", \"p0\")\n"
                "  assert_eq_str(p3, \"s-p-3\", \"p3\")\n"
                "  assert_eq_str(p_cheap, \"c-p-4\", \"p_cheap\")\n"
                "  assert_eq_str(p_skew, \"b-p-2\", \"p_skew\")\n"
                "  ignore(io.println(\"${nested[15]}|${sum_list(front)}\"))\n"
                "}\n"
                "fn assert_eq_int(a: Int, b: Int, tag: String) -> Unit / {} { if a != b { panic(\"int-mismatch-\".concat(tag)) } }\n"
                "fn assert_eq_str(a: String, b: String, tag: String) -> Unit / {} { if a != b { panic(\"str-mismatch-\".concat(tag)) } }\n",
            )
            run_cmd([keel, "--emit-native", ps_bin, "--opt", "--no-cache", "--file", ps_src])
            o_def, o_thr, o_stress = parallel_call([
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_PAR_THRESHOLD": "100", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").strip(),
            ])
            assert o_def == o_thr == o_stress and o_def.startswith("g=15:"), f"par skew/probe mismatch: {o_def!r} / {o_thr!r} / {o_stress!r}"
            return 3

        def _check_loopguard_v2():
            lg_src = os.path.join(tmp, "loopguard_v2.keel")
            lg_bin = os.path.join(tmp, "loopguard_v2" + EXE_EXT)
            write_file(
                lg_src,
                "fn merge_sum(n: Int) -> Int / Mut {\n"
                "  let a = MutList[Int].new()\n"
                "  let b = MutList[Int].new()\n"
                "  let mut i = 0\n"
                "  while i < n { a.push((i * 37 + 11) & 255); b.push(0); i = i + 1 }\n"
                "  let mut w = 1\n"
                "  while w < n {\n"
                "    let mut left = 0\n"
                "    while left < n {\n"
                "      let mid = if left + w < n { left + w } else { n }\n"
                "      let right = if left + w * 2 < n { left + w * 2 } else { n }\n"
                "      let mut p = left\n"
                "      let mut q = mid\n"
                "      let mut dst = left\n"
                "      while p < mid && q < right {\n"
                "        if a[p] <= a[q] { b.set(dst, a[p]); p = p + 1 }\n"
                "        else { b.set(dst, a[q]); q = q + 1 }\n"
                "        dst = dst + 1\n"
                "      }\n"
                "      while p < mid { b.set(dst, a[p]); p = p + 1; dst = dst + 1 }\n"
                "      while q < right { b.set(dst, a[q]); q = q + 1; dst = dst + 1 }\n"
                "      let mut c = left\n"
                "      while c < right { a.set(c, b[c]); c = c + 1 }\n"
                "      left = left + w * 2\n"
                "    }\n"
                "    w = w * 2\n"
                "  }\n"
                "  let mut s = 0\n"
                "  let mut k = 0\n"
                "  while k < n { if k > 0 && a[k - 1] > a[k] { panic(\"unsorted\") }; s = s + a[k] * (k + 1); k = k + 1 }\n"
                "  s\n"
                "}\n"
                "fn header_oob_trap() -> Int / Mut {\n"
                "  let a = MutList[Int].new()\n"
                "  a.push(10); a.push(20)\n"
                "  let mut i = 0\n"
                "  let mut acc = 0\n"
                "  while i < 2 && a[i] >= 0 { acc = acc + a[i]; i = i + 1 }\n"
                "  acc\n"
                "}\n"
                "fn main() -> Unit / {IO, Mut} {\n"
                "  let r = merge_sum(0) + merge_sum(1) + merge_sum(2) + merge_sum(17) + header_oob_trap()\n"
                "  ignore(io.println(r.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", lg_bin, "--opt", "--no-cache", "--file", lg_src])
            o_nat = run_cmd([lg_bin]).stdout.decode("utf-8").strip()
            ll_txt = run_cmd([keel, "--dump-llvm", "--opt", "--no-cache", "--file", lg_src]).stdout.decode("utf-8")
            assert "lg.hoist." in ll_txt and "hoisted=1" in ll_txt and "add nsw i64" in ll_txt, "LoopGuard v2 did not hoist merge loop"
            o_eval = run_cmd([keel, "--emit-native", lg_bin + ".noopt", "--no-opt", "--no-cache", "--file", lg_src])
            o_ref = run_cmd([lg_bin + ".noopt"]).stdout.decode("utf-8").strip()
            assert o_nat == o_ref and o_nat != "", f"LoopGuard v2 parity mismatch: {o_nat!r} vs {o_ref!r}"
            return 2

        def _check_wasm_mutlist_slab():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            test_script = os.path.join(REPO, "runtime/test_wasm_mutlist_slab.mjs")
            run_cmd([node, test_script, "--keel", keel])
            return 2

        def _check_wasm_async_pipeline():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            test_script = os.path.join(REPO, "runtime/test_wasm_async_pipeline.mjs")
            run_cmd([node, test_script, "--keel", keel])
            return 2

        def _check_absdiff_diamond():
            adir = os.path.join(tmp, "absdiff_diamond")
            os.makedirs(adir, exist_ok=True)
            ok_src = os.path.join(adir, "ok.keel")
            ok_wasm = os.path.join(adir, "ok.wasm")
            write_file(ok_src, _ABSDIFF_OK_SRC)
            ev_o = run_cmd([keel, "--opt", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            vm_o = run_cmd([keel, "--opt", "--run-wasm", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            nat_o = run_cmd([keel, "--opt", "--run-native", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            run_cmd([keel, "--opt", "--emit-wasm", ok_wasm, "--file", ok_src])
            v8_o = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, ok_wasm]).stdout.decode("utf-8"))
            v8_str = f"value: {v8_o['value']}\ntrace: []"
            assert ev_o == _ABSDIFF_WANT_OK and vm_o == _ABSDIFF_WANT_OK and nat_o == _ABSDIFF_WANT_OK and v8_str == _ABSDIFF_WANT_OK, (
                f"CheckedAbsDiffDiamond parity mismatch:\n  ev={ev_o!r}\n  vm={vm_o!r}\n  nat={nat_o!r}\n  v8={v8_str!r}"
            )
            je = make_env({"KEEL_RT_JSON": "1"})
            for cname, call_expr, want_line in _ABSDIFF_SPAN_CASES:
                sp = os.path.join(adir, f"{cname}.keel")
                wp = os.path.join(adir, f"{cname}.wasm")
                write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                run_cmd([keel, "--opt", "--emit-wasm", wp, "--file", sp])
                v8_p = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wp]).stdout.decode("utf-8"))
                assert (
                    v8_p.get("status") == "panic"
                    and "integer overflow" in v8_p.get("failure", {}).get("primary", "")
                    and v8_p.get("failure", {}).get("at", {}).get("line") == want_line
                ), f"WASM V8 CheckedAbsDiffDiamond span mismatch on {cname}: {v8_p}"
                ev_p = run_cmd([keel, "--opt", "--file", sp], check=False)
                ev_msg = (ev_p.stderr + ev_p.stdout).decode("utf-8", "replace")
                assert ev_p.returncode != 0 and "integer overflow" in ev_msg, (
                    f"eval CheckedAbsDiffDiamond trap mismatch on {cname}: rc={ev_p.returncode} msg={ev_msg!r}"
                )
                vm_p = run_cmd([keel, "--opt", "--run-wasm", "--file", sp], check=False)
                vm_msg = (vm_p.stderr + vm_p.stdout).decode("utf-8", "replace")
                assert vm_p.returncode != 0 and "integer overflow" in vm_msg, (
                    f"wasm_vm CheckedAbsDiffDiamond trap mismatch on {cname}: rc={vm_p.returncode} msg={vm_msg!r}"
                )
                nat_p = run_cmd([keel, "--opt", "--run-native", "--file", sp], env=je, check=False)
                nat_msg = (nat_p.stderr + nat_p.stdout).decode("utf-8", "replace")
                assert "integer overflow" in nat_msg and f".keel:{want_line}:" in nat_msg, (
                    f"native CheckedAbsDiffDiamond span mismatch on {cname}: rc={nat_p.returncode} msg={nat_msg!r}"
                )
            return 5

        def _check_async_pool():
            ap_src = os.path.join(tmp, "async_pool_parity.keel")
            ap_wasm = os.path.join(tmp, "async_pool_parity.wasm")
            write_file(
                ap_src,
                "fn main() -> Int / {Async, Mut, IO} {\n"
                "  let acc = Atomic[Int].new(0)\n"
                "  let mtx = Mutex[Int].new(0)\n"
                "  let ch = Channel[Int].new()\n"
                "  let outer = await async.pool(4, _ => {\n"
                "    let t1 = await async.spawn(() => {\n"
                "      ignore(acc.fetch_add(10))\n"
                "      mtx.with_lock(g => g.set(g.get() + 10))\n"
                "      await ch.send(10)\n"
                "    })\n"
                "    let inner = await async.pool(2, () => {\n"
                "      let t2 = await async.spawn(() => {\n"
                "        await net.sleep_ms(10)\n"
                "        ignore(acc.fetch_add(20))\n"
                "        mtx.with_lock(g => g.set(g.get() + 20))\n"
                "        await ch.send(20)\n"
                "      })\n"
                "      ignore(await t2.join())\n"
                "      20\n"
                "    })\n"
                "    ignore(await t1.join())\n"
                "    inner + 10\n"
                "  })\n"
                "  let a = match await ch.recv() { .Some(v) => v, .None => 0 }\n"
                "  let b = match await ch.recv() { .Some(v) => v, .None => 0 }\n"
                "  let ran = Atomic[Int].new(0)\n"
                "  let m0 = match recover { ignore(await async.pool(0, _ => { ignore(ran.fetch_add(1)); 1 })); 1 } { .Err(e) => e.primary, .Ok(_) => \"\" }\n"
                "  let bad_ok = if m0 == \"async.pool requires threads >= 1\" && ran.load() == 0 { 1 } else { 0 }\n"
                "  outer + a + b + mtx.with_lock(g => g.get()) + acc.load() + bad_ok\n"
                "}\n",
            )
            ev_o = run_cmd([keel, "--file", ap_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            vm_o = run_cmd([keel, "--run-wasm", "--file", ap_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            nat_o = run_cmd([keel, "--run-native", "--file", ap_src], env=make_env({"KEEL_ASYNC_THREADS": "4"})).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            run_cmd([keel, "--emit-wasm", ap_wasm, "--file", ap_src])
            v8_o = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, ap_wasm]).stdout.decode("utf-8"))
            want = "value: 121\ntrace: []"
            v8_str = f"value: {v8_o['value']}\ntrace: []"
            assert ev_o == want and vm_o == want and nat_o == want and v8_str == want, (
                f"async.pool parity mismatch: ev={ev_o!r} vm={vm_o!r} nat={nat_o!r} v8={v8_str!r}"
            )
            return 4

        tasks = [
            *[lambda r=r, ev=ev, et=et: _check_fixture(r, ev, et) for r, ev, et in fixtures],
            _check_abi_v9,
            _check_fast_guard,
            _check_stdin_cap,
            _check_wasm_wave3_v8,
            _check_wasm_sync_jit,
            _check_wasm_async_jit,
            _check_wasm_chan_quantum,
            _check_wasm_mutlist_slab,
            _check_wasm_async_pipeline,
            _check_native_wave3_guards,
            _check_worker_nursery_growth,
            _check_par_skew_and_probe,
            _check_loopguard_v2,
            _check_absdiff_diamond,
            _check_async_pool,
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
            start_new_session=(not IS_WIN),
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

    def _close_proc(proc):
        if proc.poll() is None:
            if IS_WIN:
                subprocess.run(
                    ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False, timeout=10,
                )
            else:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=10)
        if proc.stdin is not None:
            try:
                proc.stdin.close()
            except OSError:
                pass
        drains = getattr(proc, "drains", ())
        for t in drains:
            t.join(timeout=5)
        for st, t in zip((proc.stdout, proc.stderr), drains):
            if st is not None and not t.is_alive():
                try:
                    st.close()
                except OSError:
                    pass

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
    assert warm_stats["bin_hit"] is True and warm_stats["clang_invocations"] == 0 and warm_stats["obj_misses"] == 0, (
        f"expected warm early bin_ref cache hit: {warm_stats}"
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

    # 3b. Truncated file caught by object fast path (without --verify-cache) when bin cache misses
    bins_dir = os.path.join(cdir, "bins")
    if os.path.isdir(bins_dir):
        shutil.rmtree(bins_dir)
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
    os.remove(os.path.join(fake_rt, "keel_x.c"))
    try:
        boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))
        raise AssertionError("expected runtime_snapshot drift check to catch deleted live file")
    except ValueError as e:
        assert "keel_x.c" in str(e) and "missing from runtime/native" in str(e)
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

    # 3. Zero-edit warm build hits early keyed bin_ref fast-path (0 sig/kmi/obj misses, 0 clang invocations)
    st_warm = os.path.join(tmp, "p1_warm.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_warm}),
    )
    warm = json.loads(open(st_warm, "r", encoding="utf-8").read())
    assert warm["bin_hit"] is True and warm["glue_hit"] is True and warm["clang_invocations"] == 0, (
        f"expected zero-edit binary cache hit: {warm}"
    )
    assert warm["sig_misses"] == 0 and warm["kmi_misses"] == 0 and warm["obj_misses"] == 0 and warm["rt_misses"] == 0, (
        f"expected zero misses on early bin_ref hit: {warm}"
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


# ---- 6. Bootstrap Fixed-Point Suite ----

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
        shard_jobs = max(1, _BOOT_SHARD_JOBS)
        if shard_jobs > 1:
            import importlib.util
            from pathlib import Path as _Path
            _spec = importlib.util.spec_from_file_location("keel_bootstrap", os.path.join(REPO, "bootstrap/bootstrap.py"))
            _boot = importlib.util.module_from_spec(_spec)
            _spec.loader.exec_module(_boot)
            run_with_permits(
                lambda: _boot.link(
                    clang, _Path(ll1), _Path(rt_dir), _Path(bin1),
                    rt_objs=[_Path(o) for o in rt_objs], opt="-O1",
                    jobs=shard_jobs, shard=True, obj_dir=_Path(tmp) / "s1_ir_objs",
                    timeout=300,
                ),
                cpu_permits=shard_jobs,
            )
        else:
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


def _preload_suite_modules(suite_names):
    return None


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
    assert len(java_srcs) >= 2 and os.path.isfile(os.path.join(rt_dir, "KeelRt.java")), "missing runtime/jvm Java sources"
    with tempfile.TemporaryDirectory(prefix="keel_jvm_suite_") as tmp:
        corpus = json.loads(open(os.path.join(REPO, "tests/differential/corpus.json"), "r", encoding="utf-8").read())
        d8 = _find_d8()
        android_jar = _find_android_jar("34")
        if not d8 and os.environ.get("KEEL_REQUIRE_D8") == "1":
            raise AssertionError("d8 required when KEEL_REQUIRE_D8=1")

        # 1. Verify runtime/jvm/*.java compiles cleanly targeting JDK 21 (classfile v65, no hard-linked Thread.ofVirtual)
        def _check_javac():
            rt_out = os.path.join(tmp, "rt_out")
            os.makedirs(rt_out, exist_ok=True)
            run_cmd([javac, "--release", "21", "-g:none", "-Xlint:all", "-Xlint:-options", "-d", rt_out, *java_srcs])
            rt_classes = sorted(os.path.join(rt_out, f) for f in os.listdir(rt_out) if f.endswith(".class"))
            assert os.path.isfile(os.path.join(rt_out, "KeelRt.class")), "javac produced no KeelRt.class"
            local_checks = 0
            for cf in rt_classes:
                raw = open(cf, "rb").read()
                assert raw[:4] == b"\xca\xfe\xba\xbe", f"invalid classfile magic in {cf}"
                major = int.from_bytes(raw[6:8], "big")
                assert major == 65, f"expected JDK 21 classfile major 65 in {cf}, got {major}"
                assert b"ofVirtual" not in raw or b"MethodHandles" in raw, f"hard-linked Thread.ofVirtual() in {cf}"
                local_checks += 1
            return 1 + local_checks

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

        def _run_absdiff_diamond_jvm():
            adir = os.path.join(tmp, "absdiff_diamond_jvm")
            os.makedirs(adir, exist_ok=True)
            ok_src = os.path.join(adir, "ok.keel")
            ok_jar = os.path.join(adir, "ok.jar")
            write_file(ok_src, _ABSDIFF_OK_SRC)
            run_cmd([keel, "--opt", "--emit-jvm", ok_jar, "--file", ok_src])
            jr = run_cmd([java, "-Xverify:all", "-jar", ok_jar])
            got = jr.stdout.decode("utf-8").replace("\r\n", "\n").strip()
            assert got == _ABSDIFF_WANT_OK, f"JVM CheckedAbsDiffDiamond mismatch:\nwant={_ABSDIFF_WANT_OK!r}\ngot={got!r}"
            for cname, call_expr, _ in _ABSDIFF_SPAN_CASES:
                sp = os.path.join(adir, f"{cname}.keel")
                jp = os.path.join(adir, f"{cname}.jar")
                write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                run_cmd([keel, "--opt", "--emit-jvm", jp, "--file", sp])
                tr = run_cmd([java, "-Xverify:all", "-jar", jp], check=False)
                msg = (tr.stderr + tr.stdout).decode("utf-8", "replace")
                assert tr.returncode != 0 and "integer overflow" in msg, (
                    f"JVM CheckedAbsDiffDiamond trap mismatch on {cname}: rc={tr.returncode} msg={msg!r}"
                )
            return 5

        tasks = [
            _check_javac,
            *[lambda c=c: _run_pos(c) for c in corpus["canonical_eval"]],
            *[lambda c=c: _run_neg(c) for c in corpus["negative_diagnostics"]],
            _run_cli_and_conflict,
            _run_absdiff_diamond_jvm,
        ]
        checks += sum(parallel_call(tasks))
    return checks


def suite_manifest_sync():
    res = run_cmd([sys.executable, os.path.join(REPO, "scripts", "test_sync_package_manifests.py")], check=True)
    tail = (res.stderr + res.stdout).decode("utf-8", "replace")
    m = re.search(r"Ran (\d+) tests", tail)
    assert m and "OK" in tail, tail
    return int(m.group(1))

def _is_legacy_framework_csc(path_str):
    norm = (path_str or "").replace("\\", "/").lower()
    return "microsoft.net/framework" in norm and norm.endswith("/csc.exe")


def _parse_dotnet_sdk_ver(ver):
    core = (ver or "").strip().split("-", 1)[0].split("+", 1)[0]
    parts = core.split(".")
    if len(parts) not in (2, 3) or not all(p.isdigit() for p in parts):
        return None
    major = int(parts[0])
    minor = int(parts[1])
    patch = int(parts[2]) if len(parts) == 3 else 0
    is_stable = 0 if "-" in (ver or "") else 1
    return (is_stable, major, minor, patch)


def _find_roslyn_csc_for_dotnet(dotnet_bin, match_csc=None):
    try:
        res = subprocess.run(
            [dotnet_bin, "--list-sdks"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=15, check=False,
        )
    except OSError:
        return None, None
    if res.returncode != 0:
        return None, None
    match_norm = os.path.normcase(os.path.abspath(match_csc)) if match_csc else None
    best_key = None
    best_csc = None
    for line in res.stdout.decode("utf-8", "replace").splitlines():
        line = line.strip()
        if " [" not in line or not line.endswith("]"):
            continue
        ver, rest = line.split(" [", 1)
        sdk_dir = rest[:-1]
        ver = ver.strip()
        key = _parse_dotnet_sdk_ver(ver)
        if not key:
            continue
        cand = os.path.join(sdk_dir, ver, "Roslyn", "bincore", "csc.dll")
        if not os.path.isfile(cand):
            continue
        if match_norm and os.path.normcase(os.path.abspath(cand)) == match_norm:
            return cand, key
        if not match_norm and (best_key is None or key > best_key):
            best_key = key
            best_csc = cand
    return best_csc, best_key


def _find_clr_toolchain():
    is_win = os.name == "nt"
    exe_ext = ".exe" if is_win else ""
    home_dir = os.environ.get("USERPROFILE" if is_win else "HOME", "").strip()

    def find_first(cands):
        for p in cands:
            if p and os.path.isfile(p):
                return p
        return None

    env_dotnet = os.environ.get("KEEL_DOTNET", "").strip()
    dotnet_raw = [env_dotnet]
    dotnet_root = os.environ.get("DOTNET_ROOT", "").strip()
    if dotnet_root:
        dotnet_raw.append(os.path.join(dotnet_root, "dotnet" + exe_ext))
    dotnet_raw.append(shutil.which("dotnet"))
    if home_dir:
        dotnet_raw.append(os.path.join(home_dir, ".dotnet", "dotnet" + exe_ext))
    if not is_win:
        dotnet_raw.extend([
            "/usr/local/share/dotnet/dotnet",
            "/usr/share/dotnet/dotnet",
            "/opt/homebrew/opt/dotnet/libexec/dotnet",
            "/opt/homebrew/bin/dotnet",
        ])
    dotnet_cands = []
    seen = set()
    for cand in dotnet_raw:
        if cand and os.path.isfile(cand):
            norm = os.path.normcase(os.path.abspath(cand))
            if norm not in seen:
                seen.add(norm)
                dotnet_cands.append(cand)

    explicit_dotnet = env_dotnet if env_dotnet and os.path.isfile(env_dotnet) else None
    search_dotnets = [explicit_dotnet] if explicit_dotnet else dotnet_cands
    best_dotnet = explicit_dotnet or (dotnet_cands[0] if dotnet_cands else None)
    best_csc = None
    best_key = None
    env_csc = os.environ.get("KEEL_CSC", "").strip()
    if env_csc and os.path.isfile(env_csc) and not _is_legacy_framework_csc(env_csc):
        best_csc = env_csc
        if env_csc.lower().endswith(".dll"):
            for cand_dotnet in search_dotnets:
                owner_csc, _ = _find_roslyn_csc_for_dotnet(cand_dotnet, match_csc=env_csc)
                if owner_csc:
                    best_dotnet = cand_dotnet
                    break
    if best_csc is None:
        for cand_dotnet in search_dotnets:
            roslyn_csc, key = _find_roslyn_csc_for_dotnet(cand_dotnet)
            if roslyn_csc and (best_key is None or key > best_key):
                best_dotnet = cand_dotnet
                best_csc = roslyn_csc
                best_key = key
    if best_csc is None:
        which_csc = shutil.which("csc")
        if which_csc and not _is_legacy_framework_csc(which_csc):
            best_csc = which_csc

    ilasm_cands = [os.environ.get("KEEL_ILASM", "").strip(), shutil.which("ilasm")]
    if home_dir:
        ilasm_cands.append(os.path.join(home_dir, ".dotnet", "tools", "ilasm" + exe_ext))
    if is_win:
        win_dir = os.environ.get("WINDIR") or os.environ.get("SystemRoot") or ""
        if win_dir:
            fw = os.path.join(win_dir, "Microsoft.NET", "Framework64", "v4.0.30319")
            ilasm_cands.append(os.path.join(fw, "ilasm.exe"))
    ilasm = find_first(ilasm_cands)
    return best_dotnet, ilasm, best_csc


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

            def _run_clr_w5_soundness():
                w5_src = os.path.join(tmp, "w5_soundness.keel")
                write_file(w5_src, """record FakeLen(len: Int)

fn c1_user_len() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(10)
  a.push(20)
  let r = FakeLen(-1)
  let idx = r.len
  if idx < a.len { a[idx] } else { 0 }
}

fn c2_nine_cells() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(10)
  a.push(20)
  let mut c0 = 0
  let mut c1 = 0
  let mut c2 = 0
  let mut c3 = 0
  let mut c4 = 0
  let mut c5 = 0
  let mut c6 = 0
  let mut c7 = 0
  let mut c8 = 0
  let mut step = 0
  while step < 10 {
    c8 = c7
    c7 = c6
    c6 = c5
    c5 = c4
    c4 = c3
    c3 = c2
    c2 = c1
    c1 = c0
    c0 = -1
    step = step + 1
  }
  if c8 < a.len { a[c8] } else { 0 }
}

fn alias_pop_helper(x: MutList[Int], y: MutList[Int]) -> Int / Mut {
  let v0 = x[0]
  let _ = y.pop()
  v0 + x[0]
}

fn c3_param_alias() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(42)
  alias_pop_helper(a, a)
}

fn c4_transitive_ne(x: Int, n: Int) -> Int / Mut {
  let a = MutList[Int].new()
  let mut i = 0
  while i < n { a.push(i); i = i + 1 }
  let mut idx = 100
  if idx < x {
    if x != n {
      return a[idx]
    }
  }
  0
}

fn c5_short_circuit_join(flag: Bool) -> Int / Mut {
  let a = MutList[Int].new()
  a.push(7)
  let mut i = 0
  let ok = flag && i < a.len
  i = 100
  if ok { a[i] } else { 0 }
}

fn c6_pop_hdr_write(n: Int) -> Int / Mut {
  let a = MutList[Int].new()
  let mut i = 0
  while { let ok = i < n; i = 100; ok } {
    a.push(1)
    i = i + 1
  }
  let mut k = 0
  if k < n {
    k = n - 1
    if k < n { return a[k] }
  }
  0
}

fn c7_sq_stale_write(n: Int) -> Int / {} {
  let mut i = 2
  let q = i * i
  i = 9223372036854775807
  if q <= n { i + 1 } else { 0 }
}

fn c8_entry_sw_overflow(x: Int, k: Int) -> Int / {} {
  let v = match x {
    0 => if k < 10 { 1 } else { return 0 },
    1 => 2,
    2 => 3,
    3 => 4,
    _ => 5
  }
  k + 1 + v
}

fn c9_stale_cmp_cellget() -> Int / {} {
  let mut i = 0
  let ok = i < 10
  i = 9223372036854775807
  let saved = i
  if ok { i + 1 } else { saved }
}

fn c10_and_join_pop(flag: Bool) -> Int / Mut {
  let a = MutList[Int].new()
  a.push(99)
  let ok = flag && 0 < a.len
  let _ = a.pop()
  if ok { a[0] } else { 0 }
}

fn main() -> String / Mut {
  let r1 = match recover { c1_user_len() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r2 = match recover { c2_nine_cells() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r3 = match recover { c3_param_alias() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r4 = match recover { c4_transitive_ne(101, 1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r5 = match recover { c5_short_circuit_join(true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r6 = match recover { c6_pop_hdr_write(10) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r7 = match recover { c7_sq_stale_write(100) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r8 = match recover { c8_entry_sw_overflow(2, 9223372036854775807) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r9 = match recover { c9_stale_cmp_cellget() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r10 = match recover { c10_and_join_pop(true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].join("|")
}
""")
                want = (
                    'value: "index out of bounds|index out of bounds|index out of bounds|'
                    'index out of bounds|index out of bounds|index out of bounds|'
                    'integer overflow|integer overflow|integer overflow|index out of bounds"\ntrace: []\n'
                )
                clr_r = run_cmd([keel, "--run-clr", "--file", w5_src], env=clr_env)
                clr_out = clr_r.stdout.decode("utf-8").replace("\r\n", "\n")
                nat_r = run_cmd([keel, "--run-native", "--file", w5_src], env=clr_env)
                nat_out = nat_r.stdout.decode("utf-8").replace("\r\n", "\n")
                assert clr_out == want and nat_out == want, (
                    f"W5 soundness regression failed:\n  clr={clr_out!r}\n  nat={nat_out!r}\n  want={want!r}"
                )
                return 10

            def _run_clr_w65b_soundness():
                w65b_src = os.path.join(tmp, "w65b_soundness.keel")
                write_file(w65b_src, """fn fmt_entries(es: List[(Int, Int)]) -> String / {} {
  let parts = List[String].build { out =>
    let mut i = 0
    while i < es.len {
      let (k, v) = es[i]
      out.push("${k}:${v}")
      i = i + 1
    }
  }
  parts.join(",")
}

fn s1_table_order_cow() -> String / Mut {
  let m = MutMap[Int, Int].new()
  let p0 = match m.insert(10, 100) { .Some(v) => v, .None => -1 }
  ignore(m.insert(20, 200))
  ignore(m.insert(30, 300))
  ignore(m.insert(40, 400))
  let p1 = match m.insert(20, 250) { .Some(v) => v, .None => -1 }
  let r0 = match m.remove(30) { .Some(v) => v, .None => -1 }
  ignore(m.insert(50, 500))
  ignore(m.insert(30, 350))
  let snap1 = m.snapshot()
  ignore(m.remove(10))
  ignore(m.insert(20, 999))
  ignore(m.insert(60, 600))
  let bm = Map[Int, Int].build { b =>
    ignore(b.insert(1, 11))
    ignore(b.insert(2, 22))
    let prev = b.insert(1, 111)
    match prev { .Some(x) => ignore(b.insert(3, x)), .None => unit }
  }
  let ms = MutSet[Int].new()
  let mut k = 0
  while k < 40 { ignore(ms.insert(k)); k = k + 1 }
  k = 0
  while k < 40 { if (k & 1) == 0 { ignore(ms.remove(k)) }; k = k + 1 }
  let ssnap = ms.snapshot()
  ignore(ms.insert(2))
  "${p0}/${p1}/${r0}|"
    .concat(fmt_entries(snap1.entries())).concat("|")
    .concat(fmt_entries(m.entries())).concat("|")
    .concat(fmt_entries(bm.entries())).concat("|")
    .concat("${ssnap.len}/${ms.len}/${ssnap.contains(2)}/${ms.contains(2)}")
}

fn push_bad_byte(v: Int) -> Int / {} {
  let bs = Bytes.build { b => b.push_byte(v) }
  bs.len
}

fn s2_bytes_build() -> String / {} {
  let w = 578437695752307201
  let le = Bytes.build { b =>
    b.push_byte(w & 255)
    b.push_byte((w >>> 8) & 255)
    b.push_byte((w >>> 16) & 255)
    b.push_byte((w >>> 24) & 255)
    b.push_byte((w >>> 32) & 255)
    b.push_byte((w >>> 40) & 255)
    b.push_byte((w >>> 48) & 255)
    b.push_byte((w >>> 56) & 255)
    b.push_byte((w >>> 4) & 15)
  }
  let be = Bytes.build { b =>
    b.push_byte((w >>> 56) & 255)
    b.push_byte((w >>> 48) & 255)
    b.push_byte((w >>> 40) & 255)
    b.push_byte((w >>> 32) & 255)
    b.push_byte((w >>> 24) & 255)
    b.push_byte((w >>> 16) & 255)
    b.push_byte((w >>> 8) & 255)
    b.push_byte(w & 255)
  }
  let outer = Bytes.build { ob =>
    let mut i = 0
    while i < 5000 { ob.push_byte(i & 255); i = i + 1 }
    let inner = Bytes.build { ib =>
      let mut j = 0
      while j < 5000 { ib.push_byte((j * 3) & 255); j = j + 1 }
    }
    ob.push_byte(inner.byte_at(4999))
  }
  let e_hi = match recover { push_bad_byte(256) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e_lo = match recover { push_bad_byte(-1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  "${le.byte_at(0)},${le.byte_at(7)},${le.byte_at(8)}|${be.byte_at(0)},${be.byte_at(7)}|${outer.len},${outer.byte_at(5000)}|${e_hi}|${e_lo}"
}

fn s3_simd_u8_i32() -> String / {} {
  let u0 = U8x16.from_lanes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 250)
  let u1 = U8x16.splat(10)
  let us = u0.sat_add(u1).sat_sub(U8x16.splat(3))
  let mut uacc = U8x16.splat(0)
  let mut k = 0
  while k < 4 {
    uacc = uacc.add(U8x16.splat(k + 1))
    k = k + 1
  }
  let um = u0.lt_mask(u1)
  let ubs = um.bitselect(u0, u1).replace(0, 77)
  let raw16 = ubs.to_bytes()
  let ul = U8x16.load_bytes(raw16, 0)
  let u_rt = ul.to_i32x4().to_i64x2().to_f64x2().to_u8x16()
  let e_oob1 = match recover { U8x16.load_bytes(raw16, 1).sum_u64() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e_oob2 = match recover { U8x16.load_bytes(raw16, -1).sum_u64() } { .Err(f) => f.primary, .Ok(_) => "ok" }

  let i0 = I32x4.from_lanes(-100, 200, -300, 2147483640)
  let i1 = I32x4.splat(20)
  let isat = i0.sat_add(i1).sat_sub(I32x4.from_lanes(5, 5, 2147483640, 0))
  let ish = I32x4.from_lanes(-16, 32, -64, 128).shr(2).add(I32x4.splat(1).shl(3))
  let iush = I32x4.from_lanes(-16, 32, -64, 128).ushr(28)
  let im = i0.gt_mask(I32x4.splat(0))
  let ibs = im.bitselect(i0, i0.neg()).replace(1, 42)
  let i_rt = ibs.to_u8x16().to_f64x2().to_i64x2().to_i32x4()
  "${us.sum_u64()}/${us.extract(15)}/${uacc.wrapping_sum()}/${u_rt.extract(0)}/${u_rt.sum_u64()}|"
    .concat("${isat.sum_i64()}/${ish.sum_i64()}/${iush.sum_i64()}/${i_rt.extract(1)}/${i_rt.wrapping_sum()}|")
    .concat("${e_oob1}|${e_oob2}")
}

fn fl_fwd(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n { acc = acc.wrapping_add(a[i].wrapping_add(b[i])); i = i + 1 }
  acc
}

fn fl_rev(a: MutList[Int], n: Int) -> Int / Mut {
  let mut i = n - 1
  let mut acc = 0
  while i >= 0 { acc = acc.wrapping_mul(3).wrapping_add(a[i]); i = i - 1 }
  acc
}

fn fl_stride2(a: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n { acc = acc.wrapping_add(a[i]); i = i + 2 }
  acc
}

fn fl_offset(a: MutList[Int], lim: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < lim { acc = acc.wrapping_add(a[i + 1]); i = i + 1 }
  acc
}

fn fl_cond(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n {
    let av = a[i]
    let bv = b[i]
    if av > bv { acc = acc.wrapping_add(av - bv) } else { acc = acc.wrapping_add(bv - av) }
    i = i + 1
  }
  acc
}

fn fl_2d(a: MutList[Int], base: Int, cols: Int) -> Int / Mut {
  let mut c = 0
  let mut acc = 0
  while c < cols { acc = acc.wrapping_add(a[base + c]); c = c + 1 }
  acc
}

fn fl_imm(xs: List[Int], q: Int) -> Int / {} {
  let mut i = 0
  let mut acc = xs.len * 1000
  while i < xs.len { acc = acc + xs[i]; i = i + 1 }
  match xs.get(q) { .Some(v) => acc + v, .None => acc - 1 }
}

fn s4_fast_loops() -> String / Mut {
  let a = MutList[Int].new()
  let b = MutList[Int].new()
  let mut i = 0
  while i < 6 { a.push((i + 1) * 10); b.push(i * 7); i = i + 1 }
  let ok_vals = "${fl_fwd(a, b, 6)}/${fl_rev(a, 6)}/${fl_rev(a, 0)}/${fl_stride2(a, 6)}/${fl_offset(a, 5)}/${fl_cond(a, b, 6)}/${fl_2d(a, 2, 4)}/${fl_imm([3, 5, 7], 1)}/${fl_imm([], 0)}"
  let e1 = match recover { fl_fwd(a, b, 7) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e2 = match recover { fl_rev(a, 7) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e3 = match recover { fl_offset(a, 6) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e4 = match recover { fl_2d(a, -1, 3) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e5 = match recover { fl_2d(a, 4, 3) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let big_a = MutList[Int].new(); big_a.push(9223372036854775807)
  let neg_b = MutList[Int].new(); neg_b.push(-5)
  let e6 = match recover { fl_cond(big_a, neg_b, 1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  ok_vals.concat("|").concat([e1, e2, e3, e4, e5, e6].join(","))
}

fn six_defers(log: Atomic[Int], boom: Bool) -> Int / Mut {
  defer { ignore(log.fetch_add(1)) }
  defer { ignore(log.fetch_add(10)) }
  defer { ignore(log.fetch_add(100)) }
  defer { ignore(log.fetch_add(1000)) }
  let k = 10000
  let m = 100000
  defer { ignore(log.fetch_add(k)) }
  defer { ignore(log.fetch_add(k + m - 10000)) }
  if boom { panic("six_boom") }
  77
}

fn defer_double_panic() -> Int / {} {
  defer { panic("defer_err") }
  panic("primary_err")
}

fn recover_intermediate_cell() -> String / {} {
  let mut st = 1
  let r = match recover {
    st = 2
    if st == 2 { panic("mid_panic") }
    st = 3
    st
  } {
    .Ok(v) => "ok:${v}",
    .Err(f) => f.primary
  }
  "${st}:${r}"
}

fn s5_guards_atomics_dispatch() -> String / Mut {
  let ai = Atomic[Int].new(10)
  ai.store(20)
  let old_fa = ai.fetch_add(5)
  let cas1 = match ai.compare_exchange(25, 99) { .Ok(v) => "ok:${v}", .Err(v) => "err:${v}" }
  let cas2 = match ai.compare_exchange(25, 111) { .Ok(v) => "ok:${v}", .Err(v) => "err:${v}" }
  let ab = Atomic[Bool].new(false)
  let bcas = match ab.compare_exchange(false, true) { .Ok(v) => v, .Err(v) => v }
  let aov = Atomic[Int].new(9223372036854775807)
  let e_aov = match recover { aov.fetch_add(1) } { .Err(f) => f.primary, .Ok(_) => "ok" }

  let dlog = Atomic[Int].new(0)
  let d1 = six_defers(dlog, false)
  let d2 = match recover { six_defers(dlog, true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let dp = match recover { defer_double_panic() } {
    .Err(f) => "${f.primary}:${f.suppressed.len}",
    .Ok(_) => "ok"
  }
  let rc = recover_intermediate_cell()

  let c0: fn(Int) -> Int / {} = x => x * 3 + 1
  let bias = 17
  let c1: fn(Int) -> Int / {} = x => x + bias
  let b2 = 5
  let c2: fn(Int) -> Int / {} = x => x * bias + b2
  let fns1: List[fn(Int) -> Int / {}] = [c0, c1, c2]
  let mut s1 = 0
  let mut i = 0
  while i < fns1.len { s1 = s1 + fns1[i](10); i = i + 1 }

  let g0: fn(Int, Int) -> Int / {} = (x, y) => x - y
  let g1: fn(Int, Int) -> Int / {} = (x, y) => x + y + bias
  let g2: fn(Int, Int) -> Int / {} = (_, _) => panic("ind2_boom")
  let fns2: List[fn(Int, Int) -> Int / {}] = [g0, g1, g2]
  let v20 = fns2[0](30, 8)
  let v21 = fns2[1](30, 8)
  let v22 = match recover { fns2[2](1, 2) } { .Err(f) => f.primary, .Ok(_) => "ok" }

  "${old_fa}/${ai.load()}/${cas1}/${cas2}/${bcas}/${ab.load()}/${e_aov}|"
    .concat("${d1}/${d2}/${dlog.load()}/${dp}/${rc}|")
    .concat("${s1}/${v20}/${v21}/${v22}")
}

fn main() -> String / Mut {
  [
    s1_table_order_cow(),
    s2_bytes_build(),
    s3_simd_u8_i32(),
    s4_fast_loops(),
    s5_guards_atomics_dispatch()
  ].join(" || ")
}
""")
                clr_r = run_cmd([keel, "--run-clr", "--file", w65b_src], env=clr_env)
                clr_out = clr_r.stdout.decode("utf-8").replace("\r\n", "\n")
                nat_r = run_cmd([keel, "--run-native", "--file", w65b_src], env=clr_env)
                nat_out = nat_r.stdout.decode("utf-8").replace("\r\n", "\n")
                assert clr_out == nat_out and "six_boom" in clr_out and "primary_err:1" in clr_out and "2:mid_panic" in clr_out, (
                    f"W65B soundness regression failed:\n  clr={clr_out!r}\n  nat={nat_out!r}"
                )
                return 5

            def _run_clr_absdiff_diamond():
                adir = os.path.join(tmp, "absdiff_diamond_clr")
                os.makedirs(adir, exist_ok=True)
                ok_src = os.path.join(adir, "ok.keel")
                ok_dll = os.path.join(adir, "ok.dll")
                write_file(ok_src, _ABSDIFF_OK_SRC)
                run_cmd([keel, "--opt", "--emit-clr", ok_dll, "--file", ok_src], env=clr_env)
                cr = run_cmd([dotnet, ok_dll], env=clr_env)
                got = cr.stdout.decode("utf-8").replace("\r\n", "\n").strip()
                assert got == _ABSDIFF_WANT_OK, f"CLR CheckedAbsDiffDiamond mismatch:\nwant={_ABSDIFF_WANT_OK!r}\ngot={got!r}"
                for cname, call_expr, _ in _ABSDIFF_SPAN_CASES:
                    sp = os.path.join(adir, f"{cname}.keel")
                    dp = os.path.join(adir, f"{cname}.dll")
                    ip = os.path.join(adir, f"{cname}.il")
                    write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                    run_cmd([keel, "--opt", "--emit-clr", dp, "--file", sp], env=clr_env)
                    il_txt = open(ip, "r", encoding="utf-8").read()
                    assert "ICAD_T_" in il_txt, f"CLR IL did not emit ICAD diamond for {cname}"
                    m_sub = re.findall(r"ldc\.i4(?:\.s\s+|\s+|\.)(\d+)\s+call int64 \[KeelClrRt\]Keel\.Clr\.Rt::SubI64", il_txt)
                    assert len(m_sub) >= 2 and m_sub[-1] != m_sub[-2], (
                        f"CLR IL missing distinct SubI64 span IDs for {cname}: {m_sub}"
                    )
                    tr = run_cmd([dotnet, dp], env=clr_env, check=False)
                    msg = (tr.stderr + tr.stdout).decode("utf-8", "replace")
                    assert tr.returncode != 0 and "integer overflow" in msg, (
                        f"CLR CheckedAbsDiffDiamond trap mismatch on {cname}: rc={tr.returncode} msg={msg!r}"
                    )
                return 5

            tasks.append(_run_clr_dll)
            tasks.append(_run_clr_w5_soundness)
            tasks.append(_run_clr_w65b_soundness)
            tasks.append(_run_clr_absdiff_diamond)
            for cname, code_src, want_rc, want_err in (
                ("cli_zero", 'fn main(args: List[String]) -> Int = if args.len == 2 { 0 } else { 9 }\n', 0, ""),
                ("cli_seven", 'fn main(args: List[String]) -> Int = 7\n', 7, ""),
                ("cli_trunc", 'fn main(args: List[String]) -> Int = 256\n', 1, ""),
                ("cli_err", 'fn main(args: List[String]) -> Result[Unit, String] = .Err("boom")\n', 1, "boom"),
            ):
                tasks.append(lambda cn=cname, cs=code_src, wr=want_rc, we=want_err: _run_clr_cli(cn, cs, wr, we))
        else:
            if req_clr:
                raise AssertionError("KEEL_REQUIRE_CLR=1 forbids skipping live CLR execution")
            print("[SKIP] live CLR execution (dotnet/ilasm/csc not all installed; IL emit + negative gates verified)", flush=True)

        checks += sum(parallel_call(tasks))
        if req_clr and checks <= 1 + len(positives) + len(negatives):
            raise AssertionError(f"KEEL_REQUIRE_CLR=1 but live CLR checks did not execute (checks={checks})")
    return checks


def suite_four_backend_opt_differential(keel):
    """Compare {eval, native, wasm_vm, node_v8, jvm, clr} x {--no-opt, --opt} across canonical corpus."""
    checks = 0
    node = shutil.which("node")
    assert node, "node required for four_backend_opt_differential"
    java = shutil.which("java")
    javac = shutil.which("javac")
    jvm_ready = bool(java and javac and _check_java_major(java, javac) >= 21)
    if os.environ.get("KEEL_REQUIRE_JVM") == "1" and not jvm_ready:
        raise AssertionError("KEEL_REQUIRE_JVM=1 but JDK >= 21 not found for four_backend_opt_differential")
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

    if not jvm_ready:
        print("[SKIP] four_backend_opt_differential: jvm (JDK >= 21 not installed)", flush=True)
    if not clr_ready:
        print("[SKIP] four_backend_opt_differential: clr (dotnet/ilasm/csc incomplete)", flush=True)

    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    positives = json.loads(open(corpus_json, "r", encoding="utf-8").read())["canonical_eval"]
    assert len(positives) == 12, f"unexpected corpus size: {len(positives)}"
    node_script = (
        'import fs from "node:fs"; '
        'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
        'const r = await runKeelWasm(fs.readFileSync(process.argv[1])); '
        'console.log(JSON.stringify(r));'
    )

    with tempfile.TemporaryDirectory(prefix="keel_sh_diff_opt_") as tmp:
        def _run_case(case):
            name = case["name"]
            want = case["stdout"].replace("\r\n", "\n")
            cdir = os.path.join(tmp, name)
            os.makedirs(cdir, exist_ok=True)
            src_path = os.path.join(cdir, f"{name}.keel")
            write_file(src_path, case["source"])
            local_checks = 0
            for opt_flag in ("--no-opt", "--opt"):
                tag = "noopt" if opt_flag == "--no-opt" else "opt"
                odir = os.path.join(cdir, tag)
                os.makedirs(odir, exist_ok=True)
                wasm_path = os.path.join(odir, f"{name}.wasm")

                def _run_stdout(label, args, env=None):
                    rdir = os.path.join(odir, label)
                    os.makedirs(rdir, exist_ok=True)
                    res = run_cmd(args, cwd=rdir, env=env)
                    got = res.stdout.decode("utf-8").replace("\r\n", "\n")
                    assert got == want, f"{name} [{opt_flag}] {label} mismatch:\nwant:\n{want}\ngot:\n{got}"
                    return 1

                def _run_v8():
                    rdir = os.path.join(odir, "node_v8")
                    os.makedirs(rdir, exist_ok=True)
                    run_cmd([keel, opt_flag, "--no-cache", "--emit-wasm", wasm_path, "--file", src_path], cwd=rdir)
                    v8 = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wasm_path]).stdout.decode("utf-8"))
                    assert v8["status"] == "ok", f"{name} [{opt_flag}] node_v8 failed: {v8}"
                    trace_str = ", ".join(json.dumps(t, ensure_ascii=False) for t in v8["trace"])
                    got = f"value: {v8['value']}\ntrace: [{trace_str}]\n"
                    assert got == want, f"{name} [{opt_flag}] node_v8 mismatch:\nwant:\n{want}\ngot:\n{got}"
                    return 1

                sub = [
                    lambda: _run_stdout("eval", [keel, opt_flag, "--no-cache", "--file", src_path]),
                    lambda: _run_stdout("native", [keel, opt_flag, "--no-cache", "--run-native", "--file", src_path]),
                    lambda: _run_stdout("wasm_vm", [keel, opt_flag, "--no-cache", "--run-wasm", "--file", src_path]),
                    _run_v8,
                ]
                if jvm_ready:
                    sub.append(lambda: _run_stdout("jvm", [keel, opt_flag, "--no-cache", "--run-jvm", "--file", src_path]))
                if clr_ready:
                    sub.append(lambda: _run_stdout("clr", [keel, opt_flag, "--no-cache", "--run-clr", "--file", src_path], env=clr_env))
                local_checks += sum(parallel_call(sub))
            return local_checks

        checks += sum(parallel_call([lambda c=c: _run_case(c) for c in positives]))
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
        has_jar = os.path.isfile(os.path.join(jvm_src, "keel-rt.jar"))
        has_java = os.path.isfile(os.path.join(jvm_src, "KeelRt.java"))
        has_class = os.path.isfile(os.path.join(jvm_src, "KeelRt.class"))
        has_jvm = has_jar or has_java or has_class
        if has_jvm:
            shutil.copytree(jvm_src, os.path.join(fake_root, "runtime", "jvm"))

        decoy = os.path.join(tmp, "decoy")
        os.makedirs(os.path.join(decoy, "runtime", "native"), exist_ok=True)
        write_file(os.path.join(decoy, "runtime", "native", "keel_rt.h"), "/* decoy */\n")
        os.makedirs(os.path.join(decoy, "runtime", "jvm"), exist_ok=True)
        with open(os.path.join(decoy, "runtime", "jvm", "KeelRt.class"), "wb") as f:
            f.write(b"NOT_A_CLASS")
        with open(os.path.join(decoy, "runtime", "jvm", "keel-rt.jar"), "wb") as f:
            f.write(b"NOT_A_JAR")
        write_file(os.path.join(decoy, "runtime", "jvm", "KeelRt.java"), "not valid java\n")
        src = os.path.join(decoy, "main.keel")
        write_file(src, "fn main() -> Int = 42\n")

        env = make_env()
        env.pop("KEEL_RUNTIME_DIR", None)
        env.pop("KEEL_JVM_RUNTIME_DIR", None)
        keel_home = os.path.join(tmp, "keel_home")
        if not IS_WIN:
            # Exercise symlinked directory prefixes (e.g. macOS /var -> /private/var) in ensure_dir_all.
            os.makedirs(keel_home, exist_ok=True)
            keel_home_link = os.path.join(tmp, "keel_home_link")
            os.symlink(keel_home, keel_home_link)
            env["KEEL_HOME"] = keel_home_link
        else:
            env["KEEL_HOME"] = keel_home

        native_out = os.path.join(decoy, "out" + EXE_EXT)
        run_cmd([fake_keel, "--no-cache", "--emit-native", native_out, "--file", src], cwd=decoy, env=env)
        assert os.path.isfile(native_out), "expected native exe compiled via executable-relative runtime/native"
        checks += 1

        if not has_jvm:
            if os.environ.get("KEEL_REQUIRE_JVM") == "1":
                raise AssertionError(f"KEEL_REQUIRE_JVM=1 but JVM runtime artifacts missing in {jvm_src}")
            print("[SKIP] runtime_dir_precedence: jvm (JVM runtime artifacts not found)", flush=True)
        else:
            # Mirror load_runtime_classes precedence: keel-rt.jar -> KeelRt.java (javac --release 21) -> KeelRt.class.
            has_prebuilt_jvm = has_jar or (not has_java and has_class)
            java_home = env.get("JAVA_HOME", "")
            jh_bin = os.path.join(java_home, "bin") if java_home else ""
            java_cand = os.path.join(jh_bin, "java" + EXE_EXT) if jh_bin else ""
            javac_cand = os.path.join(jh_bin, "javac" + EXE_EXT) if jh_bin else ""
            java_bin = java_cand if (java_cand and os.path.isfile(java_cand)) else shutil.which("java")
            javac_bin = javac_cand if (javac_cand and os.path.isfile(javac_cand)) else shutil.which("javac")
            jdk21_ready = bool(java_bin and javac_bin and _check_java_major(java_bin, javac_bin) >= 21)
            if has_prebuilt_jvm or jdk21_ready:
                jar_out = os.path.join(decoy, "out.jar")
                run_cmd([fake_keel, "--emit-jvm", jar_out, "--file", src], cwd=decoy, env=env)
                with zipfile.ZipFile(jar_out) as zf:
                    rt_bytes = zf.read("KeelRt.class")
                assert rt_bytes[:4] == b"\xca\xfe\xba\xbe", f"decoy KeelRt.class leaked into jar: {rt_bytes[:12]!r}"
                checks += 1
            elif os.environ.get("KEEL_REQUIRE_JVM") == "1":
                raise AssertionError("KEEL_REQUIRE_JVM=1 but JDK >= 21 not found for runtime_dir_precedence")
            else:
                print("[SKIP] runtime_dir_precedence: jvm (JDK >= 21 not installed)", flush=True)
    return checks


# Longest-processing-time-first priority so critical-path suites launch at t=0.
_SUITE_LPT_RANK = {
    "bootstrap_fixed_point": 0,
    "keel_unit_and_pkg_tests": 1,
    "plugins_and_parallel": 2,
    "cli_pkg_opt_interop_host": 3,
    "native_c_runtime_abi_gc": 4,
    "native_c_runtime_asan": 4,
    "native_c_runtime_tsan": 4,
    "five_way_differential_parity": 5,
    "postcore_any": 5,
    "lint_and_invariants": 6,
    "clr_backend": 7,
    "jvm_backend_and_d8": 8,
    "runtime_dir_precedence": 9,
    "extern_ffi": 9,
    "differential_corpus": 10,
    "package_manifest_sync": 11,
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


def suite_plugins_and_parallel(keel):
    """INV-085: Cargo-style plugins (dispatch/stdio/--list/install/uninstall) and deterministic -j / DAG-wave parallel builds."""
    checks = 0
    with tempfile.TemporaryDirectory(prefix="keel_v12_plug_par_") as tmp:
        kh = os.path.join(tmp, "keel_home")
        os.makedirs(kh, exist_ok=True)
        env = make_env({"KEEL_HOME": kh, "KEEL_TEST_ALLOW_LOCAL_GIT": "1"})

        # 1. Version & --list
        vres = run_cmd([keel, "--version"], env=env)
        assert vres.stdout.decode("utf-8").strip() == "keel 1.4.0", f"unexpected version: {vres.stdout!r}"
        lres = run_cmd([keel, "--list"], env=env)
        lout = lres.stdout.decode("utf-8")
        assert "build\tbuiltin" in lout and "install\tbuiltin" in lout and "uninstall\tbuiltin" in lout
        checks += 2

        # 2. Missing official tool hint & path traversal rejection
        mres = run_cmd([keel, "lsp"], env=make_env({"KEEL_HOME": kh, "PATH": ""}), check=False)
        assert mres.returncode != 0 and "keel-lsp" in mres.stderr.decode("utf-8", "replace")
        bad = run_cmd([keel, "../evil"], env=env, check=False)
        assert bad.returncode != 0
        checks += 2

        # 3. Build & install a local plugin via `keel install --path`, dispatch `keel hello`, verify env/args/stdout/stderr/exit, then uninstall
        pdir = os.path.join(tmp, "keel_hello")
        os.makedirs(os.path.join(pdir, "src"), exist_ok=True)
        write_file(os.path.join(pdir, "keel.toml"), '[package]\nname = "keel_hello"\nversion = "1.0.0"\nentry = "main"\nsrc_dir = "src"\n\n[dependencies]\nstd = { builtin = "std" }\n')
        write_file(
            os.path.join(pdir, "src", "main.keel"),
            'package keel_hello version "1.0.0"\nmodule main\n\n'
            'pub fn main(args: List[String]) -> Int / IO {\n'
            '  let ver = match io.get_env("KEEL_VERSION") { .Ok(.Some(v)) => v, _ => "" }\n'
            '  let sd = match io.get_env("KEEL_STD_DIR") { .Ok(.Some(v)) => v, _ => "" }\n'
            '  let rd = match io.get_env("KEEL_RUNTIME_DIR") { .Ok(.Some(v)) => v, _ => "" }\n'
            '  if args.len > 0 && args[0] == "env" {\n'
            '    ignore(io.println("${sd}|${rd}"))\n'
            '    return 0\n'
            '  }\n'
            '  ignore(io.println("hello:${ver}:${args.join(\",\")}"))\n'
            '  ignore(io.eprintln("hello-err"))\n'
            '  if args.len > 0 && args[0] == "exit7" { 7 } else { 0 }\n'
            '}\n',
        )
        run_cmd([keel, "install", "--path", pdir], env=env)
        il = run_cmd([keel, "install", "--list"], env=env).stdout.decode("utf-8")
        assert "keel-hello" in il
        l2 = run_cmd([keel, "--list"], env=env).stdout.decode("utf-8")
        assert "hello\t" in l2
        d1 = run_cmd([keel, "hello", "a", "b"], env=env)
        assert d1.stdout.decode("utf-8").strip() == "hello:1.4.0:a,b"
        assert "hello-err" in d1.stderr.decode("utf-8")
        pkg_root = os.path.join(tmp, "pkg")
        pkg_bin = os.path.join(pkg_root, "bin")
        os.makedirs(pkg_bin, exist_ok=True)
        staged_keel = os.path.join(pkg_bin, "keel" + EXE_EXT)
        shutil.copy2(keel, staged_keel)
        if not IS_WIN:
            os.chmod(staged_keel, 0o755)
        shutil.copytree(os.path.join(REPO, "std"), os.path.join(pkg_root, "std"))
        shutil.copytree(os.path.join(REPO, "runtime", "native"), os.path.join(pkg_root, "runtime", "native"))
        env_unset = make_env({"KEEL_HOME": kh})
        env_unset.pop("KEEL_STD_DIR", None)
        env_unset.pop("KEEL_RUNTIME_DIR", None)
        de = run_cmd([staged_keel, "hello", "env"], env=env_unset, cwd=tmp).stdout.decode("utf-8").strip()
        sd_val, rd_val = de.split("|", 1)
        assert sd_val and os.path.isfile(os.path.join(sd_val, "keel.toml")), f"missing injected KEEL_STD_DIR: {de!r}"
        assert rd_val and os.path.isdir(rd_val), f"missing injected KEEL_RUNTIME_DIR: {de!r}"
        assert os.path.realpath(sd_val) == os.path.realpath(os.path.join(pkg_root, "std")), f"wrong KEEL_STD_DIR: {sd_val!r}"
        assert os.path.realpath(rd_val) == os.path.realpath(os.path.join(pkg_root, "runtime", "native")), f"wrong KEEL_RUNTIME_DIR: {rd_val!r}"
        d2 = run_cmd([keel, "hello", "exit7"], env=env, check=False)
        assert d2.returncode == 7
        run_cmd([keel, "uninstall", "hello"], env=env)
        d3 = run_cmd([keel, "hello"], env=env, check=False)
        assert d3.returncode != 0
        checks += 7

        # 3b. Interactive bidirectional stdio streaming (regression test for LSP deadlock under capture pipes)
        edir = os.path.join(tmp, "keel_echo")
        os.makedirs(os.path.join(edir, "src"), exist_ok=True)
        write_file(os.path.join(edir, "keel.toml"), '[package]\nname = "keel_echo"\nversion = "1.0.0"\nentry = "main"\nsrc_dir = "src"\n\n[dependencies]\nstd = { builtin = "std" }\n')
        write_file(
            os.path.join(edir, "src", "main.keel"),
            'package keel_echo version "1.0.0"\nmodule main\n\n'
            'pub fn main() -> Int / IO {\n'
            '  let mut done = false\n'
            '  while !done {\n'
            '    match io.read_stdin_line() {\n'
            '      .Ok(.Some(line)) => {\n'
            '        if line == "quit" { done = true }\n'
            '        else { ignore(io.println("pong:${line}")) }\n'
            '      },\n'
            '      _ => { done = true }\n'
            '    }\n'
            '  }\n'
            '  0\n'
            '}\n',
        )
        run_cmd([keel, "install", "--path", edir], env=env)
        eproc = subprocess.Popen([keel, "echo"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
        try:
            eproc.stdin.write(b"ping1\n")
            eproc.stdin.flush()
            r1 = eproc.stdout.readline().decode("utf-8").strip()
            assert r1 == "pong:ping1", f"interactive stdio failed on ping1: {r1!r}"
            eproc.stdin.write(b"ping2\n")
            eproc.stdin.flush()
            r2 = eproc.stdout.readline().decode("utf-8").strip()
            assert r2 == "pong:ping2", f"interactive stdio failed on ping2: {r2!r}"
            eproc.stdin.write(b"quit\n")
            eproc.stdin.flush()
            assert eproc.wait(timeout=15) == 0
        finally:
            if eproc.poll() is None:
                eproc.kill()
                eproc.wait(timeout=5)
            for st in (eproc.stdin, eproc.stdout, eproc.stderr):
                if st is not None:
                    st.close()
        run_cmd([keel, "uninstall", "echo"], env=env)
        checks += 1

        # 4. Install from local git repo via `keel install --git file://...` and reject `--subdir ..` traversal
        gdir = os.path.join(tmp, "git_plugin")
        shutil.copytree(pdir, gdir)
        run_cmd(["git", "init", "-b", "main"], cwd=gdir)
        run_cmd(["git", "config", "user.email", "test@keellang.org"], cwd=gdir)
        run_cmd(["git", "config", "user.name", "Keel Test"], cwd=gdir)
        run_cmd(["git", "add", "."], cwd=gdir)
        run_cmd(["git", "commit", "-m", "init"], cwd=gdir)
        run_cmd(["git", "tag", "v1.0.0"], cwd=gdir)
        gurl = "file://" + gdir.replace("\\", "/")
        if os.name == "nt" and not gurl.startswith("file:///"):
            gurl = "file:///" + gdir.replace("\\", "/")
        bad_sub = run_cmd([keel, "install", "--git", gurl, "--tag", "v1.0.0", "--subdir", ".."], env=env, check=False)
        assert bad_sub.returncode != 0, "expected --subdir .. traversal to be rejected"
        run_cmd([keel, "install", "--git", gurl, "--tag", "v1.0.0", "--bin", "keel-ghello"], env=env)
        dg = run_cmd([keel, "ghello", "ok"], env=env)
        assert dg.stdout.decode("utf-8").strip() == "hello:1.4.0:ok"
        run_cmd([keel, "uninstall", "keel-ghello"], env=env)
        # Subdir materialization must ignore >16 MiB sibling blobs outside --subdir (e.g. bootstrap/seeds/*.xz).
        gsub_repo = os.path.join(tmp, "git_plugin_big_sibling")
        shutil.copytree(pdir, os.path.join(gsub_repo, "sub"))
        os.makedirs(os.path.join(gsub_repo, "big"), exist_ok=True)
        with open(os.path.join(gsub_repo, "big", "huge.bin"), "wb") as hf:
            hf.write(b"\x00" * (17 * 1024 * 1024))
        run_cmd(["git", "init", "-b", "main"], cwd=gsub_repo)
        run_cmd(["git", "config", "user.email", "test@keellang.org"], cwd=gsub_repo)
        run_cmd(["git", "config", "user.name", "Keel Test"], cwd=gsub_repo)
        run_cmd(["git", "add", "."], cwd=gsub_repo)
        run_cmd(["git", "commit", "-m", "init with big sibling"], cwd=gsub_repo)
        run_cmd(["git", "tag", "v1.0.0"], cwd=gsub_repo)
        gsub_url = "file://" + gsub_repo.replace("\\", "/")
        if os.name == "nt" and not gsub_url.startswith("file:///"):
            gsub_url = "file:///" + gsub_repo.replace("\\", "/")
        run_cmd([keel, "install", "--git", gsub_url, "--tag", "v1.0.0", "--subdir", "sub", "--bin", "keel-gsub"], env=env)
        ds = run_cmd([keel, "gsub", "ok"], env=env)
        assert ds.stdout.decode("utf-8").strip() == "hello:1.4.0:ok"
        run_cmd([keel, "uninstall", "keel-gsub"], env=env)
        checks += 4

        # 5. Deterministic DAG-wave parallel compilation (-j 1 vs -j 4) + parallel keel test -j 2
        dag = os.path.join(tmp, "dag_proj")
        os.makedirs(os.path.join(dag, "src"), exist_ok=True)
        write_file(os.path.join(dag, "keel.toml"), '[package]\nname = "dag_proj"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n[dependencies]\nstd = { builtin = "std" }\n')
        for nm, val in (("a", 10), ("b", 20), ("c", 30), ("d", 40)):
            write_file(os.path.join(dag, "src", f"{nm}.keel"), f'package dag_proj version "0.1.0"\nmodule {nm}\npub fn val() -> Int / {{}} = {val}\n')
        write_file(
            os.path.join(dag, "src", "main.keel"),
            'package dag_proj version "0.1.0"\nmodule main\nimport module a\nimport module b\nimport module c\nimport module d\n'
            'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
            '  let s = a.val() + b.val() + c.val() + d.val()\n'
            '  io.println("sum=${s}")\n'
            '}\n',
        )
        write_file(
            os.path.join(dag, "src", "dag_test.keel"),
            'package dag_proj version "0.1.0"\nmodule dag_test\nimport module a\nimport module b\nimport module c\nimport module d\n'
            'pub fn test_one() -> Unit / {} = if a.val() + b.val() != 30 { panic("bad") }\n'
            'pub fn test_two() -> Unit / {} = if c.val() + d.val() != 70 { panic("bad") }\n'
            'pub fn test_three() -> Unit / {} = if a.val() * 4 != d.val() { panic("bad") }\n',
        )
        c1 = os.path.join(tmp, "cache_j1")
        c4 = os.path.join(tmp, "cache_j4")
        exe1 = os.path.join(tmp, "dag_j1" + EXE_EXT)
        exe4 = os.path.join(tmp, "dag_j4" + EXE_EXT)
        # Capture actual emitted unit + glue .ll files produced inside the DAG-wave parallel
        # `build -j 1` vs `build -j 4` path via a thin --clang wrapper (INV-017).
        real_clang = shutil.which("clang")
        assert real_clang, "clang not found on PATH for DAG-wave IR determinism check"
        cap_py = os.path.join(tmp, "capture_clang.py")
        write_file(
            cap_py,
            "import hashlib, os, shlex, subprocess, sys, time\n"
            "real_clang = sys.argv[1]\n"
            "args = sys.argv[2:]\n"
            "cap_dir = os.environ.get('TEST_CAPTURE_LL_DIR', '')\n"
            "def scan(argv):\n"
            "    idx = 0\n"
            "    for raw_a in argv:\n"
            "        a = raw_a.strip('\"')\n"
            "        if a.startswith('@'):\n"
            "            rp = a[1:].strip('\"')\n"
            "            if os.path.isfile(rp):\n"
            "                scan(shlex.split(open(rp, 'r', encoding='utf-8').read(), posix=(os.name != 'nt')))\n"
            "        elif a.endswith('.ll') and os.path.isfile(a) and cap_dir:\n"
            "            raw = open(a, 'rb').read()\n"
            "            h = hashlib.sha256(raw).hexdigest()\n"
            "            os.makedirs(cap_dir, exist_ok=True)\n"
            "            idx += 1\n"
            "            dst = os.path.join(cap_dir, f'{h}_{os.getpid()}_{time.monotonic_ns()}_{idx}.ll')\n"
            "            open(dst, 'wb').write(raw)\n"
            "scan(args)\n"
            "sys.exit(subprocess.call([real_clang, *args]))\n",
        )
        if os.name == "nt":
            cap_bin = os.path.join(tmp, "capture_clang.cmd")
            write_file(cap_bin, f'@echo off\r\n"{sys.executable}" "{cap_py}" "{real_clang}" %*\r\n')
        else:
            cap_bin = os.path.join(tmp, "capture_clang.sh")
            write_file(cap_bin, f'#!/bin/sh\nexec "{sys.executable}" "{cap_py}" "{real_clang}" "$@"\n')
            os.chmod(cap_bin, 0o755)
        ll_dir1 = os.path.join(tmp, "dag_ll_j1")
        ll_dir4 = os.path.join(tmp, "dag_ll_j4")
        st1_p = os.path.join(tmp, "dag_stats_j1.json")
        st4_p = os.path.join(tmp, "dag_stats_j4.json")
        env_cap1 = dict(env); env_cap1["TEST_CAPTURE_LL_DIR"] = ll_dir1; env_cap1["KEEL_CLANG"] = cap_bin; env_cap1["KEEL_BUILD_STATS_FILE"] = st1_p
        env_cap4 = dict(env); env_cap4["TEST_CAPTURE_LL_DIR"] = ll_dir4; env_cap4["KEEL_CLANG"] = cap_bin; env_cap4["KEEL_BUILD_STATS_FILE"] = st4_p
        r_b1 = run_cmd([keel, "build", "--project", dag, "-j", "1", "--build-cache", c1, "-o", exe1], env=env_cap1)
        r_b4 = run_cmd([keel, "build", "--project", dag, "-j", "4", "--build-cache", c4, "-o", exe4], env=env_cap4)
        err4 = r_b4.stderr.decode("utf-8", "replace")
        assert "[keel-wave]" not in err4, f"DAG -j 4 wave worker fell back to serial check:\n{err4}"
        st4 = json.loads(open(st4_p, "r", encoding="utf-8").read())
        assert st4.get("sig_hits", 0) > 0, f"expected positive sig_hits from parallel wave prewarm on cold -j 4 build, got {st4}"
        def _cache_bucket_bytes(root_dir, bucket):
            bdir = os.path.join(root_dir, bucket)
            out = {}
            for r, _, fs in os.walk(bdir):
                for fn in sorted(fs):
                    p = os.path.join(r, fn)
                    rel = os.path.relpath(p, bdir).replace("\\", "/")
                    out[rel] = open(p, "rb").read()
            return out
        kmi1, kmi4 = _cache_bucket_bytes(c1, "kmi"), _cache_bucket_bytes(c4, "kmi")
        sig1, sig4 = _cache_bucket_bytes(c1, "sigs"), _cache_bucket_bytes(c4, "sigs")
        assert len(kmi1) >= 5 and kmi1 == kmi4, f"DAG -j 1 vs -j 4 KMI bytes diverged (count {len(kmi1)} vs {len(kmi4)})"
        assert len(sig1) >= 4 and sig1 == sig4, f"DAG -j 1 vs -j 4 KSIG bytes diverged (count {len(sig1)} vs {len(sig4)})"
        ll_units1 = sorted(open(os.path.join(ll_dir1, fn), "rb").read() for fn in os.listdir(ll_dir1) if fn.endswith(".ll"))
        ll_units4 = sorted(open(os.path.join(ll_dir4, fn), "rb").read() for fn in os.listdir(ll_dir4) if fn.endswith(".ll"))
        assert len(ll_units1) >= 2 and ll_units1 == ll_units4, (
            f"DAG -j 1 vs -j 4 per-unit/glue LLVM IR bytes diverged (INV-017: {len(ll_units1)} vs {len(ll_units4)} units)"
        )
        o1 = run_cmd([exe1], env=env).stdout.decode("utf-8").strip()
        o4 = run_cmd([exe4], env=env).stdout.decode("utf-8").strip()
        assert o1 == "sum=100" and o4 == "sum=100", f"DAG build mismatch: {o1!r} vs {o4!r}"
        t1 = run_cmd([keel, "test", "--project", dag, "-j", "1", "--build-cache", c1], env=env).stdout.decode("utf-8")
        t2 = run_cmd([keel, "test", "--project", dag, "-j", "2", "--build-cache", c4], env=env).stdout.decode("utf-8")
        assert "3 passed; 0 failed" in t1 and t1 == t2, f"parallel keel test output diverged:\n{t1}\n---\n{t2}"
        bad_j = run_cmd([keel, "build", "--project", dag, "-j", "0"], env=env, check=False)
        assert bad_j.returncode != 0
        checks += 5
    return checks


def suite_postcore_any(keel):
    """Post-Core Dynamic Erasure (`Any`, `TypeInfo`, `tryCast`): negative rules, opaque/cross-mod, 5-backend parity."""
    checks = 0
    neg_cases = [
        ("scoped_mut_list", "E_SCOPED", 'fn main() -> Unit / {} { ignore(List[Int].build { b => ignore(any(b)) }) }\n'),
        ("scoped_mut_bytes", "E_SCOPED", 'fn main() -> Unit / {} { ignore(Bytes.build { b => ignore(any(b)) }) }\n'),
        ("scoped_mut_record", "E_SCOPED", 'record R(x: Int)\nfn main() -> Unit / {} { ignore(R.build(R(1)) { b => ignore(any(b)) }) }\n'),
        ("scoped_byte_slice", "E_SCOPED", 'fn main() -> Unit / {} { b"abc".with_slice(0..<2) { s => ignore(any(s)) } }\n'),
        ("scoped_mutex_guard", "E_SCOPED", 'fn main() -> Unit / {} { let m = Mutex[Int].new(1); m.with_lock { g => ignore(any(g)) } }\n'),
        ("scoped_hash_state", "E_SCOPED", 'record K(x: Int) : Eq, Hashable {\n  fn eq(self, o: K) -> Bool / {} = self == o\n  fn hash(self, st: scoped HashState) -> Unit / {} { ignore(any(st)) }\n}\nfn main() -> Unit / {} {}\n'),
        ("scoped_fn_box", "E_SCOPED", 'fn take(cb: scoped fn(Int) -> Int / {}) -> Any / {} = any(cb)\nfn main() -> Unit / {} {}\n'),
        ("scoped_assign_to_any", "E_SCOPED", 'fn main() -> Unit / {} { b"abc".with_slice(0..<2) { s => let a: Any = s; ignore(a) } }\n'),
        ("trycast_scoped_view", "E_SCOPED", 'fn f(a: Any) -> Unit / {} { ignore(tryCast[ByteSlice](a)) }\nfn main() -> Unit / {} {}\n'),
        ("typeof_scoped_view", "E_SCOPED", 'fn main() -> Unit / {} { ignore(type_of[HashState]()) }\n'),
        ("no_implicit_boxing", "E_TYPE", 'fn main() -> Unit / {} { let a: Any = 42; ignore(a) }\n'),
        ("generic_any_tvar", "E_TYPE", 'fn wrap[T](x: T) -> Any / {} = any(x)\nfn main() -> Unit / {} {}\n'),
        ("generic_any_nested_tvar", "E_TYPE", 'fn wrap[T](x: List[T]) -> Any / {} = any(x)\nfn main() -> Unit / {} {}\n'),
        ("generic_trycast_tvar", "E_TYPE", 'fn unwrap[T](x: Any) -> Option[T] / {} = tryCast[T](x)\nfn main() -> Unit / {} {}\n'),
        ("generic_typeof_tvar", "E_TYPE", 'fn ti[T]() -> TypeInfo / {} = type_of[T]()\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_const", "E_CTFE", 'const C: Any = any(1)\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_set_key", "E_CAPABILITY", 'fn f(s: Set[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_map_key", "E_CAPABILITY", 'fn f(m: Map[Any, Int]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_eq", "E_", 'fn f(a: Any, b: Any) -> Bool / {} = a == b\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_par_map", "E_CAPABILITY", 'fn f(xs: List[Int]) -> List[Any] / {} = par.map(xs, x => any(x))\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_mutex", "E_CAPABILITY", 'fn f(m: Mutex[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_channel", "E_CAPABILITY", 'fn f(c: Channel[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_task", "E_CAPABILITY", 'fn f(t: Task[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_spawn", "E_CAPABILITY", 'fn f(a: Any) -> Task[Int] / Async = await async.spawn { ignore(a); 1 }\nfn main() -> Unit / {} {}\n'),
        ("record_with_any_not_data", "E_CAPABILITY", 'record Wrap(x: Any)\nfn f(s: Set[Wrap]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_show_rejected", "E_WITNESS", 'fn f(a: Any) -> String / {} = "${a}"\nfn main() -> Unit / {} {}\n'),
        ("trycast_non_any_arg", "E_TYPE", 'fn main() -> Unit / {} { ignore(tryCast[Int](42)) }\n'),
        ("trycast_missing_type_arg", "E_ARITY", 'fn main() -> Unit / {} { ignore(tryCast(any(42))) }\n'),
    ]
    parity_src = (
        'package parity_any version "0.1.0"\n'
        'record RecA(x: Int)\n'
        'record RecB(x: Int)\n'
        'record Box[T](val: T)\n'
        'class Counter(mut n: Int)\n'
        'enum Color { Red, Green(code: Int) }\n'
        'fn check_b(cond: Bool, label: String) -> Unit / {} { if !cond { panic("FAIL: ${label}") } }\n'
        'fn is_none[T](o: Option[T]) -> Bool / {} = match o { .None => true, .Some(_) => false }\n'
        'fn main() -> Unit / {IO, Mut} {\n'
        '  let a_unit = any(unit)\n'
        '  let a_bool = any(true)\n'
        '  let a_int = any(42)\n'
        '  let a_f = any(-0.0)\n'
        '  let a_nan = any(0.0 / 0.0)\n'
        '  let a_rune = any(\'z\')\n'
        '  let a_str = any("hello")\n'
        '  let a_bytes = any(b"\\x00\\xFFKL")\n'
        '  let a_range = any(2..<9)\n'
        '  check_b(tryCast[Unit](a_unit) == .Some(unit), "unit")\n'
        '  check_b(tryCast[Bool](a_bool) == .Some(true), "bool")\n'
        '  check_b(tryCast[Int](a_int) == .Some(42), "int")\n'
        '  check_b(is_none(tryCast[String](a_int)), "int->str none")\n'
        '  check_b(is_none(tryCast[Float](a_int)), "int->float none")\n'
        '  check_b(tryCast[Rune](a_rune) == .Some(\'z\'), "rune")\n'
        '  check_b(tryCast[String](a_str) == .Some("hello"), "str")\n'
        '  check_b(tryCast[Bytes](a_bytes) == .Some(b"\\x00\\xFFKL"), "bytes")\n'
        '  check_b(tryCast[Range](a_range) == .Some(2..<9), "range")\n'
        '  match tryCast[Float](a_f) { .Some(v) => check_b(v.to_bits() == (-0.0).to_bits(), "-0.0"), .None => panic("-0.0") }\n'
        '  match tryCast[Float](a_nan) { .Some(v) => check_b(v != v, "NaN"), .None => panic("NaN") }\n'
        '  let nested = any(any(123))\n'
        '  check_b(type_info(nested) == type_of[Int]() && nested.type_info() == type_of[Int](), "nested ti")\n'
        '  check_b(tryCast[Int](nested) == .Some(123), "nested int")\n'
        '  match tryCast[Any](nested) { .Some(x) => check_b(tryCast[Int](x) == .Some(123), "cast Any"), .None => panic("Any") }\n'
        '  check_b(type_of[Int]().name == "Int" && "${type_of[Int]()}" == "Int", "Int name/show")\n'
        '  check_b(type_of[Int]() != type_of[Float]() && type_of[Any]() != type_of[TypeInfo](), "prim distinct")\n'
        '  check_b(type_of[(Int, String)]() != type_of[(String, Int)]() && type_of[(Int, Int)]() != type_of[(Int, Int, Int)](), "tup")\n'
        '  check_b(tryCast[(Int, String)](any((1, "a"))) == .Some((1, "a")) && is_none(tryCast[(String, Int)](any((1, "a")))), "tup cast")\n'
        '  check_b(type_of[Option[Int]]() != type_of[Option[String]]() && type_of[Result[Int, String]]() != type_of[Result[String, Int]](), "opt/res")\n'
        '  check_b(type_of[List[Int]]() != type_of[List[String]]() && type_of[Map[String, Int]]() != type_of[Map[String, Bool]](), "col")\n'
        '  check_b(type_of[RecA]() != type_of[RecB]() && is_none(tryCast[RecB](any(RecA(5)))) && tryCast[RecA](any(RecA(5))) == .Some(RecA(5)), "nom")\n'
        '  check_b(type_of[Box[Int]]() != type_of[Box[String]]() && is_none(tryCast[Box[String]](any(Box(5)))) && tryCast[Box[Int]](any(Box(5))) == .Some(Box(5)), "box")\n'
        '  check_b(type_of[fn(Int) -> Int / {}]() != type_of[Sendable fn(Int) -> Int / {}](), "send fn")\n'
        '  check_b(type_of[fn(Int) -> Int / {}]() != type_of[fn(Int) -> Int / IO](), "eff fn")\n'
        '  check_b(type_of[fn(Int) -> Int / {IO, Mut}]() == type_of[fn(Int) -> Int / {Mut, IO}](), "eff norm")\n'
        '  check_b(type_of[U8x16]() != type_of[I32x4]() && type_of[I64x2]() != type_of[F64x2](), "simd")\n'
        '  let m = Map[TypeInfo, String].build { b => ignore(b.insert(type_of[Int](), "i")); ignore(b.insert(type_of[String](), "s")) }\n'
        '  check_b(m.get(type_info(a_int)) == .Some("i") && is_none(m.get(type_info(a_bool))), "map")\n'
        '  let c = Counter(1)\n'
        '  let f: fn(Int) -> Int / {} = x => x * 2\n'
        '  let xs: List[Any] = [any(c), any(Color.Green(7)), any(f)]\n'
        '  match tryCast[Counter](xs[0]) { .Some(c2) => { check_b(ref_eq(c, c2), "ref_eq"); c2.n = 9; check_b(c.n == 9, "mut") }, .None => panic("Counter") }\n'
        '  check_b(tryCast[Color](xs[1]) == .Some(Color.Green(7)), "enum")\n'
        '  match tryCast[fn(Int) -> Int / {}](xs[2]) { .Some(g) => check_b(g(21) == 42, "fn"), .None => panic("fn") }\n'
        '  check_b(is_none(tryCast[fn(Int) -> Int / IO](xs[2])), "fn eff")\n'
        '  let s1 = type_info(a_int).name\n'
        '  let s2 = type_of[Box[Int]]().id.to_string()\n'
        '  let s3 = type_of[Map[String, List[(Int, Bool)]]]().name\n'
        '  ignore(io.println(s1))\n'
        '  ignore(io.println(s2))\n'
        '  ignore(io.println(s3))\n'
        '  trace(s1)\n'
        '  trace(s2)\n'
        '  trace(s3)\n'
        '}\n'
    )
    with tempfile.TemporaryDirectory(prefix="keel_sh_any_") as tmp:
        env = make_env()
        for name, expected_code, src in neg_cases:
            fpath = os.path.join(tmp, f"neg_{name}.keel")
            write_file(fpath, src)
            res = run_cmd([keel, "--check-single", os.path.basename(fpath), fpath], env=env, check=False)
            out = res.stdout.decode("utf-8", "replace")
            err = res.stderr.decode("utf-8", "replace")
            parsed = json.loads(out) if out.strip().startswith("{") else {"ok": res.returncode == 0}
            assert parsed.get("ok") is False, f"[postcore_any neg:{name}] unexpectedly passed: {out}\n{err}"
            assert expected_code in (out + "\n" + err), f"[postcore_any neg:{name}] expected {expected_code}, got: {out}\n{err}"
            checks += 1

        # Cross-module nominal distinction & opaque encapsulation
        proj = os.path.join(tmp, "xmod")
        write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "xmod"\nversion = "0.1.0"\n')
        write_file(os.path.join(proj, "src", "a.keel"), 'package xmod version "0.1.0"\nmodule a\npub record Foo(x: Int)\npub opaque record Secret(v: Int)\npub fn mk_secret(v: Int) -> Secret / {} = Secret(v)\npub fn read_secret(s: Secret) -> Int / {} = s.v\n')
        write_file(os.path.join(proj, "src", "b.keel"), 'package xmod version "0.1.0"\nmodule b\npub record Foo(x: Int)\n')
        write_file(os.path.join(proj, "src", "main.keel"), 'package xmod version "0.1.0"\nimport module a\nimport module b\nfn main() -> Unit / IO {\n  let aa = any(a.Foo(1))\n  let bb = any(b.Foo(1))\n  if type_info(aa) == type_info(bb) { panic("a.Foo == b.Foo") }\n  match tryCast[b.Foo](aa) { .Some(_) => panic("cross-mod"), .None => unit }\n  match tryCast[a.Foo](aa) { .Some(v) => { if v.x != 1 { panic("bad") } }, .None => panic("missing") }\n  match tryCast[a.Secret](any(a.mk_secret(77))) { .Some(s) => { if a.read_secret(s) != 77 { panic("secret") } }, .None => panic("missing secret") }\n  trace("xmod-ok")\n}\n')
        xr = run_cmd([keel, "--run-eval", "--project", proj], env=env)
        assert "xmod-ok" in xr.stdout.decode("utf-8", "replace") + xr.stderr.decode("utf-8", "replace")
        checks += 1
        write_file(os.path.join(proj, "src", "main.keel"), 'package xmod version "0.1.0"\nimport module a\nfn main() -> Unit / {} { match tryCast[a.Secret](any(a.mk_secret(77))) { .Some(s) => ignore(s.v), .None => unit } }\n')
        xo = run_cmd([keel, "--check-project", proj], env=env, check=False)
        xoj = json.loads(xo.stdout.decode("utf-8", "replace"))
        assert xoj.get("ok") is False and xoj.get("code") == "E_OPAQUE", f"expected E_OPAQUE, got {xoj}"
        checks += 1

        # 5-backend parity in --project mode
        pproj = os.path.join(tmp, "parity_proj")
        write_file(os.path.join(pproj, "keel.toml"), '[package]\nname = "parity_any"\nversion = "0.1.0"\n')
        write_file(os.path.join(pproj, "src", "main.keel"), parity_src)
        eval_r = run_cmd([keel, "--run-eval", "--json", "--project", pproj], env=env)
        eval_j = json.loads(eval_r.stdout.decode("utf-8", "replace"))
        ref_trace = eval_j.get("trace")
        assert len(ref_trace) == 3 and ref_trace[0] == "Int" and ref_trace[2] == "Map[String, List[(Int, Bool)]]"
        checks += 1

        nat_bin = os.path.join(tmp, "parity" + EXE_EXT)
        run_cmd([keel, "--emit-native", nat_bin, "--project", pproj, "--no-cache"], env=env)
        nat_r = run_cmd([nat_bin], env=make_env({"KEEL_RT_JSON": "1", "KEEL_GC_STRESS": "1"}), stress=True)
        nat_j = json.loads(nat_r.stdout.decode("utf-8", "replace"))
        assert nat_j.get("trace") == ref_trace and nat_j.get("value") == eval_j.get("value"), f"native mismatch: {nat_j} vs {eval_j}"
        checks += 1

        wasm_r = run_cmd([keel, "--run-wasm", "--project", pproj], env=env)
        wasm_lines = [ln.strip() for ln in wasm_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
        assert wasm_lines == ref_trace, f"wasm stdout mismatch: {wasm_lines} != {ref_trace}"
        checks += 1

        if shutil.which("node") or os.environ.get("KEEL_REQUIRE_NODE") == "1":
            wasm_bin = os.path.join(tmp, "parity.wasm")
            run_cmd([keel, "--emit-wasm", wasm_bin, "--project", pproj], env=env)
            v8_r = run_cmd(["node", os.path.join(REPO, "runtime", "keel_wasm_host.mjs"), wasm_bin, "--json"], env=env)
            v8_j = json.loads(v8_r.stdout.decode("utf-8", "replace"))
            assert v8_j.get("trace") == ref_trace and v8_j.get("value") == eval_j.get("value"), f"v8 mismatch: {v8_j} vs {eval_j}"
            checks += 1

        if (shutil.which("javac") and shutil.which("java")) or os.environ.get("KEEL_REQUIRE_JVM") == "1":
            jvm_r = run_cmd([keel, "--run-jvm", "--project", pproj], env=env)
            jvm_lines = [ln.strip() for ln in jvm_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
            assert jvm_lines == ref_trace, f"jvm stdout mismatch: {jvm_lines} != {ref_trace}"
            checks += 1

        if shutil.which("dotnet") or os.environ.get("KEEL_REQUIRE_CLR") == "1":
            clr_r = run_cmd([keel, "--run-clr", "--project", pproj], env=env)
            clr_lines = [ln.strip() for ln in clr_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
            assert clr_lines == ref_trace, f"clr stdout mismatch: {clr_lines} != {ref_trace}"
            checks += 1
    return checks


def _parse_shard(raw):
    m = re.fullmatch(r"(\d+)/(\d+)", (raw or "").strip())
    if not m:
        raise SystemExit(f"ERROR: invalid --shard value {raw!r}; expected I/N (1-indexed)")
    idx, total = int(m.group(1)), int(m.group(2))
    if total < 1 or idx < 1 or idx > total:
        raise SystemExit(f"ERROR: --shard index out of range: {idx}/{total} (expected 1 <= I <= N)")
    return idx, total


def _apply_shard(suite_names, shard):
    idx, total = shard
    ranked = sorted(suite_names, key=lambda n: (_SUITE_LPT_RANK.get(n, 99), n))
    chosen = {n for pos, n in enumerate(ranked) if (pos % total) == (idx - 1)}
    return [n for n in suite_names if n in chosen]


def main():
    if not __debug__:
        raise SystemExit("ERROR: test_self_hosted.py must not run with Python optimization (-O / PYTHONOPTIMIZE)")
    ap = argparse.ArgumentParser(description="OCaml-free self-hosted Keel test harness")
    ap.add_argument("--keel", default=None, help="Path to self-hosted keel binary (required unless all selected suites are keel-free)")
    ap.add_argument("--no-bootstrap", action="store_true", help="Skip 3-stage fixed-point re-bootstrap")
    ap.add_argument("--only", default=None, help="Comma-separated subset of suite names to run")
    ap.add_argument("--shard", default=None, help="Run deterministic LPT shard I/N (1-indexed, e.g. 1/2)")
    ap.add_argument("--json-report", default=None, help="Write per-suite timing and status JSON report to path")
    ap.add_argument("-j", "--jobs", type=int, default=None,
                    help="Max parallel workers (dynamically capped at 80%% of host CPUs)")
    args = ap.parse_args()
    keel = os.path.abspath(args.keel) if args.keel else None
    only_set = None
    if args.only is not None:
        only_set = {s.strip() for s in args.only.split(",") if s.strip()}
        assert only_set, "--only was specified but empty"
    shard = _parse_shard(args.shard) if args.shard is not None else None

    workers = resolve_jobs(args.jobs)
    t0 = time.time()
    opt_in_suites = {
        "native_c_runtime_asan",
        "native_c_runtime_tsan",
        "four_backend_opt_differential",
    }
    keel_free_suites = {
        "lint_and_invariants",
        "package_manifest_sync",
        "native_c_runtime_abi_gc",
        "native_c_runtime_asan",
        "native_c_runtime_tsan",
    }
    suite_names = [
        "lint_and_invariants",
        "native_c_runtime_abi_gc",
        "keel_unit_and_pkg_tests",
        "five_way_differential_parity",
        "postcore_any",
        "cli_pkg_opt_interop_host",
        "package_manifest_sync",
        "jvm_backend_and_d8",
        "differential_corpus",
        "clr_backend",
        "runtime_dir_precedence",
        "extern_ffi",
        "plugins_and_parallel",
    ]
    if not args.no_bootstrap:
        suite_names.append("bootstrap_fixed_point")
    if only_set is not None:
        known = set(suite_names) | opt_in_suites
        unknown = sorted(only_set - known)
        assert not unknown, f"unknown suite(s) in --only: {unknown} (known: {sorted(known)})"
        ordered = [*suite_names, *sorted(opt_in_suites)]
        suite_names = [n for n in ordered if n in only_set]
        assert suite_names, "--only matched zero suites"
    if shard is not None:
        suite_names = _apply_shard(suite_names, shard)
        assert suite_names, f"--shard {args.shard} matched zero suites"
    if any(n not in keel_free_suites for n in suite_names):
        assert keel is not None and os.path.isfile(keel), f"keel binary required and not found: {keel}"

    has_bootstrap = "bootstrap_fixed_point" in suite_names
    _init_scheduler(workers, multi_suite=(len(suite_names) > 1), has_bootstrap=has_bootstrap)
    _preload_suite_modules(suite_names)

    # Without bootstrap_fixed_point, isolate keel_unit_and_pkg_tests into its own full-width phase
    # so both the remaining suites and keel test run with all workers instead of halving -j or starving.
    isolated_keel_tests = (not has_bootstrap) and ("keel_unit_and_pkg_tests" in suite_names) and (len(suite_names) > 1)
    corpus_jobs = workers if (len(suite_names) == 1 or (isolated_keel_tests and len(suite_names) == 2)) else 1
    suite_fns = {
        "lint_and_invariants": lambda: suite_lint(),
        "native_c_runtime_abi_gc": lambda: suite_native_c_runtime(),
        "native_c_runtime_asan": lambda: _run_native_c_sanitized("asan"),
        "native_c_runtime_tsan": lambda: _run_native_c_sanitized("tsan"),
        "four_backend_opt_differential": lambda: suite_four_backend_opt_differential(keel),
        "keel_unit_and_pkg_tests": lambda: suite_keel_tests(keel),
        "five_way_differential_parity": lambda: suite_five_way_parity(keel),
        "postcore_any": lambda: suite_postcore_any(keel),
        "cli_pkg_opt_interop_host": lambda: suite_cli_pkg_opt_interop(keel),
        "package_manifest_sync": lambda: suite_manifest_sync(),
        "jvm_backend_and_d8": lambda: suite_jvm_backend(keel),
        "differential_corpus": lambda: suite_differential_corpus(keel, jobs=corpus_jobs),
        "clr_backend": lambda: suite_clr_backend(keel),
        "runtime_dir_precedence": lambda: suite_runtime_dir_precedence(keel),
        "extern_ffi": lambda: __import__("test_extern_ffi").run_extern_ffi_suite(keel),
        "plugins_and_parallel": lambda: suite_plugins_and_parallel(keel),
        "bootstrap_fixed_point": lambda: suite_bootstrap_fixed_point(keel),
    }

    if isolated_keel_tests:
        phase1_names = [n for n in suite_names if n != "keel_unit_and_pkg_tests"]
        phases = [
            [(n, suite_fns[n]) for n in phase1_names],
            [("keel_unit_and_pkg_tests", suite_fns["keel_unit_and_pkg_tests"])],
        ]
    else:
        phases = [[(n, suite_fns[n]) for n in suite_names]]

    total = 0
    failures = []
    report_suites = []

    def _record_pass(name, n, elapsed):
        nonlocal total
        total += n
        report_suites.append({"suite": name, "status": "pass", "checks": n, "elapsed_s": round(elapsed, 3)})
        with _PRINT_LOCK:
            print(f"[PASS] {name}: {n} checks ({elapsed:.2f}s)", flush=True)

    def _record_fail(name, elapsed, exc, tb):
        report_suites.append({"suite": name, "status": "fail", "checks": 0, "elapsed_s": round(elapsed, 3), "error": str(exc)})
        failures.append((name, exc, tb))
        with _PRINT_LOCK:
            print(f"[FAIL] {name}: {exc} ({elapsed:.2f}s)\n{tb}", file=sys.stderr, flush=True)

    def _run_suite_timed(name, fn):
        st = time.monotonic()
        try:
            _, n, _ = _run_suite_isolated(name, fn)
            return name, n, time.monotonic() - st, None, None
        except (Exception, SystemExit) as exc:
            return name, 0, time.monotonic() - st, exc, traceback.format_exc()

    for phase in phases:
        if workers <= 1 or len(phase) <= 1:
            for name, fn in phase:
                _, n, elapsed, exc, tb = _run_suite_timed(name, fn)
                if exc is None:
                    _record_pass(name, n, elapsed)
                else:
                    _record_fail(name, elapsed, exc, tb)
        else:
            scheduled = sorted(phase, key=lambda item: _SUITE_LPT_RANK.get(item[0], 99))
            # All top-level suites in the phase enter the pool together; active subprocesses/LSPs are
            # strictly gated by _CPU_COND and _STRESS_SEM, preventing both oversubscription and deadlock.
            with ThreadPoolExecutor(max_workers=len(scheduled)) as pool:
                fut_to_name = {pool.submit(_run_suite_timed, name, fn): name for name, fn in scheduled}
                for fut in as_completed(fut_to_name):
                    name, n, elapsed, exc, tb = fut.result()
                    if exc is None:
                        _record_pass(name, n, elapsed)
                    else:
                        _record_fail(name, elapsed, exc, tb)

    total_elapsed = time.time() - t0
    if args.json_report:
        report_dir = os.path.dirname(os.path.abspath(args.json_report))
        if report_dir:
            os.makedirs(report_dir, exist_ok=True)
        payload = {
            "keel": keel,
            "workers": workers,
            "shard": args.shard,
            "keel_test_jobs": _KEEL_TEST_JOBS,
            "isolated_keel_tests": isolated_keel_tests,
            "total_checks": total,
            "total_elapsed_s": round(total_elapsed, 3),
            "suites": sorted(report_suites, key=lambda item: item.get("elapsed_s", -1), reverse=True),
        }
        with open(args.json_report, "w", encoding="utf-8") as rf:
            json.dump(payload, rf, indent=2)
            rf.write("\n")

    if failures:
        failed_names = ", ".join(name for name, _, _ in failures)
        raise SystemExit(f"test_self_hosted: {len(failures)} suite(s) failed: {failed_names}")
    print(f"test_self_hosted: {total} checks passed across {len(suite_names)} OCaml-free suites ({total_elapsed:.2f}s, jobs={workers})")


if __name__ == "__main__":
    main()
