#!/usr/bin/env python3
"""Verify the archived LLVM seeds and bootstrap Keel without OCaml."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import lzma
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SEEDS = ROOT / "bootstrap/seeds"
RUNTIME = ROOT / "runtime/native"
EXE = ".exe" if os.name == "nt" else ""
OBJ = ".obj" if os.name == "nt" else ".o"


def _default_jobs(requested=None):
    """Dynamic host CPU cap (100% on GitHub Actions CI, 80% locally)."""
    cpus = os.cpu_count() or 1
    if hasattr(os, "sched_getaffinity"):
        try:
            aff = len(os.sched_getaffinity(0))
            if aff > 0:
                cpus = min(cpus, aff)
        except OSError:
            pass
    try:
        with open("/sys/fs/cgroup/cpu.max", "r", encoding="utf-8") as f:
            parts = f.read().strip().split()
            if len(parts) == 2 and parts[0] != "max":
                quota, period = int(parts[0]), int(parts[1])
                if quota > 0 and period > 0:
                    cpus = min(cpus, max(1, quota // period))
    except (OSError, ValueError):
        pass
    ratio = 1.0 if os.environ.get("GITHUB_ACTIONS", "").lower() == "true" else 0.8
    cap = max(1, int(cpus * ratio))
    if requested is None:
        return cap
    if requested < 1:
        raise ValueError(f"jobs must be >= 1, got {requested}")
    return min(requested, cap)
TRIPLES = {
    "x86_64-linux": "x86_64-unknown-linux-gnu",
    "arm64-macos": "arm64-apple-darwin",
    "x86_64-windows": "x86_64-pc-windows-msvc",
}
# Archive ABI v1 inventory. Verification must also work without Git or a live tree.
V1_RUNTIME = set("""
keel_cabi.c keel_cabi.h keel_cabi_check.c keel_cabi_check.h
keel_float.c keel_gc.c keel_gc_core.c keel_gc_core.h
keel_host_os.c keel_ops.c keel_prof.c keel_reactor.c keel_rt.h keel_rt_internal.h
keel_sched.c keel_simd.c test_abi_v05.c test_gc_smoke.c
""".split())
MANIFEST = "MANIFEST.sha256"
SYNTHETIC_HOST_LITERALS = {b'C:/Main.keel'}  # compiler/main.keel drive-root test
# Match complete LLVM constants for the expected drive root and tool fallbacks.
# A prefix exemption here would also hide checkout paths under those directories.
FIXED_IR_CONSTANTS = (
    rb'c"c:/\00"',
    rb'c"/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin\00"',
    rb'c"C:\5CProgram Files\5CLLVM\5Cbin\5Cclang.exe\00"',
    rb'c"/opt/homebrew/opt/dotnet/libexec/dotnet\00"',
    rb'c"/opt/homebrew/bin/dotnet\00"',
    rb'c"/tmp/keel_clr_cache_v1\00"',
    rb'c"/.keel\00"',
)
HOST_PATH = re.compile(
    rb'(?:/(?:Users|home|mnt|srv|root|opt|var|tmp|Volumes|workspace|builds)/'
    rb'|(?<![\w.])/[^"\r\n]*\.keel'
    rb'|\b[A-Za-z]:(?:/(?!/)|\\(?!00"))'
    rb'|(?:\\\\|\\5[Cc]\\5[Cc])[A-Za-z0-9._-]+(?:\\|\\5[Cc]))[^"\r\n]*'
)
_LLVM_CSTR = re.compile(rb'c"([^"\r\n]*)"')
_LLVM_HEX_ESC = re.compile(rb'\\([0-9A-Fa-f]{2})')


def _decode_llvm_escapes(raw):
    return _LLVM_HEX_ESC.sub(lambda m: bytes([int(m.group(1), 16)]), raw)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(directory):
    entries = []
    for path in directory.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"unexpected symlink: {path}")
        if path.is_file() and path != directory / MANIFEST:
            entries.append(f"{sha(path.read_bytes())}  {path.relative_to(directory).as_posix()}\n")
    return "".join(sorted(entries, key=lambda line: line[66:])).encode()


def check_body(body):
    if not body.startswith(b";") or not body.partition(b"\n")[2].strip():
        raise ValueError("missing LLVM header or body")
    if re.search(rb"(?m)^\s*target\s+(?:triple|datalayout)\b", body):
        raise ValueError("unexpected target directive in normalized IR")
    for constant in FIXED_IR_CONSTANTS:
        body = body.replace(constant, b'c""')
    # Decode LLVM c"..." hex escapes before scanning so \2FUsers\2F... or \43\3A\5C... cannot bypass.
    def _decode_cstr(m):
        return b'c"' + _decode_llvm_escapes(m.group(1)).replace(b'"', b'') + b'"'
    decoded_body = _LLVM_CSTR.sub(_decode_cstr, body)
    for match in HOST_PATH.finditer(decoded_body):
        path = match.group().rstrip(b"\x00")
        if path in SYNTHETIC_HOST_LITERALS and decoded_body[match.start() - 1] in b'"\n':
            continue
        raise ValueError(f"host path in IR: {path!r}")


def directive(triple):
    return f'target triple = "{triple}"\n'.encode()


def metadata(name, raw, compressed):
    return dict(triple=TRIPLES[name], seed_file=f"seed-{name}.ll.xz",
                raw_sha256=sha(raw), raw_bytes=len(raw),
                xz_sha256=sha(compressed), xz_bytes=len(compressed))


def _decompress_xz_crc64(packed, name):
    dec = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    raw = dec.decompress(packed)
    if not dec.eof:
        raise ValueError(f"{name}: truncated XZ stream")
    if dec.unused_data:
        raise ValueError(f"{name}: unexpected trailing data after XZ stream")
    if dec.check != lzma.CHECK_CRC64:
        raise ValueError(f"{name}: expected XZ CHECK_CRC64 ({lzma.CHECK_CRC64}), got {dec.check}")
    return raw


def verify(directory, target=None, jobs=None, archive_commit=None):
    if (directory / MANIFEST).read_bytes() != manifest(directory):
        raise ValueError(f"{MANIFEST} mismatch")
    info = json.loads((directory / "provenance.json").read_bytes())
    if (not isinstance(info, dict) or info.get("schema_version") != 1
            or info.get("abi_version") != 2
            or not all(isinstance(info.get(k), str) and info[k].strip()
                       for k in ("archive_commit", "compiler_version", "llvm_version", "generation_cmd"))
            or not re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", info["archive_commit"])
            or not isinstance(info.get("targets"), dict) or info["targets"].keys() != TRIPLES.keys()):
        raise ValueError("invalid v2 provenance")
    if archive_commit is not None and info["archive_commit"] != archive_commit:
        raise ValueError(f"archive commit mismatch: expected {archive_commit}, got {info['archive_commit']}")
    snapshot = directory / "runtime_snapshot"
    files = sorted(p.name for p in snapshot.iterdir())
    if (info.get("runtime_snapshot_files") != files or not V1_RUNTIME.issubset(files)
            or any(not re.fullmatch(r"(?:keel_\w+\.[ch]|test_\w+\.c)", f)
                   or not (snapshot / f).is_file() or not (snapshot / f).stat().st_size for f in files)):
        raise ValueError("incomplete or unexpected runtime snapshot")
    items = list(TRIPLES.items())
    keep_body_name = target if target in TRIPLES else items[0][0]

    def _verify_one(item):
        name, triple = item
        packed = (directory / f"seed-{name}.ll.xz").read_bytes()
        record = info["targets"][name]
        if not isinstance(record, dict) or record.get("xz_sha256") != sha(packed):
            raise ValueError(f"{name}: compressed checksum mismatch")
        raw = _decompress_xz_crc64(packed, name)
        if record != metadata(name, raw, packed):
            raise ValueError(f"{name}: seed metadata mismatch")
        header, _, tail = raw.partition(b"\n")
        prefix = directive(triple)
        if not tail.startswith(prefix):
            raise ValueError(f"{name}: missing triple after header")
        body = header + b"\n" + tail[len(prefix):]
        digest = sha(body)
        keep_body = body if (name == keep_body_name and name != target) else None
        keep_raw = raw if name == target else None
        return name, digest, keep_raw, keep_body

    workers = min(_default_jobs(jobs), len(items))
    if workers <= 1:
        results = [_verify_one(it) for it in items]
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(_verify_one, items))
    selected = None
    common_body = None
    body_digest = None
    for name, digest, maybe_raw, maybe_body in results:
        if body_digest is not None and digest != body_digest:
            raise ValueError(f"{name}: normalized body differs")
        body_digest = digest
        if maybe_raw is not None:
            selected = maybe_raw
        if maybe_body is not None:
            common_body = maybe_body
    # All three normalized body SHA-256 digests match, so scanning one body validates all three.
    if common_body is None and selected is not None:
        header, _, tail = selected.partition(b"\n")
        common_body = header + b"\n" + tail[len(directive(TRIPLES[target])):]
    if common_body is None:
        raise ValueError("missing normalized seed body")
    check_body(common_body)
    return selected


def clean_env(work):
    home = work / "home"
    home.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("KEEL_")}
    env.update(KEEL_HOME=str(home), KEEL_RUNTIME_DIR=str(RUNTIME), KEEL_STD_DIR=str(ROOT / "std"))
    return env


class ConvergenceMismatch(ValueError):
    """Raised when two nonempty compiler IR emissions differ."""


def emit(binary, work, stage):
    cwd = work / {2: "cwd_a", 3: "cwd b", 4: "cwd_c"}[stage]
    cwd.mkdir()
    output = cwd / f"stage{stage}.ll"
    subprocess.run([binary, "--emit-llvm", output, "--project", ROOT / "compiler"],
                   cwd=cwd, env=clean_env(cwd), check=True, timeout=600)
    if not output.stat().st_size:
        raise ValueError(f"{output} is empty")
    return output


def detect_lld_flag():
    if sys.platform.startswith("linux") and shutil.which("ld.lld"):
        return ["-fuse-ld=lld"]
    return []


def compile_runtime_objs(clang, runtime, obj_dir, jobs=None, opt="-O1"):
    obj_dir.mkdir(parents=True, exist_ok=True)
    sources = sorted(p for p in runtime.glob("keel_*.c") if p.name != "keel_cabi.c")
    workers = _default_jobs(jobs)

    def _compile_one(src):
        obj = obj_dir / (src.stem + OBJ)
        subprocess.run([clang, "-std=c11", opt, f"-I{runtime}", "-c", src, "-o", obj], check=True, timeout=300)
        return obj

    if workers <= 1:
        return [_compile_one(src) for src in sources]
    with ThreadPoolExecutor(max_workers=min(workers, len(sources))) as pool:
        return list(pool.map(_compile_one, sources))


_DEF_RE = re.compile(rb"^define\s+(?:[A-Za-z0-9_]+\s+)*?(?:\{[^}]*\}\s+)?@([A-Za-z0-9_.$]+)\(")
_GLOB_RE = re.compile(rb"^@([A-Za-z0-9_.$]+)\s*=")
_SYM_REF_RE = re.compile(rb"@([A-Za-z0-9_.$]+)")
_QUOTED_SYM_RE = re.compile(rb'@"')
_UNSUPPORTED_TOP_RE = re.compile(rb"^(?:attributes\s+#|comdat\b|\$[A-Za-z0-9_.$]+\s*=)")
_STRIP_DECL_TOKENS = re.compile(rb"\b(?:internal|private|hidden|dso_local|alwaysinline|nounwind|unnamed_addr)\b")
_LINK_ATTR_TOKENS = re.compile(rb"\b(?:alwaysinline|nounwind|local_unnamed_addr|unnamed_addr)\b")


def _bracket_delta(line):
    """Track top-level {} and [] nesting outside LLVM c\"...\" strings."""
    delta = 0
    in_str = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_str:
            if ch == 92:  # backslash escape
                i += 2
                continue
            if ch == 34:  # closing quote
                in_str = False
        else:
            if ch == 34:
                in_str = True
            elif ch == 59:  # comment ';'
                break
            elif ch in (123, 91):  # '{' or '['
                delta += 1
            elif ch in (125, 93):  # '}' or ']'
                delta -= 1
        i += 1
    return delta


def _define_to_declare(header_line):
    """Convert a single-line LLVM `define ... {` header into a matching `declare ...`."""
    sig = header_line.rstrip(b"\r\n")
    if sig.endswith(b"{"):
        sig = sig[:-1].rstrip()
    if not sig.startswith(b"define "):
        raise ValueError(f"cannot turn header into declare: {header_line!r}")
    sig = b"declare " + sig[len(b"define "):]
    # Remove linkage/visibility/fn-attrs that are invalid or redundant on declarations.
    sig = _STRIP_DECL_TOKENS.sub(b"", sig)
    sig = re.sub(rb"  +", b" ", sig)
    # Strip trailing function attribute groups/keywords before end of signature.
    close_paren = sig.rfind(b")")
    if close_paren < 0:
        raise ValueError(f"malformed LLVM define header: {header_line!r}")
    return sig[:close_paren + 1] + b"\n"


def _promote_define(header_line, is_windows):
    vis = b"dso_local " if is_windows else b"dso_local hidden "
    if header_line.startswith(b"define internal "):
        return b"define " + vis + header_line[len(b"define internal "):]
    if header_line.startswith(b"define private "):
        return b"define " + vis + header_line[len(b"define private "):]
    return header_line


def _promote_global(line, is_windows):
    vis = b"dso_local " if is_windows else b"dso_local hidden "
    m = _GLOB_RE.match(line)
    if not m:
        raise ValueError(f"malformed global definition: {line[:80]!r}")
    eq = line.index(b"=")
    lhs = line[:eq + 1]
    rhs = line[eq + 1:].lstrip()
    if rhs.startswith(b"private "):
        return lhs + b" " + vis + rhs[len(b"private "):]
    if rhs.startswith(b"internal "):
        return lhs + b" " + vis + rhs[len(b"internal "):]
    return line


def shard_ir_file(ir_path, out_dir, num_shards):
    """Split a monolithic Keel LLVM IR file into deterministic balanced shards.

    Keeps the input IR file untouched (preserving INV-017/INV-048 monolithic
    fixed-point equality) while allowing parallel Clang optimization passes.
    """
    raw = Path(ir_path).read_bytes()
    if _QUOTED_SYM_RE.search(raw):
        raise ValueError("quoted LLVM symbol (@\"...\") not supported by sharder")
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    lines = raw.splitlines(keepends=True)
    preamble = []
    decls = []
    seen_decls = set()
    metadata = []
    globals_list = []       # list[(name_bytes, is_const_bool, chunk_bytes)]
    inline_defs = {}        # name_bytes -> (chunk_bytes, refs_set)
    regular_defs = []       # list[(name_bytes, decl_bytes, chunk_bytes, refs_set, size)]
    triple = b""
    i = 0
    total_lines = len(lines)
    while i < total_lines:
        ln = lines[i]
        stripped = ln.strip()
        if not stripped or ln.startswith(b";"):
            if not globals_list and not regular_defs and not inline_defs:
                preamble.append(ln)
            i += 1
            continue
        if _UNSUPPORTED_TOP_RE.match(ln):
            raise ValueError(f"unsupported top-level IR construct for sharder: {ln[:80]!r}")
        if ln.startswith(b"target "):
            if ln.startswith(b"target triple"):
                triple = ln
            preamble.append(ln)
            i += 1
            continue
        if ln.startswith(b"%"):
            preamble.append(ln)
            i += 1
            continue
        if ln.startswith(b"declare "):
            if ln not in seen_decls:
                seen_decls.add(ln)
                decls.append(ln)
            i += 1
            continue
        if ln.startswith(b"!"):
            metadata.append(ln)
            i += 1
            continue
        if ln.startswith(b"@"):
            gm = _GLOB_RE.match(ln)
            if not gm:
                raise ValueError(f"unexpected global line in IR: {ln[:80]!r}")
            gname = gm.group(1)
            is_const = b" constant " in ln
            buf = [ln]
            depth = _bracket_delta(ln)
            i += 1
            while depth > 0:
                if i >= total_lines:
                    raise ValueError(f"unterminated global constant @{gname.decode('ascii', 'replace')}")
                nxt = lines[i]
                buf.append(nxt)
                depth += _bracket_delta(nxt)
                i += 1
            if depth < 0:
                raise ValueError(f"unbalanced braces in global @{gname.decode('ascii', 'replace')}")
            globals_list.append((gname, is_const, b"".join(buf)))
            continue
        if ln.startswith(b"define "):
            dm = _DEF_RE.match(ln)
            if not dm:
                raise ValueError(f"unexpected define header in IR: {ln[:120]!r}")
            fname = dm.group(1)
            header = ln
            buf = []
            i += 1
            closed = False
            while i < total_lines:
                nxt = lines[i]
                buf.append(nxt)
                i += 1
                if nxt.rstrip(b"\r\n") == b"}":
                    closed = True
                    break
            if not closed:
                raise ValueError(f"unterminated function @{fname.decode('ascii', 'replace')}")
            body = b"".join(buf)
            if b"alwaysinline" in header and b"define internal " in header:
                if fname in inline_defs:
                    raise ValueError(f"duplicate inline helper @{fname.decode('ascii', 'replace')}")
                chunk = header + body
                refs = set(_SYM_REF_RE.findall(body))
                refs.discard(fname)
                inline_defs[fname] = (chunk, refs)
            else:
                decl_line = _define_to_declare(header)
                chunk = header + body
                refs = set(_SYM_REF_RE.findall(body))
                refs.discard(fname)
                regular_defs.append((fname, decl_line, chunk, refs, len(chunk)))
            continue
        raise ValueError(f"unexpected top-level IR line at {i + 1}: {ln[:80]!r}")

    if not regular_defs:
        raise ValueError("no function definitions found to shard")
    is_windows = b"windows" in triple.lower()
    glob_const = {gname: is_const for gname, is_const, _ in globals_list}
    reg_decl = {fname: decl_line for fname, decl_line, _, _, _ in regular_defs}
    seen_reg = set()
    for fname, _, _, _, _ in regular_defs:
        if fname in seen_reg:
            raise ValueError(f"duplicate function @{fname.decode('ascii', 'replace')}")
        seen_reg.add(fname)
    # Any inline helper referencing a non-inline symbol is handled cleanly via extern decls;
    # inline helpers themselves are copied verbatim into every shard that transitively calls them.
    k = max(1, min(num_shards, len(regular_defs)))
    # Deterministic LPT bin packing by byte size (tie-break by original index).
    buckets = [[] for _ in range(k)]
    bucket_sizes = [0] * k
    indexed = sorted(enumerate(regular_defs), key=lambda pair: (-pair[1][4], pair[0]))
    for orig_idx, entry in indexed:
        tgt = min(range(k), key=lambda bi: (bucket_sizes[bi], bi))
        buckets[tgt].append((orig_idx, entry))
        bucket_sizes[tgt] += entry[4]

    common_header = b"".join(preamble) + b"\n" + b"".join(decls) + b"\n"
    meta_tail = (b"\n" + b"".join(metadata)) if metadata else b""
    shard_paths = []

    # Dedicated globals shard so constant tables and @keel_module compile once.
    if globals_list:
        g_local = {gname for gname, _, _ in globals_list}
        g_chunks = []
        g_refs = set()
        for gname, _, gbytes in globals_list:
            promoted = _promote_global(gbytes, is_windows)
            g_chunks.append(promoted)
            g_refs.update(_SYM_REF_RE.findall(gbytes))
        ext_decls = []
        for ref in sorted(g_refs):
            if ref in g_local:
                continue
            if ref in reg_decl:
                ext_decls.append(reg_decl[ref])
            elif ref in inline_defs:
                raise ValueError(f"global references internal alwaysinline @{ref.decode('ascii', 'replace')}")
        g_path = out_dir / "shard_00_globals.ll"
        g_path.write_bytes(common_header + b"".join(ext_decls) + b"\n" + b"".join(g_chunks) + meta_tail)
        shard_paths.append(g_path)

    for bi, items in enumerate(buckets):
        if not items:
            continue
        items.sort(key=lambda pair: pair[0])
        local_reg = {entry[0] for _, entry in items}
        needed_refs = set()
        needed_inline = []
        inline_seen = set()
        stack = []
        fn_chunks = []
        for _, (fname, _, chunk, refs, _) in items:
            nl = chunk.index(b"\n") + 1
            fn_chunks.append(_promote_define(chunk[:nl], is_windows) + chunk[nl:])
            needed_refs.update(refs)
            for ref in refs:
                if ref in inline_defs and ref not in inline_seen:
                    inline_seen.add(ref)
                    stack.append(ref)
        while stack:
            hname = stack.pop()
            hchunk, hrefs = inline_defs[hname]
            needed_inline.append((hname, hchunk))
            needed_refs.update(hrefs)
            for ref in hrefs:
                if ref in inline_defs and ref not in inline_seen:
                    inline_seen.add(ref)
                    stack.append(ref)
        needed_inline.sort(key=lambda pair: pair[0])
        ext_globs = []
        ext_fns = []
        for ref in sorted(needed_refs):
            if ref in local_reg or ref in inline_seen:
                continue
            if ref in glob_const:
                kind = b"external constant i8" if glob_const[ref] else b"external global i8"
                ext_globs.append(b"@" + ref + b" = " + kind + b"\n")
            elif ref in reg_decl:
                ext_fns.append(reg_decl[ref])
        s_path = out_dir / f"shard_{bi + 1:02d}.ll"
        s_parts = [common_header]
        if ext_globs:
            s_parts.append(b"".join(ext_globs) + b"\n")
        if ext_fns:
            s_parts.append(b"".join(ext_fns) + b"\n")
        for _, hchunk in needed_inline:
            s_parts.append(hchunk)
        s_parts.extend(fn_chunks)
        s_parts.append(meta_tail)
        s_path.write_bytes(b"".join(s_parts))
        shard_paths.append(s_path)
    return shard_paths


def _remaining_timeout(deadline):
    if deadline is None:
        return None
    rem = deadline - time.monotonic()
    if rem <= 0:
        raise subprocess.TimeoutExpired("clang", 0)
    return rem


def compile_ir_sharded(clang, ir_path, obj_dir, workers, opt="-O1", shards=None, timeout=None):
    """Shard `ir_path` and compile all shards in parallel to object files."""
    deadline = None if timeout is None else time.monotonic() + timeout
    obj_dir = Path(obj_dir)
    shard_dir = obj_dir / "shards"
    num_shards = min(16, max(1, workers if shards is None else shards))
    shard_lls = shard_ir_file(ir_path, shard_dir, num_shards)
    # Compile largest shards first so short tail jobs do not wait behind a giant shard.
    ordered = sorted(shard_lls, key=lambda p: p.stat().st_size, reverse=True)

    def _compile_shard(ll_file):
        obj = obj_dir / (ll_file.stem + OBJ)
        subprocess.run(
            [clang, opt, "-Wno-override-module", "-c", ll_file, "-o", obj],
            check=True,
            timeout=_remaining_timeout(deadline),
        )
        return obj

    max_w = min(max(1, workers), len(ordered))
    if max_w <= 1:
        objs = [_compile_shard(ll) for ll in ordered]
    else:
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            objs = list(pool.map(_compile_shard, ordered))
    # Preserve deterministic link order (globals shard first, then shard_01..).
    obj_by_stem = {p.stem: p for p in objs}
    return [obj_by_stem[ll.stem] for ll in shard_lls]


def link(clang, ir, runtime, output, rt_objs=None, opt="-O1", jobs=1, shard=False, shards=None, obj_dir=None, timeout=None):
    deadline = None if timeout is None else time.monotonic() + timeout
    ld_flags = detect_lld_flag()
    ir_objs = None
    if shard and jobs > 1:
        target_obj_dir = Path(obj_dir) if obj_dir is not None else Path(output).parent / f".{Path(output).stem}_objs"
        ir_objs = compile_ir_sharded(
            clang, ir, target_obj_dir, jobs, opt=opt, shards=shards,
            timeout=_remaining_timeout(deadline),
        )
    if rt_objs is None:
        sources = sorted(p for p in runtime.glob("keel_*.c") if p.name != "keel_cabi.c")
        if ir_objs is not None:
            cmd = [clang, "-std=c11", opt, *ld_flags, "-Wno-override-module", f"-I{runtime}",
                   *ir_objs, *sources, "-lws2_32" if os.name == "nt" else "-lm", "-o", output]
        else:
            cmd = [clang, "-std=c11", opt, *ld_flags, "-Wno-override-module", f"-I{runtime}",
                   ir, *sources, "-lws2_32" if os.name == "nt" else "-lm", "-o", output]
    else:
        inputs = ir_objs if ir_objs is not None else [ir]
        cmd = [clang, opt, *ld_flags, "-Wno-override-module",
               *inputs, *rt_objs, "-lws2_32" if os.name == "nt" else "-lm", "-o", output]
    subprocess.run(cmd, check=True, timeout=_remaining_timeout(deadline))
    return output


def compare(second, third):
    body = second.read_bytes()
    other = third.read_bytes()
    if not body or not other:
        raise ValueError(f"convergence failed: empty IR ({second} or {third})")
    if body != other:
        raise ConvergenceMismatch(
            f"convergence failed: {second} ({len(body)} bytes SHA-256 {sha(body)}) "
            f"!= {third} ({len(other)} bytes SHA-256 {sha(other)})"
        )
    print(f"{second.name} == {third.name}: {len(body)} bytes SHA-256 {sha(body)}", flush=True)
    return body


def host_target():
    arch = platform.machine().lower()
    arch = {"amd64": "x86_64", "aarch64": "arm64"}.get(arch, arch)
    system = {"Darwin": "macos", "Linux": "linux", "Windows": "windows"}.get(platform.system())
    return f"{arch}-{system}"


def check_runtime_snapshot_drift(seeds_dir, runtime_dir):
    snapshot = seeds_dir / "runtime_snapshot"
    if not snapshot.is_dir() or not runtime_dir.is_dir():
        return
    live_files = {
        p.name: p
        for p in sorted(list(runtime_dir.glob("keel_*.[ch]")) + list(runtime_dir.glob("test_*.c")))
        if p.is_file()
    }
    snap_files = {p.name: p for p in sorted(snapshot.iterdir()) if p.is_file()}
    drifted = []
    for name in sorted(set(live_files) | set(snap_files)):
        live = live_files.get(name)
        snap = snap_files.get(name)
        if live is None:
            drifted.append(f"{name} (missing from runtime/native)")
            continue
        if snap is None:
            drifted.append(f"{name} (missing from runtime_snapshot)")
            continue
        live_norm = live.read_bytes().replace(b"\r\n", b"\n")
        snap_norm = snap.read_bytes().replace(b"\r\n", b"\n")
        if live_norm != snap_norm:
            drifted.append(name)
    if drifted:
        raise ValueError(
            "runtime_snapshot drifted from runtime/native: "
            + ", ".join(drifted)
            + " (refresh bootstrap/seeds/runtime_snapshot + MANIFEST.sha256)"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds-dir", type=Path, default=SEEDS)
    parser.add_argument("--target", choices=["auto", *TRIPLES], default="auto")
    parser.add_argument("--out", type=Path, default=ROOT / "target/bootstrap" / ("keelc" + EXE))
    parser.add_argument("--require-no-ocaml", action="store_true")
    parser.add_argument("--archive-commit", help="Expected provenance archive_commit SHA")
    parser.add_argument("--stage1-opt", choices=["-O0", "-O1"], default="-O1",
                        help="Clang optimization level for Stage 1 seed compiler (Stage 2 remains -O1)")
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--skip-stage3", action="store_true")
    parser.add_argument("--link-stage3", action="store_true",
                        help="Re-link stage3 binary even after stage2.ll == stage3.ll convergence")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--no-shard", action="store_true",
                        help="Disable parallel sharded LLVM IR compilation (use monolithic clang invocation)")
    parser.add_argument("--shards", type=int, default=None,
                        help="Override LLVM IR shard count (default: min(16, workers))")
    parser.add_argument("-j", "--jobs", type=int, default=None,
                        help="Max parallel workers (100%% on GitHub Actions CI, 80%% locally)")
    args = parser.parse_args()
    if args.shards is not None and args.shards < 1:
        parser.error("--shards must be >= 1")
    workers = _default_jobs(args.jobs)
    use_shard = (not args.no_shard) and workers > 1
    if args.require_no_ocaml:
        found = [tool for tool in ("ocaml", "dune", "opam") if shutil.which(tool)]
        if found:
            parser.error(f"unexpected tools on PATH: {', '.join(found)}")
    if args.archive_commit is not None and not re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", args.archive_commit):
        parser.error("--archive-commit requires a full commit SHA")
    target = host_target() if args.target == "auto" else args.target
    if target not in TRIPLES or target != host_target():
        parser.error(f"native bootstrap requires a supported host target (host {host_target()})")
    t_total = time.perf_counter()
    t0 = time.perf_counter()
    seed = verify(args.seeds_dir, target, jobs=workers, archive_commit=args.archive_commit)
    check_runtime_snapshot_drift(args.seeds_dir, RUNTIME)
    t_verify = time.perf_counter() - t0
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as tmp:
        work = Path(tmp).resolve()
        ir = work / "seed.ll"
        ir.write_bytes(seed)
        t0 = time.perf_counter()
        snap_objs = compile_runtime_objs(
            args.clang, args.seeds_dir / "runtime_snapshot", work / "rt_snap_objs",
            jobs=workers, opt=args.stage1_opt,
        )
        stage1 = link(
            args.clang, ir, args.seeds_dir / "runtime_snapshot", work / ("stage1" + EXE),
            rt_objs=snap_objs, opt=args.stage1_opt,
            jobs=workers, shard=use_shard,
            shards=args.shards, obj_dir=work / "s1_ir_objs",
        )
        t_s1_link = time.perf_counter() - t0
        # Overlap compiling live runtime .o/.obj files (-O1) with Stage 1 emitting stage2.ll.
        t0 = time.perf_counter()
        if workers > 1:
            with ThreadPoolExecutor(max_workers=1) as rt_pool:
                live_objs_fut = rt_pool.submit(
                    compile_runtime_objs, args.clang, RUNTIME, work / "rt_live_objs",
                    max(1, workers - 1), "-O1",
                )
                second = emit(stage1, work, 2)
                live_objs = live_objs_fut.result()
        else:
            second = emit(stage1, work, 2)
            live_objs = compile_runtime_objs(args.clang, RUNTIME, work / "rt_live_objs", jobs=1, opt="-O1")
        t_s2_emit = time.perf_counter() - t0
        t0 = time.perf_counter()
        binary = link(
            args.clang, second, RUNTIME, work / ("stage2" + EXE),
            rt_objs=live_objs, opt="-O1",
            jobs=workers, shard=use_shard,
            shards=args.shards, obj_dir=work / "s2_ir_objs",
        )
        t_s2_link = time.perf_counter() - t0
        t_s3_emit = 0.0
        t_s3_link = 0.0
        t_s4_emit = 0.0
        verified = None
        if not args.skip_stage3:
            t0 = time.perf_counter()
            third = emit(binary, work, 3)
            fallback = False
            try:
                compare(second, third)
                verified = "stage2.ll == stage3.ll"
            except ConvergenceMismatch as mismatch:
                fallback = True
                print(
                    f"NOTICE: {mismatch}; linking stage3 and checking stage3.ll == stage4.ll",
                    flush=True,
                )
            t_s3_emit = time.perf_counter() - t0
            if fallback or args.link_stage3:
                t0 = time.perf_counter()
                binary = link(
                    args.clang, third, RUNTIME, work / ("stage3" + EXE),
                    rt_objs=live_objs, opt="-O1",
                    jobs=workers, shard=use_shard,
                    shards=args.shards, obj_dir=work / "s3_ir_objs",
                )
                t_s3_link = time.perf_counter() - t0
            if fallback:
                t0 = time.perf_counter()
                fourth = emit(binary, work, 4)
                compare(third, fourth)
                verified = "stage3.ll == stage4.ll"
                t_s4_emit = time.perf_counter() - t0
        args.out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(binary, args.out)
        t_all = time.perf_counter() - t_total
        print(
            f"[timing] stage1_opt={args.stage1_opt} shard={use_shard} verify={t_verify:.2f}s "
            f"stage1_link={t_s1_link:.2f}s stage2_emit={t_s2_emit:.2f}s "
            f"stage2_link={t_s2_link:.2f}s stage3_emit={t_s3_emit:.2f}s "
            f"stage3_link={t_s3_link:.2f}s stage4_emit={t_s4_emit:.2f}s total={t_all:.2f}s",
            flush=True,
        )
        suffix = " (unverified: --skip-stage3)" if args.skip_stage3 else f" (verified {verified})"
        print(f"Installed {binary.name}{suffix} at {args.out}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, lzma.LZMAError, subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        sys.exit(f"bootstrap failed: {error}")
