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

ROOT = Path(__file__).resolve().parents[1]
SEEDS = ROOT / "bootstrap/seeds"
RUNTIME = ROOT / "runtime/native"
EXE = ".exe" if os.name == "nt" else ""
OBJ = ".obj" if os.name == "nt" else ".o"


def _default_jobs(requested=None):
    """Dynamic host 80% CPU cap (self-contained so bootstrap.py works without scripts/)."""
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
    cap = max(1, int(cpus * 0.8))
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


def verify(directory, target=None):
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
    snapshot = directory / "runtime_snapshot"
    files = sorted(p.name for p in snapshot.iterdir())
    if (info.get("runtime_snapshot_files") != files or not V1_RUNTIME.issubset(files)
            or any(not re.fullmatch(r"(?:keel_\w+\.[ch]|test_\w+\.c)", f)
                   or not (snapshot / f).is_file() or not (snapshot / f).stat().st_size for f in files)):
        raise ValueError("incomplete or unexpected runtime snapshot")
    def _verify_one(item):
        name, triple = item
        packed = (directory / f"seed-{name}.ll.xz").read_bytes()
        record = info["targets"][name]
        if not isinstance(record, dict) or record.get("xz_sha256") != sha(packed):
            raise ValueError(f"{name}: compressed checksum mismatch")
        raw = lzma.decompress(packed, format=lzma.FORMAT_XZ)
        if record != metadata(name, raw, packed):
            raise ValueError(f"{name}: seed metadata mismatch")
        header, _, tail = raw.partition(b"\n")
        prefix = directive(triple)
        if not tail.startswith(prefix):
            raise ValueError(f"{name}: missing triple after header")
        body = header + b"\n" + tail[len(prefix):]
        check_body(body)
        return name, sha(body), (raw if name == target else None)

    items = list(TRIPLES.items())
    workers = min(_default_jobs(), len(items))
    if workers <= 1:
        results = [_verify_one(it) for it in items]
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(_verify_one, items))
    selected = None
    body_digest = None
    for name, digest, maybe_raw in results:
        if body_digest is not None and digest != body_digest:
            raise ValueError(f"{name}: normalized body differs")
        body_digest = digest
        if maybe_raw is not None:
            selected = maybe_raw
    return selected


def clean_env(work):
    home = work / "home"
    home.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("KEEL_")}
    env.update(KEEL_HOME=str(home), KEEL_RUNTIME_DIR=str(RUNTIME), KEEL_STD_DIR=str(ROOT / "std"))
    return env


def emit(binary, work, stage):
    cwd = work / ("cwd_a" if stage == 2 else "cwd b")
    cwd.mkdir()
    output = cwd / f"stage{stage}.ll"
    subprocess.run([binary, "--emit-llvm", output, "--project", ROOT / "compiler"],
                   cwd=cwd, env=clean_env(cwd), check=True)
    if not output.stat().st_size:
        raise ValueError(f"{output} is empty")
    return output


def compile_runtime_objs(clang, runtime, obj_dir, jobs=None):
    obj_dir.mkdir(parents=True, exist_ok=True)
    sources = sorted(p for p in runtime.glob("keel_*.c") if p.name != "keel_cabi.c")
    workers = _default_jobs(jobs)

    def _compile_one(src):
        obj = obj_dir / (src.stem + OBJ)
        subprocess.run([clang, "-std=c11", "-O1", f"-I{runtime}", "-c", src, "-o", obj], check=True)
        return obj

    if workers <= 1:
        return [_compile_one(src) for src in sources]
    with ThreadPoolExecutor(max_workers=min(workers, len(sources))) as pool:
        return list(pool.map(_compile_one, sources))


def link(clang, ir, runtime, output, rt_objs=None):
    if rt_objs is None:
        sources = sorted(p for p in runtime.glob("keel_*.c") if p.name != "keel_cabi.c")
        cmd = [clang, "-std=c11", "-O1", "-Wno-override-module", f"-I{runtime}",
               ir, *sources, "-lws2_32" if os.name == "nt" else "-lm", "-o", output]
    else:
        cmd = [clang, "-O1", "-Wno-override-module",
               ir, *rt_objs, "-lws2_32" if os.name == "nt" else "-lm", "-o", output]
    subprocess.run(cmd, check=True)
    return output


def compare(second, third):
    body = second.read_bytes()
    if not body or body != third.read_bytes():
        raise ValueError(f"convergence failed: {second} != {third}")
    print(f"stage2.ll == stage3.ll: {len(body)} bytes SHA-256 {sha(body)}", flush=True)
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
    drifted = []
    for path in sorted(runtime_dir.glob("keel_*.[ch]")):
        snap = snapshot / path.name
        if not snap.is_file():
            drifted.append(f"{path.name} (missing from runtime_snapshot)")
            continue
        live_norm = path.read_bytes().replace(b"\r\n", b"\n")
        snap_norm = snap.read_bytes().replace(b"\r\n", b"\n")
        if live_norm != snap_norm:
            drifted.append(path.name)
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
    parser.add_argument("--out", type=Path, default=ROOT / "target/bootstrap" / ("keel" + EXE))
    parser.add_argument("--require-no-ocaml", action="store_true")
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--skip-stage3", action="store_true")
    parser.add_argument("--link-stage3", action="store_true",
                        help="Re-link stage3 binary even after stage2.ll == stage3.ll convergence")
    parser.add_argument("--clang", default="clang")
    parser.add_argument("-j", "--jobs", type=int, default=None,
                        help="Max parallel workers (dynamically capped at 80%% of host CPUs)")
    args = parser.parse_args()
    workers = _default_jobs(args.jobs)
    if args.require_no_ocaml:
        found = [tool for tool in ("ocaml", "dune", "opam") if shutil.which(tool)]
        if found:
            parser.error(f"unexpected tools on PATH: {', '.join(found)}")
    target = host_target() if args.target == "auto" else args.target
    if target not in TRIPLES or target != host_target():
        parser.error(f"native bootstrap requires a supported host target (host {host_target()})")
    seed = verify(args.seeds_dir, target)
    check_runtime_snapshot_drift(args.seeds_dir, RUNTIME)
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as tmp:
        work = Path(tmp).resolve()
        ir = work / "seed.ll"
        ir.write_bytes(seed)
        snap_objs = compile_runtime_objs(args.clang, args.seeds_dir / "runtime_snapshot", work / "rt_snap_objs", jobs=workers)
        stage1 = link(args.clang, ir, args.seeds_dir / "runtime_snapshot", work / ("stage1" + EXE), rt_objs=snap_objs)
        # Overlap compiling live runtime .o/.obj files with Stage 1 emitting stage2.ll.
        if workers > 1:
            with ThreadPoolExecutor(max_workers=1) as rt_pool:
                live_objs_fut = rt_pool.submit(
                    compile_runtime_objs, args.clang, RUNTIME, work / "rt_live_objs", max(1, workers - 1)
                )
                second = emit(stage1, work, 2)
                live_objs = live_objs_fut.result()
        else:
            second = emit(stage1, work, 2)
            live_objs = compile_runtime_objs(args.clang, RUNTIME, work / "rt_live_objs", jobs=1)
        binary = link(args.clang, second, RUNTIME, work / ("stage2" + EXE), rt_objs=live_objs)
        if not args.skip_stage3:
            third = emit(binary, work, 3)
            compare(second, third)
            if args.link_stage3:
                binary = link(args.clang, third, RUNTIME, work / ("stage3" + EXE), rt_objs=live_objs)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(binary, args.out)
        suffix = "" if args.skip_stage3 or args.link_stage3 else " (verified stage2.ll == stage3.ll)"
        print(f"Installed {binary.name}{suffix} at {args.out}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, lzma.LZMAError, subprocess.CalledProcessError) as error:
        sys.exit(f"bootstrap failed: {error}")
