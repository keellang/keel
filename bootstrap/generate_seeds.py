#!/usr/bin/env python3
"""Produce deterministic per-target seeds from a converged Keel compiler."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from bootstrap import (EXE, MANIFEST, ROOT, RUNTIME, SEEDS, TRIPLES, check_body,
                       clean_env, compare, directive, emit, link, manifest, metadata, verify)


def normalized_ir(args, work):
    if args.stage0_ocaml:
        compiler = work / ("stage1" + EXE)
        subprocess.run([args.stage0_ocaml.resolve(), "--emit-native", compiler,
                        "--project", ROOT / "compiler", "--no-cache"],
                       cwd=work, env=clean_env(work), check=True, timeout=600)
    else:
        compiler = args.keel.resolve()
    version = subprocess.check_output([compiler, "--version"], text=True, encoding="utf-8", timeout=30).strip()
    second = emit(compiler, work, 2)
    stage2 = link("clang", second, RUNTIME, work / ("stage2" + EXE))
    third = emit(stage2, work, 3)
    body = compare(second, third)
    check_body(body)
    return version, body


def _ensure_no_symlinks(path):
    if path.is_symlink():
        raise ValueError(f"refusing symlink path: {path}")
    if path.exists():
        for entry in path.rglob("*"):
            if entry.is_symlink():
                raise ValueError(f"refusing existing symlink in output directory: {entry}")


def _check_dest(out, expected_rel):
    _ensure_no_symlinks(out)
    if not out.exists():
        return
    if not out.is_dir():
        raise ValueError(f"destination exists and is not a directory: {out}")
    for entry in sorted(out.rglob("*")):
        rel = entry.relative_to(out).as_posix()
        if entry.is_symlink():
            raise ValueError(f"refusing existing symlink in output directory: {entry}")
        if entry.is_dir():
            if rel != "runtime_snapshot":
                raise ValueError(f"unexpected directory in destination {out}: {rel}")
        elif entry.is_file():
            if rel not in expected_rel:
                raise ValueError(f"unexpected file in destination {out}: {rel}")
        else:
            raise ValueError(f"unexpected entry type in destination {out}: {rel}")


def generate(args):
    out = args.out_dir.parent.resolve() / args.out_dir.name
    _ensure_no_symlinks(out)
    commit = args.archive_commit or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True, encoding="utf-8", timeout=30).strip()
    if not re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", commit):
        raise ValueError("--archive-commit requires a full commit SHA")
    subprocess.run(
        ["git", "rev-parse", "--verify", f"{commit}^{{commit}}"],
        cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True, timeout=30,
    )
    if args.archive_commit:
        tree_diff = subprocess.check_output(
            ["git", "diff", "--name-only", commit, "HEAD", "--", "compiler", "runtime/native", "std"],
            cwd=ROOT, text=True, encoding="utf-8", timeout=30,
        ).strip()
        if tree_diff:
            raise ValueError(
                f"--archive-commit {commit} differs from HEAD in compiler/std/runtime/native: {tree_diff.splitlines()[0]}"
            )
    if not args.allow_dirty:
        dirty = subprocess.check_output(
            ["git", "status", "--porcelain", "--", "compiler", "runtime/native", "std"],
            cwd=ROOT, text=True, encoding="utf-8", timeout=30,
        ).strip()
        if dirty:
            raise ValueError("compiler/, std/, or runtime/native/ has uncommitted modifications (pass --allow-dirty for local smoke tests)")
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "keel_*.c", "keel_*.h", "test_*.c"], cwd=RUNTIME)
    files = sorted(f.decode() for f in tracked.split(b"\0") if f and b"/" not in f)
    expected_rel = (
        {f"seed-{name}.ll.xz" for name in TRIPLES}
        | {"provenance.json", MANIFEST}
        | {f"runtime_snapshot/{name}" for name in files}
    )
    _check_dest(out, expected_rel)
    llvm = subprocess.check_output(["clang", "--version"], text=True, encoding="utf-8", timeout=30).splitlines()[0]
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp).resolve()
        version, body = normalized_ir(args, tmp_path)
        header, _, rest = body.partition(b"\n")
        stage_out = tmp_path / "staged_seeds"
        snapshot = stage_out / "runtime_snapshot"
        snapshot.mkdir(parents=True, exist_ok=True)
        for name in files:
            (snapshot / name).write_bytes((RUNTIME / name).read_bytes().replace(b"\r\n", b"\n"))
        def _compress_target(item):
            name, triple = item
            raw = header + b"\n" + directive(triple) + rest
            packed = lzma.compress(raw, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=6)
            return name, metadata(name, raw, packed), packed

        items = list(TRIPLES.items())
        with ThreadPoolExecutor(max_workers=len(items)) as pool:
            compressed_results = list(pool.map(_compress_target, items))
        targets = {}
        for name, meta_rec, packed in compressed_results:
            targets[name] = meta_rec
            (stage_out / meta_rec["seed_file"]).write_bytes(packed)
        # Record a replayable command without machine-specific checkout or temp paths.
        source = "--stage0-ocaml _build/default/bin/main.exe" if args.stage0_ocaml else "--keel target/bootstrap/keel"
        info = dict(schema_version=1, archive_commit=commit, compiler_version=version,
                    abi_version=2, llvm_version=llvm, targets=targets, runtime_snapshot_files=files,
                    generation_cmd=f"python3 bootstrap/generate_seeds.py {source} --archive-commit {commit}")
        (stage_out / "provenance.json").write_bytes((json.dumps(info, indent=2, sort_keys=True) + "\n").encode())
        (stage_out / MANIFEST).write_bytes(manifest(stage_out))
        verify(stage_out)
        _check_dest(out, expected_rel)
        out.mkdir(parents=True, exist_ok=True)
        (out / "runtime_snapshot").mkdir(exist_ok=True)
        for src in stage_out.rglob("*"):
            if src.is_file():
                dst = out / src.relative_to(stage_out)
                if dst.is_symlink():
                    raise ValueError(f"refusing symlink destination: {dst}")
                dst.write_bytes(src.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--keel", type=Path)
    source.add_argument("--stage0-ocaml", type=Path)
    source.add_argument("--verify-only", action="store_true")
    parser.add_argument("--archive-commit")
    parser.add_argument("--allow-dirty", action="store_true")
    parser.add_argument("--out-dir", type=Path, default=SEEDS)
    args = parser.parse_args()
    if not args.verify_only:
        generate(args)
        if (args.out_dir / MANIFEST).read_bytes() != manifest(args.out_dir):
            raise ValueError(f"{MANIFEST} mismatch after copy")
        if args.archive_commit:
            info = json.loads((args.out_dir / "provenance.json").read_bytes())
            if info["archive_commit"] != args.archive_commit:
                raise ValueError("archive commit mismatch")
    else:
        verify(args.out_dir, archive_commit=args.archive_commit)
    print(f"Verified {len(TRIPLES)} seeds and runtime snapshot in {args.out_dir}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, lzma.LZMAError, subprocess.CalledProcessError) as error:
        sys.exit(f"seed generation failed: {error}")
