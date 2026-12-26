#!/usr/bin/env python3
"""Write and safely fetch/verify CI Stage 2 Linux binaries across workflows.

Used by:
  - `.github/workflows/ci.yml`: writes `stage2-meta.json` right after bootstrap
    succeeds so `proofs.yml` can reuse the exact verified Stage 2 binary.
  - `.github/workflows/proofs.yml`: queries only `.github/workflows/ci.yml`
    runs matching the exact `head_sha` and checked-out `checkout_tree_sha`
    (`git rev-parse HEAD^{tree}`), downloads via `gh api` stdout redirection,
    safely extracts the ZIP, and validates provenance + digests.
    Any missing, in-progress, or mismatched artifact cleanly leaves `keel_bin`
    unset so `proofs/fv4/run_diff.py` falls back to building live Stage 2.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import zipfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
SEEDS_DIR = ROOT / "bootstrap/seeds"
RUNTIME_DIR = ROOT / "runtime/native"
ARTIFACT_PREFIX = "stage2-linux-x64-"
CI_WORKFLOW_PATH = ".github/workflows/ci.yml"
BOOTSTRAP_STEP_NAME = "Clean-machine zero-OCaml bootstrap"
ALLOWED_EVENTS = {"push", "pull_request", "workflow_dispatch"}
ALLOWED_COMPRESS_TYPES = {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED}
MAX_UNCOMPRESSED_BYTES = 512 * 1024 * 1024
ALLOWED_MEMBERS = {"keel", "stage2-meta.json"}
_SHA_RE = re.compile(r"^[0-9a-f]{40}$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def git_rev_parse(ref: str, cwd: Path = ROOT) -> str:
    out = subprocess.check_output(["git", "-C", str(cwd), "rev-parse", ref], text=True, encoding="utf-8").strip()
    if not _SHA_RE.fullmatch(out):
        raise ValueError(f"git rev-parse {ref} returned invalid SHA: {out!r}")
    return out


def runtime_native_sha256(runtime_dir: Path) -> str:
    files = sorted(
        list(runtime_dir.glob("keel_*.[ch]")) + list(runtime_dir.glob("test_*.c")),
        key=lambda p: p.name,
    )
    h = hashlib.sha256()
    for p in files:
        if not p.is_file():
            continue
        norm = p.read_bytes().replace(b"\r\n", b"\n")
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(str(len(norm)).encode("ascii"))
        h.update(b"\0")
        h.update(norm)
        h.update(b"\n")
    return h.hexdigest()


def clang_first_line(clang: str) -> str:
    out = subprocess.check_output([clang, "--version"], text=True, encoding="utf-8", errors="replace")
    return out.splitlines()[0].strip() if out.splitlines() else ""


def build_expected_meta(
    head_sha: str,
    checkout_sha: str,
    checkout_tree_sha: str,
    seeds_dir: Path,
    runtime_dir: Path,
    clang: str,
) -> dict:
    for label, val in (("head_sha", head_sha), ("checkout_sha", checkout_sha), ("checkout_tree_sha", checkout_tree_sha)):
        if not _SHA_RE.fullmatch(val):
            raise ValueError(f"invalid {label}: {val!r}")
    prov = json.loads((seeds_dir / "provenance.json").read_text(encoding="utf-8"))
    return {
        "schema_version": 2,
        "workflow_path": CI_WORKFLOW_PATH,
        "head_sha": head_sha,
        "checkout_sha": checkout_sha,
        "checkout_tree_sha": checkout_tree_sha,
        "archive_commit": prov["archive_commit"],
        "seed_manifest_sha256": sha256_file(seeds_dir / "MANIFEST.sha256"),
        "runtime_native_sha256": runtime_native_sha256(runtime_dir),
        "clang_version": clang_first_line(clang),
    }


def validate_meta(actual: dict, expected: dict, keel_path: Path) -> None:
    if not isinstance(actual, dict):
        raise ValueError("stage2-meta.json is not an object")
    # Exact tree SHA + workflow + seed + runtime + clang match prevents stale M1/M2 PR merges.
    for key in (
        "schema_version",
        "workflow_path",
        "head_sha",
        "checkout_tree_sha",
        "archive_commit",
        "seed_manifest_sha256",
        "runtime_native_sha256",
        "clang_version",
    ):
        if actual.get(key) != expected.get(key):
            raise ValueError(f"metadata mismatch for {key}: got {actual.get(key)!r}, expected {expected.get(key)!r}")
    actual_bytes = keel_path.stat().st_size
    if actual.get("keel_bytes") != actual_bytes:
        raise ValueError(f"keel size mismatch: got {actual_bytes}, expected {actual.get('keel_bytes')!r}")
    actual_sha = sha256_file(keel_path)
    if actual.get("keel_sha256") != actual_sha:
        raise ValueError(f"keel SHA-256 mismatch: got {actual_sha}, expected {actual.get('keel_sha256')!r}")


def safe_extract_zip(zip_path: Path, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    out_real = out_dir.resolve()
    total_size = 0
    with zipfile.ZipFile(zip_path, "r") as zf:
        names = set()
        for info in zf.infolist():
            name = info.filename
            if name not in ALLOWED_MEMBERS:
                raise ValueError(f"unexpected archive member: {name!r}")
            if name in names:
                raise ValueError(f"duplicate archive member: {name!r}")
            if info.flag_bits & 0x1:
                raise ValueError(f"refusing encrypted archive member: {name!r}")
            if info.compress_type not in ALLOWED_COMPRESS_TYPES:
                raise ValueError(f"unsupported compression type {info.compress_type} for {name!r}")
            mode = (info.external_attr >> 16) & 0o170000
            if mode == stat.S_IFLNK:
                raise ValueError(f"refusing symlink member: {name!r}")
            total_size += info.file_size
            if total_size > MAX_UNCOMPRESSED_BYTES:
                raise ValueError("artifact exceeds maximum allowed uncompressed size")
            names.add(name)
            dest = (out_dir / name).resolve()
            if not dest.is_relative_to(out_real):
                raise ValueError(f"archive member escapes output dir: {name!r}")
            written = 0
            with zf.open(info, "r") as src, dest.open("wb") as dst:
                while True:
                    chunk = src.read(1024 * 1024)
                    if not chunk:
                        break
                    written += len(chunk)
                    if written > MAX_UNCOMPRESSED_BYTES:
                        raise ValueError("extracted archive exceeded size limit")
                    dst.write(chunk)
        if names != ALLOWED_MEMBERS:
            raise ValueError(f"incomplete artifact members: {sorted(names)}")


def select_ci_runs(runs: list[dict], repo: str, head_sha: str) -> list[dict]:
    selected = []
    for run in runs:
        if not isinstance(run, dict):
            continue
        if run.get("path") != CI_WORKFLOW_PATH:
            continue
        if run.get("head_sha") != head_sha:
            continue
        if run.get("event") not in ALLOWED_EVENTS:
            continue
        if (run.get("repository") or {}).get("full_name") != repo:
            continue
        if run.get("conclusion") not in (None, "success"):
            continue
        selected.append(run)
    selected.sort(key=lambda r: int(r.get("id", 0)), reverse=True)
    return selected


def bootstrap_step_succeeded(jobs: list[dict]) -> bool:
    for job in jobs:
        if not isinstance(job, dict):
            continue
        if job.get("name") != "bootstrap-linux-x64":
            continue
        for step in job.get("steps") or []:
            if isinstance(step, dict) and step.get("name") == BOOTSTRAP_STEP_NAME:
                if step.get("status") == "completed" and step.get("conclusion") == "success":
                    return True
    return False


def select_artifact(artifacts: list[dict], artifact_name: str, run_id: int, head_sha: str) -> dict | None:
    candidates = []
    for art in artifacts:
        if not isinstance(art, dict):
            continue
        if art.get("name") != artifact_name:
            continue
        if art.get("expired"):
            continue
        wf = art.get("workflow_run") or {}
        if int(wf.get("id", -1)) != int(run_id):
            continue
        if wf.get("head_sha") != head_sha:
            continue
        candidates.append(art)
    if not candidates:
        return None
    candidates.sort(key=lambda a: int(a.get("id", 0)), reverse=True)
    return candidates[0]


def _gh_api_json(endpoint: str) -> dict:
    raw = subprocess.check_output(
        ["gh", "api", endpoint],
        text=True,
        encoding="utf-8",
        stderr=subprocess.PIPE,
    )
    return json.loads(raw)


def _gh_api_download(endpoint: str, dest: Path) -> None:
    with dest.open("wb") as dst:
        subprocess.run(
            ["gh", "api", endpoint],
            check=True,
            stdout=dst,
            stderr=subprocess.PIPE,
            timeout=120,
        )


def _cleanup_paths(out_dir: Path, zip_path: Path) -> None:
    for p in (out_dir / "keel", out_dir / "stage2-meta.json", zip_path):
        try:
            if p.exists():
                p.unlink()
        except OSError:
            pass


def cmd_write_meta(args: argparse.Namespace) -> int:
    head_sha = args.head_sha or os.environ.get("GITHUB_SHA", "")
    checkout_sha = args.checkout_sha or git_rev_parse("HEAD")
    checkout_tree_sha = args.checkout_tree_sha or git_rev_parse("HEAD^{tree}")
    keel_path = Path(args.keel).resolve()
    if not keel_path.is_file():
        raise FileNotFoundError(f"keel binary not found: {keel_path}")
    meta = build_expected_meta(head_sha, checkout_sha, checkout_tree_sha, args.seeds_dir, args.runtime_dir, args.clang)
    meta["keel_sha256"] = sha256_file(keel_path)
    meta["keel_bytes"] = keel_path.stat().st_size
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote Stage 2 artifact metadata (tree={checkout_tree_sha[:12]}) -> {out_path}")
    return 0


def _write_github_output(path: str | None, key: str, value: str) -> None:
    if not path:
        return
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(f"{key}={value}\n")


def cmd_fetch(args: argparse.Namespace) -> int:
    repo = args.repo or os.environ.get("GITHUB_REPOSITORY", "")
    head_sha = args.head_sha or os.environ.get("GITHUB_SHA", "")
    if not repo or not _SHA_RE.fullmatch(head_sha):
        print("[stage2-reuse] skipping: missing repository or valid 40-hex head SHA", flush=True)
        return 0
    if not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"):
        print("[stage2-reuse] skipping: no GH_TOKEN configured", flush=True)
        return 0
    try:
        checkout_sha = args.checkout_sha or git_rev_parse("HEAD")
        checkout_tree_sha = args.checkout_tree_sha or git_rev_parse("HEAD^{tree}")
        runs_payload = _gh_api_json(f"repos/{repo}/actions/workflows/ci.yml/runs?head_sha={head_sha}&per_page=20")
    except (OSError, subprocess.CalledProcessError, json.JSONDecodeError, ValueError) as exc:
        print(f"[stage2-reuse] unavailable ({exc}); falling back to live build", flush=True)
        return 0
    runs = select_ci_runs(runs_payload.get("workflow_runs") or [], repo, head_sha)
    if not runs:
        print(f"[stage2-reuse] no matching ci.yml run for head {head_sha[:12]}; falling back to live build", flush=True)
        return 0
    artifact_name = f"{ARTIFACT_PREFIX}{checkout_tree_sha}"
    chosen_art = None
    chosen_run_id = None
    for run in runs:
        run_id = int(run["id"])
        try:
            jobs_payload = _gh_api_json(f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=50")
            if not bootstrap_step_succeeded(jobs_payload.get("jobs") or []):
                continue
            art_payload = _gh_api_json(f"repos/{repo}/actions/runs/{run_id}/artifacts?per_page=50")
        except (OSError, subprocess.CalledProcessError, json.JSONDecodeError, ValueError):
            continue
        art = select_artifact(art_payload.get("artifacts") or [], artifact_name, run_id, head_sha)
        if art is not None:
            chosen_art = art
            chosen_run_id = run_id
            break
    if chosen_art is None:
        print(f"[stage2-reuse] no verified artifact {artifact_name} ready yet; falling back to live build", flush=True)
        return 0
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    zip_path = out_dir / "stage2.zip"
    try:
        _gh_api_download(f"repos/{repo}/actions/artifacts/{chosen_art['id']}/zip", zip_path)
        safe_extract_zip(zip_path, out_dir)
        actual_meta = json.loads((out_dir / "stage2-meta.json").read_text(encoding="utf-8"))
        expected_meta = build_expected_meta(
            head_sha, checkout_sha, checkout_tree_sha, args.seeds_dir, args.runtime_dir, args.clang
        )
        keel_path = out_dir / "keel"
        validate_meta(actual_meta, expected_meta, keel_path)
        keel_path.chmod(0o755)
    except (
        OSError,
        subprocess.CalledProcessError,
        json.JSONDecodeError,
        RecursionError,
        ValueError,
        RuntimeError,
        zipfile.BadZipFile,
        zlib.error,
    ) as exc:
        print(f"[stage2-reuse] rejected artifact ({exc}); falling back to live build", flush=True)
        _cleanup_paths(out_dir, zip_path)
        return 0
    finally:
        if zip_path.exists():
            try:
                zip_path.unlink()
            except OSError:
                pass
    print(
        f"[stage2-reuse] verified ci.yml run={chosen_run_id} artifact={chosen_art['id']} "
        f"tree={checkout_tree_sha[:12]} -> {keel_path}",
        flush=True,
    )
    _write_github_output(args.github_output or os.environ.get("GITHUB_OUTPUT"), "keel_bin", str(keel_path.resolve()))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    wp = sub.add_parser("write-meta")
    wp.add_argument("--keel", required=True)
    wp.add_argument("--out", required=True)
    wp.add_argument("--head-sha", default=None)
    wp.add_argument("--checkout-sha", default=None)
    wp.add_argument("--checkout-tree-sha", default=None)
    wp.add_argument("--seeds-dir", type=Path, default=SEEDS_DIR)
    wp.add_argument("--runtime-dir", type=Path, default=RUNTIME_DIR)
    wp.add_argument("--clang", default="clang")
    wp.set_defaults(func=cmd_write_meta)

    fp = sub.add_parser("fetch")
    fp.add_argument("--out-dir", required=True)
    fp.add_argument("--head-sha", default=None)
    fp.add_argument("--checkout-sha", default=None)
    fp.add_argument("--checkout-tree-sha", default=None)
    fp.add_argument("--repo", default=None)
    fp.add_argument("--seeds-dir", type=Path, default=SEEDS_DIR)
    fp.add_argument("--runtime-dir", type=Path, default=RUNTIME_DIR)
    fp.add_argument("--clang", default="clang")
    fp.add_argument("--github-output", default=None)
    fp.set_defaults(func=cmd_fetch)

    args = ap.parse_args()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
