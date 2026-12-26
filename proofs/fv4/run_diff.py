#!/usr/bin/env python3
"""Same-source KMI1 differential verification between self-hosted Keel and FV-4 oracle.

Produces checksum-valid KMI1 fixtures via the isolated `proofs/fv4/kmi_producer`
Keel package (reusing `ir_lower`/`ir_codec` with prelude) for:
  - all 12 canonical eval fixtures in `tests/differential/corpus.json`
  - frozen golden KMI1 fixture `test/fixtures/golden_kmi_v1.hex`
  - 27 checksum-valid mutations (4 valid boundary/lock-defer/auto-transient/cell-subtype cases + 23 malformed cases)

For every KMI1 fixture, runs:
  1. `keel --kmi-validate-bytes <kmi>` (parsing JSON `ok`)
  2. `keel --dump-ir-json --kmi <kmi>` -> `ValidatorProjection` -> Rocq-extracted FV-4 oracle
and asserts 100% verdict agreement + exact `fn_slot_count` parity on every valid function.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from host_jobs import resolve_jobs  # noqa: E402
PROOFS_FV4 = Path(__file__).resolve().parent
PRODUCER_DIR = PROOFS_FV4 / "kmi_producer"
CORPUS_PATH = ROOT / "tests/differential/corpus.json"
GOLDEN_KMI_PATH = ROOT / "test/fixtures/golden_kmi_v1.hex"
EXE = ".exe" if os.name == "nt" else ""


def load_bootstrap_module():
    spec = importlib.util.spec_from_file_location("keel_bootstrap", ROOT / "bootstrap/bootstrap.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build_live_keel(work: Path, jobs: int = 1) -> Path:
    """Link Stage 1 from host seed + snapshot, then compile live `compiler/` -> Stage 2 (-O0)."""
    boot = load_bootstrap_module()
    target = boot.host_target()
    clang = shutil.which("clang") or "clang"
    raw_seed = boot.verify(boot.SEEDS, target, jobs=jobs)
    boot.check_runtime_snapshot_drift(boot.SEEDS, boot.RUNTIME)
    s1_ll = work / "stage1.ll"
    s1_ll.write_bytes(raw_seed)
    stage1 = work / f"keel-stage1{EXE}"
    snap_objs = boot.compile_runtime_objs(
        clang, boot.SEEDS / "runtime_snapshot", work / "rt_snap_objs", jobs=jobs, opt="-O0"
    )
    boot.link(clang, s1_ll, boot.SEEDS / "runtime_snapshot", stage1, rt_objs=snap_objs, opt="-O0", jobs=jobs, shard=(jobs > 1), obj_dir=work / "s1_ir_objs")
    if jobs > 1:
        with ThreadPoolExecutor(max_workers=1) as rt_pool:
            live_objs_fut = rt_pool.submit(
                boot.compile_runtime_objs, clang, boot.RUNTIME, work / "rt_live_objs", max(1, jobs - 1), "-O0"
            )
            s2_ll = boot.emit(stage1, work, 2)
            live_objs = live_objs_fut.result()
    else:
        s2_ll = boot.emit(stage1, work, 2)
        live_objs = boot.compile_runtime_objs(clang, boot.RUNTIME, work / "rt_live_objs", jobs=1, opt="-O0")
    stage2 = work / f"keel-stage2{EXE}"
    boot.link(clang, s2_ll, boot.RUNTIME, stage2, rt_objs=live_objs, opt="-O0", jobs=jobs, shard=(jobs > 1), obj_dir=work / "s2_ir_objs")
    return stage2


def keel_env(home: Path):
    env = {k: v for k, v in os.environ.items() if not k.startswith("KEEL_")}
    env.update(
        KEEL_HOME=str(home),
        KEEL_STD_DIR=str(ROOT / "std"),
        KEEL_RUNTIME_DIR=str(ROOT / "runtime/native"),
    )
    return env


def run(cmd, env=None, cwd=ROOT):
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, encoding="utf-8", timeout=600)
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed (exit {res.returncode}): {' '.join(map(str, cmd))}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--oracle-bin", required=True, type=Path, help="Compiled check_fv4_diff binary")
    ap.add_argument("--keel", type=Path, default=None, help="Path to live self-hosted keel binary")
    ap.add_argument("-j", "--jobs", type=int, default=None,
                    help="Max parallel workers (dynamically capped at 80%% of host CPUs)")
    args = ap.parse_args()
    workers = resolve_jobs(args.jobs)

    keel_bin = args.keel
    if keel_bin is None and os.environ.get("KEEL_BIN"):
        keel_bin = Path(os.environ["KEEL_BIN"])

    with tempfile.TemporaryDirectory(prefix="keel_fv4_diff_") as td:
        work = Path(td)
        home = work / "home"
        home.mkdir()
        env = keel_env(home)

        boot = load_bootstrap_module()
        boot.check_runtime_snapshot_drift(boot.SEEDS, boot.RUNTIME)
        if keel_bin is None:
            print("[keel-fv] building live self-hosted keel (Stage 1 -> Stage 2) for FV-4 diff...", flush=True)
            boot_dir = work / "boot"
            boot_dir.mkdir()
            keel_bin = build_live_keel(boot_dir, jobs=workers)
        keel_bin = keel_bin.resolve()

        # Compile isolated KMI1 fixture producer under proofs/fv4/kmi_producer
        producer_bin = work / f"fv4_kmi_producer{EXE}"
        run(
            [keel_bin, "--emit-native", producer_bin, "--project", PRODUCER_DIR, "--no-cache", "--no-opt"],
            env=env,
        )

        src_dir = work / "src"
        kmi_dir = work / "kmi"
        mut_dir = work / "mut"
        json_dir = work / "json"
        for d in (src_dir, kmi_dir, mut_dir, json_dir):
            d.mkdir()

        fixtures = []  # (label, expected_ok, kmi_path)

        # 1. All 12 canonical eval fixtures from tests/differential/corpus.json
        corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8"))
        canonical = corpus["canonical_eval"]
        if len(canonical) != 12:
            raise RuntimeError(f"expected 12 canonical_eval fixtures in corpus.json, found {len(canonical)}")

        def _emit_canonical(case):
            name = case["name"]
            src_path = src_dir / f"{name}.keel"
            src_path.write_text(case["source"], encoding="utf-8")
            kmi_path = kmi_dir / f"{name}.kmi"
            run([producer_bin, "emit-file", src_path, kmi_path], env=env)
            return (f"canonical:{name}", True, kmi_path)

        if workers <= 1:
            fixtures.extend(_emit_canonical(case) for case in canonical)
        else:
            with ThreadPoolExecutor(max_workers=min(workers, len(canonical))) as pool:
                fixtures.extend(pool.map(_emit_canonical, canonical))

        # 2. Frozen golden KMI1 fixture (includes Int64.min_int, -0.0, NaN)
        fixtures.append(("golden:kmi_v1", True, GOLDEN_KMI_PATH))

        # 3. Checksum-valid mutated KMI1 fixtures (must cover all 27 mutations -> 40 total unique cases)
        run([producer_bin, "emit-mutations", mut_dir], env=env)
        mutations = []
        for line in (mut_dir / "mutations.tsv").read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            mname, expected_s, fname = line.split("\t")
            mpath = mut_dir / fname
            if not mpath.is_file():
                raise RuntimeError(f"missing emitted mutation fixture {mpath}")
            mutations.append((f"mutation:{mname}", expected_s == "true", mpath))
        if len(mutations) != 27:
            raise RuntimeError(f"expected 27 mutation fixtures in mutations.tsv, found {len(mutations)}")
        fixtures.extend(mutations)
        labels = [label for label, _, _ in fixtures]
        if len(fixtures) != 40 or len(set(labels)) != 40:
            raise RuntimeError(
                f"expected 40 unique FV-4 diff fixtures (12 canonical + 1 golden + 27 mutations), "
                f"got {len(fixtures)} ({len(set(labels))} unique)"
            )

        # 4. Run same-source --kmi-validate-bytes and --dump-ir-json --kmi for every fixture
        def _inspect_fixture(item):
            idx, (label, expected_ok, kmi_path) = item
            val_out = run([keel_bin, "--kmi-validate-bytes", kmi_path], env=env)
            val_json = json.loads(val_out)
            if "ok" not in val_json or not isinstance(val_json["ok"], bool):
                raise RuntimeError(f"[{label}] invalid --kmi-validate-bytes JSON: {val_out!r}")
            keel_ok = val_json["ok"]

            ir_json = run([keel_bin, "--dump-ir-json", "--kmi", kmi_path], env=env)
            json_path = json_dir / f"{idx:03d}.json"
            json_path.write_text(ir_json, encoding="utf-8")
            return f"{label}\t{'true' if expected_ok else 'false'}\t{'true' if keel_ok else 'false'}\t{json_path}"

        indexed = list(enumerate(fixtures))
        if workers <= 1:
            manifest_rows = [_inspect_fixture(item) for item in indexed]
        else:
            with ThreadPoolExecutor(max_workers=min(workers, len(indexed))) as pool:
                manifest_rows = list(pool.map(_inspect_fixture, indexed))

        manifest_path = work / "manifest.tsv"
        manifest_path.write_text("\n".join(manifest_rows) + "\n", encoding="utf-8")

        # 5. Invoke compiled Rocq-extracted FV-4 differential oracle
        out = run([args.oracle_bin, manifest_path], env=env)
        print(out, end="")


if __name__ == "__main__":
    main()
