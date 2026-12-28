#!/usr/bin/env python3
"""OCaml-free self-hosted Keel test harness (Stage v0.7 M5 / pre-M6).

Runs the full Keel test surface using only a self-hosted `keel` binary,
`clang`, `node`, `z3`, and Python 3 — zero OCaml, zero Dune.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
import re
import sys
import tempfile
import time
import traceback

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_SCRIPTS_DIR = os.path.join(REPO, "scripts")
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from host_jobs import resolve_jobs  # noqa: E402
from self_hosted_suites import ctx  # noqa: E402
from self_hosted_suites.backends import (  # noqa: E402,F401
    suite_clr_backend,
    suite_jvm_backend,
)
from self_hosted_suites.cli_and_bootstrap import (  # noqa: E402,F401
    suite_bootstrap_fixed_point,
    suite_cli_pkg_opt_interop,
    suite_manifest_sync,
    suite_runtime_dir_precedence,
)
from self_hosted_suites.extensions import (  # noqa: E402,F401
    suite_plugins_and_parallel,
    suite_postcore_any,
)
from self_hosted_suites.lint_and_native import (  # noqa: E402,F401
    _run_native_c_sanitized,
    suite_keel_tests,
    suite_lint,
    suite_native_c_runtime,
)
from self_hosted_suites.parity import (  # noqa: E402,F401
    suite_differential_corpus,
    suite_five_way_parity,
    suite_four_backend_opt_differential,
)


def _preload_suite_modules(suite_names):
    return None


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
        ctx._TLS.keel_home = kh
        try:
            n = fn()
        finally:
            ctx._TLS.keel_home = None
    return name, n, time.time() - st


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
    ctx._init_scheduler(workers, multi_suite=(len(suite_names) > 1), has_bootstrap=has_bootstrap)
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
        with ctx._PRINT_LOCK:
            print(f"[PASS] {name}: {n} checks ({elapsed:.2f}s)", flush=True)

    def _record_fail(name, elapsed, exc, tb):
        report_suites.append({"suite": name, "status": "fail", "checks": 0, "elapsed_s": round(elapsed, 3), "error": str(exc)})
        failures.append((name, exc, tb))
        with ctx._PRINT_LOCK:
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
            "keel_test_jobs": ctx.get_keel_test_jobs(),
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
