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
from dataclasses import asdict
import json
import pathlib
import sys
from typing import Optional, Sequence

_SCRIPTS_DIR = str(pathlib.Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from lint_guards_lib.common import (  # noqa: E402,F401
    ALLOWED_RUNTIME_THREAD_FILES,
    BASELINES,
    COMPOSITION_LAYERS,
    GC_EXEMPT_FILES,
    GC_FLAG_TOKENS,
    INV003_HARD_LOC,
    INV003_SOFT_WARN_LOC,
    ISO_STDLIB_HEADERS,
    LAYER_RANK,
    MAX_KEEL_LEX_DEPTH,
    NATIVE_C_WARN_LOC,
    POSIX_ONLY_HEADERS,
    RECOMMENDED_GITATTR_PATTERNS,
    REQUIRED_GITATTR_PATTERNS,
    RUNTIME_MONOLITHS,
    RUNTIME_MONOLITH_WARN_LOC,
    Finding,
    GuardReport,
    _check_multiset_ratchet,
    _eval_pp_node,
    _extract_keel_string_literals,
    _find_balanced_paren_end,
    _is_ident_char,
    _is_ident_start,
    _lex_keel_imports_and_strings,
    _norm_ws,
    _parse_pp_expr,
    _phys_line,
    _pp_branch_can_hold,
    _pp_excludes_win32,
    _pp_implies_gnu,
    _read_text,
    _read_text_strict,
    _scan_keel_imports,
    _splice_c_lines,
    _split_balanced_args,
    _strip_c_comments,
    _strip_outer_parens,
    _tarjan_sccs,
)
from lint_guards_lib.compiler_guards import (  # noqa: E402,F401
    check_arch_budget,
    check_compiler_bool_param_mismatch,
    check_compiler_par_map_guard,
    check_compiler_powershell_ratchet,
    check_inv003_and_monoliths,
    check_llvm_ir_safety,
)
from lint_guards_lib.c_guards import (  # noqa: E402,F401
    check_c11_msvc_portability,
    check_concurrency_runtime_invariants,
    check_gc_core_bypass,
    check_gc_ptr_sub,
    check_redline_tcb_surface,
    check_runtime_thread_boundary,
    check_safe_strto_and_atoi,
    check_snapshot_manifest_sync,
    check_wait_and_local_static,
)
from lint_guards_lib.ecosystem_guards import (  # noqa: E402,F401
    check_benchmarks,
    check_ci_and_release_hygiene,
    check_jvm_clr_anti_patterns,
    check_python_subprocess_safety,
    check_wasm_host_anti_patterns,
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
