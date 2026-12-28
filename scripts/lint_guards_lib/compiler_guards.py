"""Compiler architecture, INV-003, and IR/LLVM guards (LG-001, LG-002, LG-011..LG-014)."""
from __future__ import annotations

import json
import pathlib
import re
from typing import Dict, List, Sequence, Set, Tuple

from .common import (
    BASELINES,
    COMPOSITION_LAYERS,
    INV003_HARD_LOC,
    INV003_SOFT_WARN_LOC,
    LAYER_RANK,
    NATIVE_C_WARN_LOC,
    RUNTIME_MONOLITHS,
    RUNTIME_MONOLITH_WARN_LOC,
    GuardReport,
    _check_multiset_ratchet,
    _extract_keel_string_literals,
    _find_balanced_paren_end,
    _lex_keel_imports_and_strings,
    _read_text,
    _read_text_strict,
    _split_balanced_args,
    _tarjan_sccs,
)

# ---- Guard 1: LG-001 .arch-budget.json import graph ----

def check_arch_budget(repo: pathlib.Path, report: GuardReport) -> None:
    budget_path = repo / ".arch-budget.json"
    compiler_dir = repo / "compiler"
    if not budget_path.is_file() or not compiler_dir.is_dir():
        return
    report.checks += 1
    try:
        raw_budget = _read_text_strict(budget_path)
    except UnicodeDecodeError as exc:
        report.err("LG-001", ".arch-budget.json", f"invalid UTF-8 encoding: {exc}")
        return
    try:
        budget = json.loads(raw_budget)
    except json.JSONDecodeError as exc:
        report.err("LG-001", ".arch-budget.json", f"malformed JSON: {exc}")
        return
    if not isinstance(budget, dict):
        report.err("LG-001", ".arch-budget.json", "root value must be a JSON object")
        return
    if "disabled" in budget:
        if not isinstance(budget["disabled"], bool):
            report.err("LG-001", ".arch-budget.json", f"`disabled` must be boolean, got {type(budget['disabled']).__name__}")
            return
        if budget["disabled"] is True:
            return
    limits = budget.get("limits", {})
    if not isinstance(limits, dict):
        report.err("LG-001", ".arch-budget.json", "`limits` must be a JSON object")
        return

    mod_files: Dict[str, pathlib.Path] = {}
    mod_layer: Dict[str, str] = {}
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(compiler_dir).as_posix()
        parts = rel.split("/")
        stem = fpath.stem
        if len(parts) == 1:
            key = stem
            layer = stem
        else:
            layer = parts[0]
            key = f"{layer}.{stem}"
        if key in mod_files:
            report.err(
                "LG-001",
                f"compiler/{rel}",
                f"duplicate module key `{key}` collides with {mod_files[key].relative_to(repo).as_posix()}",
            )
            continue
        mod_files[key] = fpath
        mod_layer[key] = layer

    adj: Dict[str, Set[str]] = {k: set() for k in mod_files}
    layer_adj: Dict[str, Set[str]] = {}
    for key, fpath in mod_files.items():
        src_layer = mod_layer[key]
        layer_adj.setdefault(src_layer, set())
        imports, _ = _lex_keel_imports_and_strings(_read_text(fpath), fpath.relative_to(repo).as_posix(), report)
        for imp_layer, imp_name in imports:
            target = f"{imp_layer}.{imp_name}"
            if target in mod_files:
                adj[key].add(target)
                if imp_layer != src_layer:
                    layer_adj[src_layer].add(imp_layer)

    sccs = _tarjan_sccs(sorted(mod_files), adj)
    scc_count = len(sccs)
    max_scc = max((len(c) for c in sccs), default=0)
    report.checks += 2
    if limits.get("scc_count") is not None and scc_count > limits["scc_count"]:
        report.err("LG-001", ".arch-budget.json", f"scc_count={scc_count} > {limits['scc_count']}: {sccs[:3]}")
    if limits.get("max_scc_size") is not None and max_scc > limits["max_scc_size"]:
        report.err("LG-001", ".arch-budget.json", f"max_scc_size={max_scc} > {limits['max_scc_size']}: {sccs[:3]}")

    upper_edges: List[str] = []
    for src, targets in sorted(adj.items()):
        sr = LAYER_RANK.get(mod_layer[src])
        if sr is None:
            continue
        for dst in sorted(targets):
            dr = LAYER_RANK.get(mod_layer[dst])
            if dr is not None and dr > sr:
                upper_edges.append(f"{src}->{dst}")
    report.checks += 1
    if limits.get("upper_triangle_edges") is not None and len(upper_edges) > limits["upper_triangle_edges"]:
        report.err(
            "LG-001",
            ".arch-budget.json",
            f"upper_triangle_edges={len(upper_edges)} > {limits['upper_triangle_edges']}: {upper_edges[:5]}",
        )

    fan_limit = limits.get("max_module_fan_out")
    if fan_limit is not None:
        report.checks += 1
        for layer, targets in sorted(layer_adj.items()):
            if layer in COMPOSITION_LAYERS:
                continue
            if len(targets) > fan_limit:
                report.err(
                    "LG-001",
                    f"compiler/{layer}",
                    f"cross-layer fan-out={len(targets)} > {fan_limit}: {sorted(targets)}",
                )


# ---- Guard 2: LG-002 INV-003 soft LOC warning & runtime monolith advisory ----

def check_inv003_and_monoliths(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if compiler_dir.is_dir():
        for fpath in sorted(compiler_dir.rglob("*.keel")):
            rel = fpath.relative_to(repo).as_posix()
            loc = len(_read_text(fpath).splitlines())
            report.checks += 1
            if loc > INV003_HARD_LOC:
                report.err("LG-002", rel, f"INV-003 exceeded: {loc} > {INV003_HARD_LOC} LOC")
            elif loc > INV003_SOFT_WARN_LOC:
                report.warn(
                    "LG-002",
                    rel,
                    f"INV-003 soft warning: {loc}/{INV003_HARD_LOC} LOC ({INV003_HARD_LOC - loc} headroom)",
                )
    rt_candidates: List[pathlib.Path] = []
    for rel in RUNTIME_MONOLITHS:
        p = repo / rel
        if p.is_file():
            rt_candidates.append(p)
    for sub, pat in (("runtime/wasm_host", "*.mjs"), ("runtime/clr", "*.cs"), ("runtime/jvm", "*.java")):
        d = repo / sub
        if d.is_dir():
            for p in sorted(d.glob(pat)):
                if p.is_file() and p not in rt_candidates:
                    rt_candidates.append(p)
    for p in rt_candidates:
        rel = p.relative_to(repo).as_posix()
        loc = len(_read_text(p).splitlines())
        report.checks += 1
        if loc > RUNTIME_MONOLITH_WARN_LOC:
            report.warn("LG-002", rel, f"runtime monolith advisory: {loc} LOC (> {RUNTIME_MONOLITH_WARN_LOC})")
    native_dir = repo / "runtime" / "native"
    if native_dir.is_dir():
        for p in sorted(native_dir.glob("*.c")):
            if not p.is_file():
                continue
            rel = p.relative_to(repo).as_posix()
            loc = len(_read_text(p).splitlines())
            report.checks += 1
            if loc > NATIVE_C_WARN_LOC:
                report.warn("LG-002", rel, f"native C monolith advisory: {loc} LOC (> {NATIVE_C_WARN_LOC})")


# ---- Guard 11: LG-011 Compiler Bool-parameter transposition / reuse-vs-tbaa mismatch ----

def _collect_bool_fn_sigs(compiler_dir: pathlib.Path) -> Dict[Tuple[str, int], List[Tuple[str, bool]]]:
    """Collect fn signatures keyed by (name, arity); drop ambiguous same-arity collisions."""
    sigs: Dict[Tuple[str, int], List[Tuple[str, bool]]] = {}
    def_re = re.compile(r"\b(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?\s*\(")
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        txt = _read_text(fpath)
        for m in def_re.finditer(txt):
            open_idx = txt.find("(", m.end() - 1)
            if open_idx < 0:
                continue
            close_idx = _find_balanced_paren_end(txt, open_idx)
            if close_idx < 0:
                continue
            raw_params = _split_balanced_args(txt[open_idx + 1:close_idx])
            parsed: List[Tuple[str, bool]] = []
            for p in raw_params:
                if ":" not in p:
                    continue
                pname, ptype = p.split(":", 1)
                parsed.append((pname.strip(), ptype.strip() == "Bool"))
            if len(parsed) >= 2 and any(is_b for _, is_b in parsed):
                key = (m.group(1), len(parsed))
                if key not in sigs:
                    sigs[key] = parsed
                else:
                    sigs[key] = []
    return {k: v for k, v in sigs.items() if v}


def _ident_tail(expr: str) -> str:
    m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)$", expr.strip())
    return m.group(1) if m else ""


def check_compiler_bool_param_mismatch(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    sigs = _collect_bool_fn_sigs(compiler_dir)
    if not sigs:
        return
    baseline = BASELINES["bool_param_mismatch_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    names = sorted({n for n, _ in sigs})
    call_re = re.compile(r"\b(" + "|".join(re.escape(n) for n in names) + r")\s*\(")
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        txt = _read_text(fpath)
        report.checks += 1
        for m in call_re.finditer(txt):
            prefix = txt[max(0, m.start() - 16):m.start()]
            if re.search(r"\bfn\s+$", prefix):
                continue
            fname = m.group(1)
            open_idx = m.end() - 1
            close_idx = _find_balanced_paren_end(txt, open_idx)
            if close_idx < 0:
                continue
            args = _split_balanced_args(txt[open_idx + 1:close_idx])
            params = sigs.get((fname, len(args)))
            if not params:
                continue
            bool_param_names = {pname for pname, is_b in params if is_b}
            line_no = txt.count("\n", 0, m.start()) + 1
            for (pname, is_b), arg in zip(params, args):
                if not is_b:
                    continue
                tail = _ident_tail(arg)
                if not tail:
                    continue
                mismatch = None
                if "reuse" in tail and "reuse" not in pname:
                    mismatch = f"`{arg}` passed to `{pname}: Bool`"
                elif "tbaa" in tail and "tbaa" not in pname and "opt" not in pname:
                    mismatch = f"`{arg}` passed to `{pname}: Bool`"
                elif tail in bool_param_names and tail != pname:
                    mismatch = f"`{arg}` matches sibling param `{tail}` instead of `{pname}`"
                if mismatch:
                    fp = f"{rel}:{fname}:{pname}:{tail}"
                    observed.append((fp, f"{rel}:{line_no}", f"Bool arg mismatch in {fname}(...): {mismatch}"))
    _check_multiset_ratchet(report, "LG-011", observed, baseline)


# ---- Guard 12: LG-012 Compiler LLVM IR safety (inbounds, wasm32 align, noreturn, lg.pass) ----

def check_llvm_ir_safety(repo: pathlib.Path, report: GuardReport) -> None:
    llvm_dir = repo / "compiler" / "llvm"
    if not llvm_dir.is_dir():
        return
    # Exclude LLVM identifier prefixes (%getelementptr, @getelementptr)
    gep_re = re.compile(r"(?<![%@A-Za-z0-9_])getelementptr\b(?!\s+inbounds\b)")
    ptr_align8_re = re.compile(r"\b(?:load|store)\s+(?:atomic\s+|volatile\s+)*ptr\b[^,\n]*,[^\n]*\balign\s+8\b")
    lg_self_re = re.compile(r"br\s+i1\s+%lg\.pass\b[^\n]*label\s+%ubb_")
    noreturn_rt_re = re.compile(r"\bdeclare\s+i32\s+@keel_rt_[^\n]*\bnoreturn\b|\bnoreturn\b[^\n]*@keel_rt_")
    for fpath in sorted(llvm_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        txt = _read_text(fpath)
        report.checks += 1
        for start_line, lit in _extract_keel_string_literals(txt):
            for offset, sub in enumerate(lit.split("\n")):
                ln = start_line + offset
                if gep_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"`getelementptr` missing `inbounds`: {sub.strip()[:100]}")
                if ptr_align8_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"hardcoded `align 8` on ptr load/store breaks wasm32: {sub.strip()[:100]}")
                if lg_self_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"LoopGuard fail edge jumps to `%ubb_` self-loop: {sub.strip()[:100]}")
                if noreturn_rt_re.search(sub):
                    report.err("LG-012", f"{rel}:{ln}", f"`noreturn` forbidden on status-returning @keel_rt_ helper: {sub.strip()[:100]}")


# ---- Guard 13: LG-013 Compiler powershell.exe cold-start ratchet ----

def _enclosing_keel_fn(lines: Sequence[str], idx1: int) -> str:
    for i in range(idx1 - 1, -1, -1):
        m = re.match(r"^\s*(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b", lines[i])
        if m:
            return m.group(1)
    return "<top>"


def check_compiler_powershell_ratchet(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    baseline = BASELINES["powershell_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        lines = _read_text(fpath).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            if "powershell.exe" in line.lower() and not line.strip().startswith("//"):
                fn = _enclosing_keel_fn(lines, idx)
                observed.append((f"{rel}:{fn}", f"{rel}:{idx}", f"powershell.exe spawn in {fn} (cold-start tax)"))
    _check_multiset_ratchet(report, "LG-013", observed, baseline)


# ---- Guard 14: LG-014 Compiler par.map/par.reduce jobs/threshold guard ----

def check_compiler_par_map_guard(repo: pathlib.Path, report: GuardReport) -> None:
    compiler_dir = repo / "compiler"
    if not compiler_dir.is_dir():
        return
    for fpath in sorted(compiler_dir.rglob("*.keel")):
        rel = fpath.relative_to(repo).as_posix()
        lines = _read_text(fpath).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            if line.strip().startswith("//"):
                continue
            if re.search(r"\bpar\.(map|reduce)\s*\(", line):
                ctx = "\n".join(lines[max(0, idx - 18):idx + 2])
                if not re.search(r"\b(?:jobs|workers|lanes)\b", ctx):
                    report.err(
                        "LG-014",
                        f"{rel}:{idx}",
                        "compiler par.map/par.reduce must guard on jobs/workers/lanes and account for 64-lane threshold (M32)",
                    )
