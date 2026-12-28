"""Native C11 runtime, GC perimeter, snapshot sync, TCB, and concurrency guards (LG-003..LG-010, LG-020)."""
from __future__ import annotations

import hashlib
import json
import pathlib
import re
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .common import (
    ALLOWED_RUNTIME_THREAD_FILES,
    BASELINES,
    GC_EXEMPT_FILES,
    GC_FLAG_TOKENS,
    ISO_STDLIB_HEADERS,
    POSIX_ONLY_HEADERS,
    GuardReport,
    _check_multiset_ratchet,
    _find_balanced_paren_end,
    _norm_ws,
    _phys_line,
    _pp_excludes_win32,
    _pp_implies_gnu,
    _read_text,
    _read_text_strict,
    _split_balanced_args,
    _strip_c_comments,
    _strip_outer_parens,
)

# ---- Guard 3: LG-003 Plain C11 / MSVC portability & branch-sensitive include ordering ----

_GNU_EXT_RE = re.compile(
    r"\b(__builtin_[A-Za-z0-9_]+|__attribute__\s*\(|__int128(?:_t)?|__asm__|__typeof__)"
)
_STMT_EXPR_RE = re.compile(r"\(\s*\{")


def check_c11_msvc_portability(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    freestanding_or_test = {"keel_gc_core.c", "keel_cabi_check.c", "test_abi_v05.c", "test_gc_smoke.c"}
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        raw = _read_text(fpath)
        clean, phys_map = _strip_c_comments(raw, strip_strings=False)
        code_no_str, _ = _strip_c_comments(raw, strip_strings=True)
        lines = clean.splitlines()
        code_lines = code_no_str.splitlines()
        report.checks += 1

        # Each frame: [excluded_exprs_list, current_expr, saw_else_bool, entry_seen_internal, branch_seen_results]
        pp_stack: List[list] = []
        seen_internal = False
        is_c_checked = fpath.suffix == ".c" and fpath.name not in freestanding_or_test and not fpath.name.startswith("test_")

        def active_conjuncts() -> List[str]:
            conj: List[str] = []
            for frame in pp_stack:
                for ex in frame[0]:
                    conj.append(f"!({ex})")
                cur = frame[1]
                if cur is not None:
                    conj.append(cur)
            return conj

        for idx, line in enumerate(lines, 1):
            plin = _phys_line(phys_map, idx)
            stripped = line.strip()
            if stripped.startswith("#"):
                m_if = re.match(r"^#\s*if\s+(.*)$", stripped)
                m_ifdef = re.match(r"^#\s*ifdef\s+(\w+)", stripped)
                m_ifndef = re.match(r"^#\s*ifndef\s+(\w+)", stripped)
                m_elif = re.match(r"^#\s*elif\s+(.*)$", stripped)
                m_else = re.match(r"^#\s*else\b", stripped)
                m_endif = re.match(r"^#\s*endif\b", stripped)
                if m_if:
                    pp_stack.append([[], m_if.group(1).strip(), False, seen_internal, []])
                    continue
                if m_ifdef:
                    pp_stack.append([[], f"defined({m_ifdef.group(1)})", False, seen_internal, []])
                    continue
                if m_ifndef:
                    pp_stack.append([[], f"!defined({m_ifndef.group(1)})", False, seen_internal, []])
                    continue
                if m_elif and pp_stack:
                    fr = pp_stack[-1]
                    fr[4].append(seen_internal)
                    if fr[1] is not None:
                        fr[0].append(fr[1])
                    fr[1] = m_elif.group(1).strip()
                    seen_internal = fr[3]
                    continue
                if m_else and pp_stack:
                    fr = pp_stack[-1]
                    fr[4].append(seen_internal)
                    if fr[1] is not None:
                        fr[0].append(fr[1])
                    fr[1] = None
                    fr[2] = True
                    seen_internal = fr[3]
                    continue
                if m_endif and pp_stack:
                    fr = pp_stack.pop()
                    fr[4].append(seen_internal)
                    # If no #else, the implicit skipped branch keeps entry state fr[3].
                    if not fr[2]:
                        fr[4].append(fr[3])
                    seen_internal = all(fr[4])
                    continue
                m_inc = re.match(r'^#\s*include\s*([<"])([^>"]+)[>"]', stripped)
                if m_inc:
                    delim, hdr = m_inc.group(1), m_inc.group(2)
                    if hdr in ("keel_rt_internal.h", "keel_cabi.h"):
                        seen_internal = True
                    elif is_c_checked and not seen_internal and delim == "<" and hdr in ISO_STDLIB_HEADERS:
                        report.err(
                            "LG-003",
                            f"{rel}:{plin}",
                            f"ISO C header <{hdr}> may be included before \"keel_rt_internal.h\" (breaks MSVC _CRT_SECURE_NO_WARNINGS)",
                        )
                    if hdr in POSIX_ONLY_HEADERS and not _pp_excludes_win32(active_conjuncts()):
                        report.err(
                            "LG-003",
                            f"{rel}:{plin}",
                            f"POSIX-only header <{hdr}> not guarded by !defined(_WIN32)",
                        )
                continue

            cline = code_lines[idx - 1] if idx - 1 < len(code_lines) else ""
            conj = active_conjuncts()
            m_gnu = _GNU_EXT_RE.search(cline)
            if m_gnu and not _pp_implies_gnu(conj):
                report.err(
                    "LG-003",
                    f"{rel}:{plin}",
                    f"GNU/Clang extension `{m_gnu.group(1).strip()}` used without #if defined(__GNUC__)/__clang__ guard",
                )
            if _STMT_EXPR_RE.search(cline) and not _pp_implies_gnu(conj):
                report.err(
                    "LG-003",
                    f"{rel}:{plin}",
                    "GNU statement expression `({` used without #if defined(__GNUC__)/__clang__ guard",
                )


# ---- Guard 4: LG-004 Unchecked nursery pointer subtraction ----

def check_gc_ptr_sub(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # Normalize optional parens and match identifier.(->)nursery_limit - identifier.(->)nursery_cur
    pat = re.compile(
        r"\(*\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*(?:->|\.)\s*)?nursery_limit\s*\)*\s*-\s*\(*\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*(?:->|\.)\s*)?nursery_cur\s*\)*"
    )
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        report.checks += 1
        for idx, line in enumerate(code.splitlines(), 1):
            if pat.search(line):
                report.err(
                    "LG-004",
                    f"{rel}:{_phys_line(phys_map, idx)}",
                    "raw `nursery_limit - nursery_cur` pointer subtraction is C11 UB on NULL; cast to uintptr_t with nlim > ncur guard",
                )


# ---- Guard 5: LG-005 Safe strto* / ban atoi ----

def _enclosing_c_func_bounds(lines: Sequence[str], line_idx0: int) -> Tuple[str, int, int]:
    """Best-effort enclosing C function name and [start, end) line range."""
    fn_re = re.compile(r"^(?:static\s+|inline\s+|extern\s+)*[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;]*$")
    start = 0
    fn_name = "<unknown>"
    for i in range(line_idx0, -1, -1):
        m = fn_re.match(lines[i])
        if m and m.group(1) not in ("if", "for", "while", "switch", "return"):
            fn_name = m.group(1)
            start = i
            break
    depth = 0
    opened = False
    end = len(lines)
    for i in range(start, len(lines)):
        depth += lines[i].count("{") - lines[i].count("}")
        if "{" in lines[i]:
            opened = True
        if opened and depth <= 0:
            end = i + 1
            break
    return fn_name, start, end


def _has_strict_digit_guard(text_with_chars: str) -> bool:
    if re.search(r"\bisdigit\s*\(", text_with_chars):
        return True
    # Require BOTH lower bound ('0' or 48) and upper bound ('9' or 57) on the same operand.
    m_lo = re.search(r"([A-Za-z_][A-Za-z0-9_\[\]\->\.]*)\s*(?:>=|<)\s*(?:'0'|48\b)", text_with_chars)
    if m_lo:
        op = re.escape(m_lo.group(1))
        if re.search(rf"{op}\s*(?:<=|>)\s*(?:'9'|57\b)", text_with_chars):
            return True
    return False


def check_safe_strto_and_atoi(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # Allow arbitrarily nested parenthesized function designators: ((atoi))(s), ((strtoull))(s, &end, 10)
    atoi_re = re.compile(r"(?:\(\s*)*\b(atoi|atol|atoll)\b(?:\s*\))*\s*\(")
    strto_re = re.compile(r"(?:\(\s*)*\b(strto(?:u?ll?|l))\b(?:\s*\))*\s*\(")
    baseline = BASELINES["unsafe_strto_fingerprints"]
    observed: List[Tuple[str, str, str]] = []
    for fpath in sorted(rt_dir.glob("*.c")):
        rel = fpath.relative_to(repo).as_posix()
        raw = _read_text(fpath)
        clean_chars, phys_map = _strip_c_comments(raw, strip_strings=False)
        code_lines = clean_chars.splitlines()
        report.checks += 1
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            m_atoi = atoi_re.search(line)
            if m_atoi:
                report.err("LG-005", f"{rel}:{plin}", f"unsafe `{m_atoi.group(1)}()` forbidden; use validated strto*")
            m_st = strto_re.search(line)
            if m_st:
                fn, f_start, f_end = _enclosing_c_func_bounds(code_lines, idx - 1)
                before_text = "\n".join(code_lines[f_start:idx - 1])
                after_text = "\n".join(code_lines[idx:f_end])
                # Enforce order: errno=0 BEFORE strto*, errno check AFTER strto* (before next errno=0 or strto*).
                next_reset = re.search(r"\berrno\s*=\s*0\b|\bstrto(?:u?ll?|l)\b", after_text)
                after_slice = after_text[:next_reset.start()] if next_reset else after_text
                has_reset_before = bool(re.search(r"\berrno\s*=\s*0\b", before_text))
                has_check_after = bool(re.search(r"\berrno\s*(?:!=|==)\s*(?:0|ERANGE)\b", after_slice))
                has_digit_guard = _has_strict_digit_guard(before_text) or _has_strict_digit_guard(after_slice)
                if not (has_reset_before and has_check_after and has_digit_guard):
                    open_i = line.find("(", m_st.end() - 1)
                    close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                    call_sig = _norm_ws(line[m_st.start():close_i + 1]) if close_i >= 0 else m_st.group(1)
                    fp = f"{rel}:{fn}:{call_sig}"
                    missing = []
                    if not has_reset_before:
                        missing.append("errno=0 before call")
                    if not has_check_after:
                        missing.append("errno/ERANGE check after call")
                    if not has_digit_guard:
                        missing.append("leading-digit guard")
                    observed.append((fp, f"{rel}:{plin}", f"strto* in {fn} missing {', '.join(missing)}"))
    _check_multiset_ratchet(report, "LG-005", observed, baseline)


# ---- Guard 6: LG-006 Statement-scoped WaitFor* & function-scoped mutable local static ----

def _is_discarded_wait_prefix(prefix: str) -> bool:
    """Return True iff prefix before WaitFor* is strictly statement-introducer/void-cast tokens."""
    s = prefix.strip()
    while s:
        m_lbl = re.match(r"^[A-Za-z_][A-Za-z0-9_]*\s*:\s*", s)
        if m_lbl:
            s = s[m_lbl.end():]
            continue
        m_kw = re.match(r"^(?:else\s+)?(?:if|while|for)\s*\(", s)
        if m_kw:
            open_i = s.find("(", m_kw.start())
            close_i = _find_balanced_paren_end(s, open_i)
            if close_i < 0:
                return False
            s = s[close_i + 1:].strip()
            continue
        m_else = re.match(r"^else\b", s)
        if m_else:
            s = s[m_else.end():].strip()
            continue
        m_void = re.match(r"^\(\s*void\s*\)", s)
        if m_void:
            s = s[m_void.end():].strip()
            continue
        return False
    return True


def check_wait_and_local_static(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    wait_re = re.compile(r"\b(WaitFor(?:Single|Multiple)Objects?)\s*\(")
    wait_base = BASELINES["unchecked_wait_fingerprints"]
    static_base = BASELINES["local_static_fingerprints"]
    obs_waits: List[Tuple[str, str, str]] = []
    obs_statics: List[Tuple[str, str, str]] = []

    for fpath in sorted(rt_dir.glob("*.c")):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        brace_depth = 0
        # Track current function body scope by brace depth.
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            # Detect bare WaitFor* statements (every occurrence on line, paren-depth-aware sep scan).
            for m_w in wait_re.finditer(line):
                before = line[:m_w.start()]
                pdepth = 0
                sep_i = -1
                for bi in range(len(before) - 1, -1, -1):
                    ch = before[bi]
                    if ch == ")":
                        pdepth += 1
                    elif ch == "(":
                        pdepth = max(0, pdepth - 1)
                    elif pdepth == 0 and ch in (";", "{", "}"):
                        sep_i = bi
                        break
                prefix = before[sep_i + 1:].strip() if sep_i >= 0 else before.strip()
                open_i = line.find("(", m_w.end() - 1)
                close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                suffix = line[close_i + 1:].strip() if close_i >= 0 else ""
                is_discarded = _is_discarded_wait_prefix(prefix) and suffix.startswith(";")
                if is_discarded:
                    call_sig = _norm_ws(line[m_w.start():close_i + 1]) if close_i >= 0 else m_w.group(1)
                    obs_waits.append((f"{rel}:{call_sig}", f"{rel}:{plin}", f"unchecked {call_sig} return value"))

            # Function-scoped mutable static (brace depth at `static` token, independent of formatting!).
            for m_st in re.finditer(r"\bstatic\b([^;]+);", line):
                before_st = line[:m_st.start()]
                if brace_depth + before_st.count("{") - before_st.count("}") < 1:
                    continue
                decl = m_st.group(1)
                if re.search(r"\bconst\b", decl):
                    continue
                m_var = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:=|\[|$)", decl)
                if not m_var:
                    continue
                vname = m_var.group(1)
                fn, f_start, f_end = _enclosing_c_func_bounds(code_lines, idx - 1)
                fn_body = "\n".join(code_lines[f_start:f_end])
                synced = bool(
                    re.search(r"\b_Atomic\b", decl)
                    or re.search(rf"(?:par_atomic_|Interlocked|atomic_)\w*\s*\([^)]*&\s*{re.escape(vname)}\b", fn_body)
                )
                if synced:
                    obs_statics.append((f"{rel}:{fn}:{vname}", f"{rel}:{plin}", f"atomic function-local static `{vname}` in {fn}"))
                else:
                    report.err(
                        "LG-006",
                        f"{rel}:{plin}",
                        f"unsynchronized mutable function-local static `{vname}` in {fn} (C11 data race)",
                    )
            brace_depth += line.count("{") - line.count("}")
            if brace_depth < 0:
                brace_depth = 0

    _check_multiset_ratchet(report, "LG-006", obs_waits, wait_base)
    _check_multiset_ratchet(report, "LG-006", obs_statics, static_base)


# ---- Guard 7: LG-007 Single-thread cooperative scheduler boundary (TCB.md:18) ----

def check_runtime_thread_boundary(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    thr_re = re.compile(r"\(?\b(pthread_create|CreateThread|_beginthread|_beginthreadex|thrd_create)\b\)?\s*\(")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        if fpath.name.startswith("test_"):
            continue
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        report.checks += 1
        allowed_here = rel in ALLOWED_RUNTIME_THREAD_FILES
        for idx, line in enumerate(code.splitlines(), 1):
            m = thr_re.search(line)
            if m and not allowed_here:
                report.err(
                    "LG-007",
                    f"{rel}:{_phys_line(phys_map, idx)}",
                    f"OS thread creation `{m.group(1)}()` outside allowed par-pool/pipe-pump files violates proofs/TCB.md:18",
                )


# ---- Guard 8: LG-008 GC core perimeter & bypass guard ----

def check_gc_core_bypass(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    remset_acc_re = re.compile(r"->\s*remset\b")
    remset_free_re = re.compile(r"\bfree\s*\([^;]*->\s*remset\b")
    remset_write_re = re.compile(r"->\s*remset\s*\[[^\]]+\]\s*\)*\s*(?:\+|-|\*|/|%|&|\||\^)?(?<![=!<>])=(?!=)")
    flag_mut_re = re.compile(r"\bflags\s*(?:\|=|&=|\^=|(?<![=!<>])=(?!=))\s*[^;]*\b(KEEL_GC_MARKED|KEEL_GC_FORWARDED)\b")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        if fpath.name in ("keel_gc_core.c", "keel_gc_core.h"):
            for idx, line in enumerate(code_lines, 1):
                for bad in ("malloc(", "calloc(", "realloc(", "free(", "abort("):
                    if bad in line:
                        report.err("LG-008", f"{rel}:{_phys_line(phys_map, idx)}", f"forbidden call `{bad}` in freestanding {fpath.name}")
        elif fpath.name not in GC_EXEMPT_FILES and not fpath.name.startswith("test_gc_"):
            for idx, line in enumerate(code_lines, 1):
                plin = _phys_line(phys_map, idx)
                for tok in GC_FLAG_TOKENS:
                    if re.search(rf"\b{tok}\b", line):
                        report.err("LG-008", f"{rel}:{plin}", f"GC internal flag `{tok}` referenced outside GC core/host")
                if remset_acc_re.search(line) and not remset_free_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct `->remset` access outside keel_gc.c / keel_gc_core.c")
        elif fpath.name in ("keel_gc.c", "keel_rt_internal.h"):
            for idx, line in enumerate(code_lines, 1):
                plin = _phys_line(phys_map, idx)
                if remset_write_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct `->remset[i] =` write bypasses keel_gc_core_write_barrier")
                if flag_mut_re.search(line):
                    report.err("LG-008", f"{rel}:{plin}", "direct KEEL_GC_MARKED/FORWARDED mutation bypasses keel_gc_core_*")


# ---- Guard 9: LG-009 Bidirectional runtime_snapshot + MANIFEST.sha256 sync ----

def check_snapshot_manifest_sync(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    seeds_dir = repo / "bootstrap" / "seeds"
    snap_dir = seeds_dir / "runtime_snapshot"
    prov_path = seeds_dir / "provenance.json"
    man_path = seeds_dir / "MANIFEST.sha256"
    if not (rt_dir.is_dir() and snap_dir.is_dir() and prov_path.is_file() and man_path.is_file()):
        return
    report.checks += 1

    live_files = sorted(
        p.name for p in rt_dir.iterdir()
        if p.is_file() and re.fullmatch(r"(?:keel_\w+\.[ch]|test_\w+\.c)", p.name)
    )
    snap_files = sorted(p.name for p in snap_dir.iterdir() if p.is_file())
    try:
        prov = json.loads(_read_text_strict(prov_path))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        report.err("LG-009", "bootstrap/seeds/provenance.json", f"invalid provenance.json: {exc}")
        return
    prov_files = sorted(prov.get("runtime_snapshot_files", []))

    if live_files != snap_files:
        only_live = sorted(set(live_files) - set(snap_files))
        only_snap = sorted(set(snap_files) - set(live_files))
        report.err(
            "LG-009",
            "bootstrap/seeds/runtime_snapshot",
            f"bidirectional file set drift: only_live={only_live}, only_snap={only_snap}",
        )
    if prov_files != snap_files:
        report.err("LG-009", "bootstrap/seeds/provenance.json", "runtime_snapshot_files drift vs snapshot dir")

    for name in sorted(set(live_files) & set(snap_files)):
        live_b = (rt_dir / name).read_bytes().replace(b"\r\n", b"\n")
        snap_b = (snap_dir / name).read_bytes().replace(b"\r\n", b"\n")
        report.checks += 1
        if live_b != snap_b:
            report.err("LG-009", f"bootstrap/seeds/runtime_snapshot/{name}", "byte drift vs runtime/native/")

    manifest_entries: Dict[str, str] = {}
    try:
        man_text = _read_text_strict(man_path)
    except UnicodeDecodeError as exc:
        report.err("LG-009", "bootstrap/seeds/MANIFEST.sha256", f"invalid UTF-8: {exc}")
        return
    for line in man_text.splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            report.err("LG-009", "bootstrap/seeds/MANIFEST.sha256", f"malformed line: {line!r}")
            continue
        manifest_entries[parts[1].strip()] = parts[0].strip()

    for rel in ["provenance.json", *[f"runtime_snapshot/{n}" for n in snap_files]]:
        want = manifest_entries.get(rel)
        target = seeds_dir / rel
        if want is None:
            report.err("LG-009", f"bootstrap/seeds/{rel}", "missing from MANIFEST.sha256")
            continue
        got = hashlib.sha256(target.read_bytes()).hexdigest()
        report.checks += 1
        if got != want:
            report.err("LG-009", f"bootstrap/seeds/{rel}", f"MANIFEST.sha256 mismatch: {got} != {want}")


# ---- Guard 10: LG-010 Red-line provenance & TCB file presence ----

def check_redline_tcb_surface(repo: pathlib.Path, report: GuardReport) -> None:
    prov_path = repo / "bootstrap" / "seeds" / "provenance.json"
    if not prov_path.is_file():
        return
    try:
        prov = json.loads(_read_text_strict(prov_path))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        report.err("LG-010", "bootstrap/seeds/provenance.json", f"invalid JSON: {exc}")
        return
    report.checks += 1
    if prov.get("abi_version") != 2:
        report.err("LG-010", "bootstrap/seeds/provenance.json", f"abi_version={prov.get('abi_version')} != 2")
    for rel in ("runtime/native/keel_rt.h", "runtime/native/keel_gc_core.h", "runtime/native/keel_gc_core.c",
                "runtime/native/keel_cabi_check.h", "runtime/native/keel_cabi_check.c"):
        report.checks += 1
        if not (repo / rel).is_file():
            report.err("LG-010", rel, "missing frozen TCB/ABI file")


# ---- Guard 20: LG-020 Native concurrency runtime invariants ----

def check_concurrency_runtime_invariants(repo: pathlib.Path, report: GuardReport) -> None:
    rt_dir = repo / "runtime" / "native"
    if not rt_dir.is_dir():
        return
    # 1. Atomic[Int|Bool] must allocate in old-gen and access payload only via keel_atomic_*.
    young_atom_re = re.compile(r"\bkeel_gc_alloc_young\s*\([^;]*\bKEEL_OBJ_ATOMIC\b")
    atom_ptr_decl_re = re.compile(r"\bKeelObjAtomic\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\b")
    for fpath in sorted(list(rt_dir.glob("*.c")) + list(rt_dir.glob("*.h"))):
        if fpath.name.startswith("test_"):
            continue
        rel = fpath.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(fpath), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        atom_vars: Set[str] = set()
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if young_atom_re.search(line):
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "KEEL_OBJ_ATOMIC must be allocated via keel_gc_alloc_old (not keel_gc_alloc_young)",
                )
            for m_decl in atom_ptr_decl_re.finditer(line):
                atom_vars.add(m_decl.group(1))
            if fpath.name == "keel_rt_internal.h":
                continue
            if re.search(r"\(\s*KeelObjAtomic\s*\*\s*\)[^;\n]*->\s*val\b", line):
                report.err("LG-020", f"{rel}:{plin}", "KeelObjAtomic must not access removed `.val` field")
            if re.search(r"\(\s*KeelObjAtomic\s*\*\s*\)[^;\n]*->\s*payload\b", line) and "keel_atomic_" not in line:
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "KeelObjAtomic payload must be accessed via SeqCst keel_atomic_* helper",
                )
            for var in atom_vars:
                if re.search(rf"\b{re.escape(var)}\s*->\s*val\b", line):
                    report.err("LG-020", f"{rel}:{plin}", f"`{var}->val` forbidden on KeelObjAtomic")
                for m_p in re.finditer(rf"\b{re.escape(var)}\s*->\s*payload\b", line):
                    prefix = line[:m_p.start()]
                    if not re.search(r"\bkeel_atomic_(?:load|store|cas)_i64\s*\([^)]*&\s*$", prefix):
                        report.err(
                            "LG-020",
                            f"{rel}:{plin}",
                            f"`{var}->payload` must only be accessed via keel_atomic_{{load,store,cas}}_i64",
                        )

    # 1b. Atomic helpers in keel_rt_internal.h must fail with #error (no plain non-atomic fallback).
    hdr_path = rt_dir / "keel_rt_internal.h"
    if hdr_path.is_file():
        rel = hdr_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(hdr_path), strip_strings=False)
        code_lines = code.splitlines()
        report.checks += 1
        for helper in (
            "keel_atomic_load_i64",
            "keel_atomic_store_i64",
            "keel_atomic_cas_i64",
            "keel_atomic_load_u64",
            "keel_atomic_store_u64",
            "keel_atomic_fetch_add_u64",
            "keel_atomic_cas_u64",
            "keel_atomic_load_ptr",
            "keel_atomic_store_ptr",
        ):
            m_h = re.search(rf"\b{helper}\s*\(", code)
            if not m_h:
                report.err("LG-020", rel, f"keel_rt_internal.h missing `{helper}` helper")
                continue
            h_ln = code.count("\n", 0, m_h.start())
            _, hs, he = _enclosing_c_func_bounds(code_lines, h_ln)
            body = "\n".join(code_lines[hs:he])
            if "#error" not in body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, h_ln + 1)}",
                    f"`{helper}` must use #error in unsupported compiler branch (no non-atomic fallback)",
                )

    # 2. Mutex owner identity must use unique owner_rt (never worker_id), Channel ring must use %,
    #    and step_cont_async_scope must read unjoined failures via scope_child_unjoined_failure (proxy-safe).
    for sched_name in ("keel_sched.c", "keel_sched_shared.c", "keel_send_codec.c"):
        sched_path = rt_dir / sched_name
        if not sched_path.is_file():
            continue
        rel = sched_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(sched_path), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if re.search(r"->\s*owner_id\b", line):
                report.err("LG-020", f"{rel}:{plin}", "KeelObjMutex must use unique `owner_rt`, not `owner_id`")
            if re.search(r"\bowner_rt\b", line) and re.search(r"\bworker_id\b", line):
                report.err("LG-020", f"{rel}:{plin}", "Mutex `owner_rt` must not derive from `worker_id`")
            if re.search(r"&\s*\(\s*(?:buf\s*->\s*)?cap\s*-\s*1\s*\)", line):
                report.err(
                    "LG-020",
                    f"{rel}:{plin}",
                    "Channel ring-buffer wraparound must use `% cap` (not `& (cap - 1)`)",
                )
        m_sc = re.search(r"\bstatic\s+int32_t\s+step_cont_async_scope\s*\(", code)
        if m_sc:
            sc_ln = code.count("\n", 0, m_sc.start())
            _, sc_s, sc_e = _enclosing_c_func_bounds(code_lines, sc_ln)
            sc_body = "\n".join(code_lines[sc_s:sc_e])
            if "scope_child_unjoined_failure" not in sc_body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, sc_ln + 1)}",
                    "step_cont_async_scope must read unjoined failures via `scope_child_unjoined_failure`",
                )
            for m_of in re.finditer(r"(?:->|\.)\s*outcome_failure\b", sc_body):
                off_ln = sc_s + sc_body.count("\n", 0, m_of.start()) + 1
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, off_ln)}",
                    "step_cont_async_scope must use proxy-safe `scope_child_unjoined_failure`, not raw `outcome_failure`",
                )

    # 2b. Dedicated I/O reactor invariants (Gamma Phase 3):
    #     - No realloc on slot table (must use paged slots to prevent cross-thread UAF).
    #     - No uninterruptible Sleep()/win_sleep_hires_ms calls (must wait on wakeable reactor bell).
    for reactor_name in ("keel_reactor.c", "keel_reactor_win.c", "keel_reactor_posix.c"):
        reactor_path = rt_dir / reactor_name
        if not reactor_path.is_file():
            continue
        rel = reactor_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(reactor_path), strip_strings=True)
        report.checks += 1
        # Check arg 1 of realloc(...) and assignment destination `slots = ... realloc(...)` across newlines.
        for m_re in re.finditer(
            r"\brealloc\s*\(\s*[^,;]*\bslots\b|\bslots\s*=\s*(?:\([^;]*\)\s*)?realloc\s*\(",
            code,
        ):
            ln = code.count("\n", 0, m_re.start()) + 1
            report.err(
                "LG-020",
                f"{rel}:{_phys_line(phys_map, ln)}",
                f"{reactor_name} must use paged slot table (never realloc slots)",
            )
        # Catch calls to Sleep(...) / win_sleep_hires_ms(...) across whitespace or parenthesized callables,
        # without false-positiving on function declarations/definitions (`void Sleep(...)`).
        for m_sl in re.finditer(r"(?:\(\s*)?\b(?:win_sleep_hires_ms|Sleep)\b(?:\s*\))?\s*\(", code):
            line_start = code.rfind("\n", 0, m_sl.start()) + 1
            prefix = code[line_start:m_sl.start()].strip()
            if re.match(r"^(?:static\s+|extern\s+|inline\s+)*(?:void|int|DWORD|uint\w*|int\w*)\s*\*?$", prefix):
                continue
            ln = code.count("\n", 0, m_sl.start()) + 1
            report.err(
                "LG-020",
                f"{rel}:{_phys_line(phys_map, ln)}",
                f"{reactor_name} must not call uninterruptible Sleep/win_sleep_hires_ms (use wakeable reactor wait)",
            )

    # 3. par.map stack-frame unwind must go through par_cleanup_stack_frame (unlocks mutex + frees guards).
    par_path = rt_dir / "keel_par.c"
    if par_path.is_file():
        rel = par_path.relative_to(repo).as_posix()
        code, phys_map = _strip_c_comments(_read_text(par_path), strip_strings=True)
        code_lines = code.splitlines()
        report.checks += 1
        m_fn = re.search(r"\bstatic\s+void\s+par_cleanup_stack_frame\s*\(", code)
        if not m_fn:
            report.err("LG-020", rel, "keel_par.c missing `par_cleanup_stack_frame` helper")
        else:
            fn_ln = code.count("\n", 0, m_fn.start())
            _, fn_s, fn_e = _enclosing_c_func_bounds(code_lines, fn_ln)
            body = "\n".join(code_lines[fn_s:fn_e])
            if "keel_mutex_unlock_abandoned" not in body or "keel_frame_free_guards" not in body:
                report.err(
                    "LG-020",
                    f"{rel}:{_phys_line(phys_map, fn_ln + 1)}",
                    "par_cleanup_stack_frame must call keel_mutex_unlock_abandoned and keel_frame_free_guards",
                )
        for idx, line in enumerate(code_lines, 1):
            plin = _phys_line(phys_map, idx)
            if re.search(r"\bpushed\s*->\s*parent\b", line):
                fn_name, _, _ = _enclosing_c_func_bounds(code_lines, idx - 1)
                if fn_name != "par_cleanup_stack_frame":
                    report.err(
                        "LG-020",
                        f"{rel}:{plin}",
                        f"stack-frame unwind loop in `{fn_name}` bypasses `par_cleanup_stack_frame`",
                    )


    # 4. concrete_data in ir_validate_types.keel must reject syntactic TVars (matches FV-4 ty_has_var).
    ivt_path = repo / "compiler" / "ir" / "ir_validate_types.keel"
    if ivt_path.is_file():
        rel = ivt_path.relative_to(repo).as_posix()
        ivt_text = _read_text(ivt_path)
        report.checks += 1
        m_cd = re.search(r"\bpub\s+fn\s+concrete_data\b[\s\S]{0,200}", ivt_text)
        if not m_cd or "r.vars(t).len == 0" not in m_cd.group(0):
            report.err(
                "LG-020",
                rel,
                "concrete_data must check `r.vars(t).len == 0` to match FV-4 concrete_data_ty",
            )
