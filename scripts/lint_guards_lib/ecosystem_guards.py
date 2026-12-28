"""WASM/JVM/CLR runtime, CI/release hygiene, Python subprocess, and benchmark guards (LG-015..LG-019)."""
from __future__ import annotations

import ast
import pathlib
import re
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .common import (
    BASELINES,
    RECOMMENDED_GITATTR_PATTERNS,
    REQUIRED_GITATTR_PATTERNS,
    GuardReport,
    _check_multiset_ratchet,
    _find_balanced_paren_end,
    _norm_ws,
    _read_text,
    _split_balanced_args,
)

# ---- Guard 15: LG-015 WASM host anti-patterns ----

def _collect_wasm_public_exports(entry_mjs: pathlib.Path) -> Set[str]:
    if not entry_mjs.is_file():
        return set()
    txt = _read_text(entry_mjs)
    exported: Set[str] = set()
    for m in re.finditer(r"^\s*export\s+class\s+([A-Za-z_][A-Za-z0-9_]*)\b", txt, re.M):
        exported.add(m.group(1))
    for m in re.finditer(r"\bexport\s*\{([^}]*)\}", txt):
        for item in m.group(1).split(","):
            tok = item.strip()
            if not tok:
                continue
            parts = re.split(r"\s+as\s+", tok)
            for part in parts:
                ident = part.strip()
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ident):
                    exported.add(ident)
    return exported


def check_wasm_host_anti_patterns(repo: pathlib.Path, report: GuardReport) -> None:
    entry_mjs = repo / "runtime" / "keel_wasm_host.mjs"
    mjs_paths: List[pathlib.Path] = []
    if entry_mjs.is_file():
        mjs_paths.append(entry_mjs)
    wasm_host_dir = repo / "runtime" / "wasm_host"
    if wasm_host_dir.is_dir():
        mjs_paths.extend(sorted(p for p in wasm_host_dir.glob("*.mjs") if p.is_file()))
    if not mjs_paths:
        return
    public_exports = _collect_wasm_public_exports(entry_mjs)
    err_base = BASELINES["wasm_error_classes"]
    map_base = BASELINES["wasm_jit_map_fingerprints"]
    obs_errs: List[Tuple[str, str, str]] = []
    obs_maps: List[Tuple[str, str, str]] = []
    for mjs_path in mjs_paths:
        rel = mjs_path.relative_to(repo).as_posix()
        lines = _read_text(mjs_path).splitlines()
        report.checks += 1
        for idx, line in enumerate(lines, 1):
            m_err = re.match(r"^\s*(?:export\s+)?class\s+([A-Za-z_][A-Za-z0-9_]*)\s+extends\s+Error\b", line)
            if m_err:
                cname = m_err.group(1)
                if cname not in public_exports:
                    obs_errs.append((cname, f"{rel}:{idx}", f"non-public `class {cname} extends Error` captures V8 stack on hot paths"))
            m_map = re.search(r"(?<![.\w])(?:params|sargs|vmCode)\s*\.\s*map\s*\([^)]*\)", line)
            if m_map:
                obs_maps.append((f"{rel}:{_norm_ws(m_map.group(0))}", f"{rel}:{idx}", f"`.map(` on JIT metadata (prefer Array.from): {m_map.group(0)}"))
            m_to = re.search(r"\bsetTimeout\s*\([^,]+,\s*(\d+)\s*\)", line)
            if m_to and int(m_to.group(1)) > 2147483647:
                report.err("LG-015", f"{rel}:{idx}", f"setTimeout delay {m_to.group(1)} overflows 32-bit signed int in Node")
    _check_multiset_ratchet(report, "LG-015", obs_errs, err_base)
    _check_multiset_ratchet(report, "LG-015", obs_maps, map_base)


# ---- Guard 16: LG-016 JVM / CLR runtime & MSBuild / .tmp.dll anti-patterns ----

def _scan_java_class_body(lines: Sequence[str], class_name: str) -> List[Tuple[int, str]]:
    out: List[Tuple[int, str]] = []
    in_cls = False
    opened = False
    depth = 0
    for idx, line in enumerate(lines, 1):
        if not in_cls:
            if re.search(rf"\bclass\s+{re.escape(class_name)}\b", line):
                in_cls = True
                if "{" in line:
                    opened = True
                depth += line.count("{") - line.count("}")
                if opened and depth <= 0:
                    in_cls = False
                    opened = False
                    depth = 0
            continue
        out.append((idx, line))
        if "{" in line:
            opened = True
        depth += line.count("{") - line.count("}")
        if opened and depth <= 0:
            in_cls = False
            opened = False
            depth = 0
    return out


def check_jvm_clr_anti_patterns(repo: pathlib.Path, report: GuardReport) -> None:
    jvm_dir = repo / "runtime" / "jvm"
    if jvm_dir.is_dir():
        java_files = sorted(p for p in jvm_dir.glob("*.java") if p.is_file())
        if java_files:
            obs_rem: List[Tuple[str, str, str]] = []
            for java_path in java_files:
                rel = java_path.relative_to(repo).as_posix()
                lines = _read_text(java_path).splitlines()
                report.checks += 1
                for cls_name in ("KTable", "KeelColOps"):
                    for idx, line in _scan_java_class_body(lines, cls_name):
                        for m_rem in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\.\s*remove\s*\(", line):
                            open_i = line.find("(", m_rem.end() - 1)
                            close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                            if close_i < 0:
                                continue
                            recv = m_rem.group(1)
                            arg = _norm_ws(line[open_i + 1:close_i])
                            full_call = line[m_rem.start():close_i + 1]
                            if arg != f"{recv}.size()-1":
                                obs_rem.append((_norm_ws(full_call), f"{rel}:{idx}", f"{cls_name} O(n) `{full_call}`"))
            _check_multiset_ratchet(report, "LG-016", obs_rem, BASELINES["jvm_ktable_remove_fingerprints"])

    clr_dir = repo / "runtime" / "clr"
    if clr_dir.is_dir():
        for cs_path in sorted(p for p in clr_dir.glob("*.cs") if p.is_file()):
            rel = cs_path.relative_to(repo).as_posix()
            lines = _read_text(cs_path).splitlines()
            report.checks += 1
            for cls_name in ("Table", "KeyOps", "TableOps", "ColOps"):
                for idx, line in _scan_java_class_body(lines, cls_name):
                    for m_rem in re.finditer(r"\b(ordered|list|items|entries)\s*\.\s*(Remove(?:At)?)\s*\(", line, re.I):
                        open_i = line.find("(", m_rem.end() - 1)
                        close_i = _find_balanced_paren_end(line, open_i) if open_i >= 0 else -1
                        if close_i < 0:
                            continue
                        recv, meth = m_rem.group(1), m_rem.group(2)
                        arg = _norm_ws(line[open_i + 1:close_i])
                        full_call = line[m_rem.start():close_i + 1]
                        if not (meth.lower() == "removeat" and arg == f"{recv}.Count-1"):
                            report.err("LG-016", f"{rel}:{idx}", f"O(n) `{full_call}` inside {cls_name}")

    scan_paths: List[pathlib.Path] = []
    for sub in ("compiler", "scripts", ".github/workflows"):
        d = repo / sub
        if d.is_dir():
            for p in sorted(d.rglob("*")):
                if p.is_file() and p.suffix in (".keel", ".py", ".yml", ".yaml"):
                    if p.name in ("lint_guards.py", "test_lint_guards.py"):
                        continue
                    scan_paths.append(p)
    msbuild_re = re.compile(r'MSBuildSDKsPath\s*[:=]\s*["\']{2}|MSBuildSDKsPath=\s*(?:$|\s)', re.I)
    tmpdll_re = re.compile(r"(?:/out:|/output:)[^\s\"']*\.tmp\.dll\b", re.I)
    report.checks += 1
    for p in scan_paths:
        rel = p.relative_to(repo).as_posix()
        for idx, line in enumerate(_read_text(p).splitlines(), 1):
            if msbuild_re.search(line):
                report.err("LG-016", f"{rel}:{idx}", "clearing MSBuildSDKsPath breaks .NET SDK resolution")
            if tmpdll_re.search(line):
                report.err("LG-016", f"{rel}:{idx}", "compiling CLR assembly to `*.tmp.dll` corrupts manifest assembly identity (M13)")


# ---- Guard 17: LG-017 CI / release / silent skip / .gitattributes hygiene ----

def _parse_yaml_jobs(text: str) -> Dict[str, str]:
    jobs: Dict[str, List[str]] = {}
    in_jobs = False
    cur_job: Optional[str] = None
    for line in text.splitlines():
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs and line and not line[0].isspace() and not line.startswith("#"):
            break
        if not in_jobs:
            continue
        m_job = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", line)
        if m_job:
            cur_job = m_job.group(1)
            jobs[cur_job] = [line]
        elif cur_job is not None:
            jobs[cur_job].append(line)
    return {k: "\n".join(v) for k, v in jobs.items()}


def _walk_own_stmts(fn_node: ast.AST):
    stack = list(getattr(fn_node, "body", ()))
    while stack:
        cur = stack.pop()
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        yield cur
        stack.extend(ast.iter_child_nodes(cur))


_TOOL_NAMES = frozenset({"node", "clang", "clangxx", "z3", "java", "javac", "d8", "dotnet", "ilasm", "csc"})


def _missing_tool_name(test: ast.AST) -> Optional[str]:
    if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not) and isinstance(test.operand, ast.Name):
        if test.operand.id in _TOOL_NAMES:
            return test.operand.id
    if isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Is):
        if isinstance(test.left, ast.Name) and test.left.id in _TOOL_NAMES:
            if isinstance(test.comparators[0], ast.Constant) and test.comparators[0].value is None:
                return test.left.id
    return None


_CI_NODE_SUITES = frozenset({
    "five_way_differential_parity",
    "cli_pkg_opt_interop_host",
    "differential_corpus",
    "four_backend_opt_differential",
})
_CI_CLANG_SUITES = frozenset({
    "cli_pkg_opt_interop_host",
    "bootstrap_fixed_point",
    "plugins_and_parallel",
    "extern_ffi",
})
_CI_Z3_SUITES = frozenset({
    "keel_unit_and_pkg_tests",
    "cli_pkg_opt_interop_host",
    "four_backend_opt_differential",
})
_CI_JVM_SUITES = frozenset({
    "jvm_backend_and_d8",
    "four_backend_opt_differential",
})
_CI_CLR_SUITES = frozenset({
    "clr_backend",
    "four_backend_opt_differential",
})


def _parse_ci_suite_coverage(body: str) -> Tuple[bool, bool, Set[str]]:
    """Return (has_full_suite, has_only_suite, only_suites) for test_self_hosted.py runs in a job."""
    joined = re.sub(r"[\\`]\r?\n\s*", " ", body)
    has_full = False
    has_only = False
    only_suites: Set[str] = set()
    for raw_line in joined.splitlines():
        s = raw_line.strip()
        if s.startswith("#") or "test_self_hosted.py" not in s:
            continue
        m_only = re.search(r"--only(?:\s+|=)[\"']?([A-Za-z0-9_,-]+)[\"']?", s)
        if m_only:
            has_only = True
            for item in m_only.group(1).split(","):
                tok = item.strip()
                if tok:
                    only_suites.add(tok)
        else:
            has_full = True
    return has_full, has_only, only_suites


def _job_has_require_env(body: str, req: str, allow_expr: bool = False) -> bool:
    if re.search(rf"\b{re.escape(req)}\s*:\s*[\"']?1[\"']?(?:\s*(?:#.*)?$)", body, re.M):
        return True
    if allow_expr and re.search(rf"\b{re.escape(req)}\s*:\s*\$\{{\{{[^\n}}]*[\"']1[\"'][^\n}}]*\}}\}}", body):
        return True
    return False


def check_ci_and_release_hygiene(repo: pathlib.Path, report: GuardReport) -> None:
    ci_path = repo / ".github" / "workflows" / "ci.yml"
    if ci_path.is_file():
        jobs = _parse_yaml_jobs(_read_text(ci_path))
        jvm_base = BASELINES["ci_missing_jvm_require_jobs"]
        report.checks += 1
        for jname, body in sorted(jobs.items()):
            has_full, has_only, only_suites = _parse_ci_suite_coverage(body)
            runs_suite = has_full or has_only
            if runs_suite:
                for req, req_suites in (
                    ("KEEL_REQUIRE_NODE", _CI_NODE_SUITES),
                    ("KEEL_REQUIRE_CLANG", _CI_CLANG_SUITES),
                    ("KEEL_REQUIRE_Z3", _CI_Z3_SUITES),
                ):
                    needed_by_only = bool(only_suites & req_suites)
                    if has_full or needed_by_only:
                        allow_expr = has_full and has_only and not needed_by_only
                        if not _job_has_require_env(body, req, allow_expr=allow_expr):
                            report.err("LG-017", f".github/workflows/ci.yml:{jname}", f"missing `{req}: \"1\"` on job running test_self_hosted.py")
            if (has_full or bool(only_suites & _CI_JVM_SUITES)) and ("setup-java" in body or "openjdk" in body or "temurin" in body):
                allow_jvm_expr = has_full and has_only and not bool(only_suites & _CI_JVM_SUITES)
                if not _job_has_require_env(body, "KEEL_REQUIRE_JVM", allow_expr=allow_jvm_expr):
                    if jname in jvm_base:
                        report.warn("LG-017", f".github/workflows/ci.yml:{jname}", "[baseline] installs JDK 21 without KEEL_REQUIRE_JVM: \"1\"")
                    else:
                        report.err("LG-017", f".github/workflows/ci.yml:{jname}", "installs JDK without KEEL_REQUIRE_JVM: \"1\"")
            if (has_full or bool(only_suites & _CI_CLR_SUITES)) and re.search(r"\bdotnet\b|\bilasm\b", body):
                allow_clr_expr = has_full and has_only and not bool(only_suites & _CI_CLR_SUITES)
                if not _job_has_require_env(body, "KEEL_REQUIRE_CLR", allow_expr=allow_clr_expr):
                    report.err("LG-017", f".github/workflows/ci.yml:{jname}", "installs CLR toolchain without KEEL_REQUIRE_CLR: \"1\"")

    rel_path = repo / ".github" / "workflows" / "release.yml"
    if rel_path.is_file():
        rtxt = _read_text(rel_path)
        report.checks += 1
        if "export_corpus.py" not in rtxt:
            if BASELINES["release_missing_corpus_verify"]:
                report.warn("LG-017", ".github/workflows/release.yml", "[baseline] release packaging omits export_corpus.py --verify")
            else:
                report.err("LG-017", ".github/workflows/release.yml", "release packaging omits export_corpus.py --verify")

    # Reject any --jobs N where int(N) > 1 (catches --jobs 10, --jobs 16, etc.).
    for p in [*(repo / ".github" / "workflows").glob("*.yml"), repo / "proofs" / "Makefile"]:
        if not p.is_file():
            continue
        rel = p.relative_to(repo).as_posix()
        report.checks += 1
        for idx, line in enumerate(_read_text(p).splitlines(), 1):
            for mj in re.finditer(r"--jobs(?:\s+|=)(\d+)\b", line):
                if int(mj.group(1)) > 1:
                    report.err("LG-017", f"{rel}:{idx}", f"hardcoded `--jobs {mj.group(1)}` (>1); use host_jobs.py")

    tsh_files: List[pathlib.Path] = []
    tsh_main = repo / "scripts" / "test_self_hosted.py"
    if tsh_main.is_file():
        tsh_files.append(tsh_main)
    tsh_pkg = repo / "scripts" / "self_hosted_suites"
    if tsh_pkg.is_dir():
        tsh_files.extend(sorted(tsh_pkg.glob("*.py")))
    if tsh_files:
        observed_skips: List[Tuple[str, str, str]] = []
        for tsh_path in tsh_files:
            rel_tsh = tsh_path.relative_to(repo).as_posix()
            src = _read_text(tsh_path)
            tree = ast.parse(src, str(tsh_path))
            report.checks += 1
            for node in ast.walk(tree):
                if isinstance(node, ast.FunctionDef):
                    for sub in _walk_own_stmts(node):
                        if isinstance(sub, ast.If):
                            tname = _missing_tool_name(sub.test)
                            if tname:
                                seg = ast.get_source_segment(src, sub) or ""
                                if "return 0" in seg and "KEEL_REQUIRE_" not in seg and "[SKIP]" not in seg:
                                    observed_skips.append((
                                        f"{node.name}:{tname}",
                                        f"{rel_tsh}:{sub.lineno}",
                                        f"silent `return 0` when `{tname}` missing without KEEL_REQUIRE_*/[SKIP] in {node.name}",
                                    ))
        _check_multiset_ratchet(report, "LG-017", observed_skips, BASELINES["silent_skip_fingerprints"])

    ga_path = repo / ".gitattributes"
    if ga_path.is_file():
        ga_txt = _read_text(ga_path)
        report.checks += 1
        for pat in REQUIRED_GITATTR_PATTERNS:
            if not re.search(rf"^{re.escape(pat)}\s+text\s+eol=lf\b", ga_txt, re.M):
                report.err("LG-017", ".gitattributes", f"missing required LF rule: `{pat} text eol=lf`")
        missing_rec = [
            pat for pat in RECOMMENDED_GITATTR_PATTERNS
            if not re.search(rf"^{re.escape(pat)}\s+text\s+eol=lf\b", ga_txt, re.M)
        ]
        if missing_rec:
            report.warn("LG-017", ".gitattributes", f"[advisory] consider adding `text eol=lf` for {missing_rec}")


# ---- Guard 18: LG-018 Python subprocess timeout & UTF-8 encoding safety (M37, M75) ----

def _cmd_head_name(call: ast.Call) -> str:
    if not call.args:
        return "<unknown>"
    arg0 = call.args[0]
    if isinstance(arg0, (ast.List, ast.Tuple)) and arg0.elts:
        return ast.unparse(arg0.elts[0]) if hasattr(ast, "unparse") else "<cmd>"
    if isinstance(arg0, ast.BinOp) and isinstance(arg0.left, ast.Name):
        return arg0.left.id
    return ast.unparse(arg0) if hasattr(ast, "unparse") else "<cmd>"


def _is_none_kw(node: Optional[ast.AST]) -> bool:
    return node is None or (isinstance(node, ast.Constant) and node.value is None)


def check_python_subprocess_safety(repo: pathlib.Path, report: GuardReport) -> None:
    to_base = BASELINES["subprocess_no_timeout_fingerprints"]
    enc_base = BASELINES["subprocess_no_encoding_fingerprints"]
    obs_to: List[Tuple[str, str, str]] = []
    obs_enc: List[Tuple[str, str, str]] = []
    for folder in ("scripts", "bootstrap"):
        d = repo / folder
        if not d.is_dir():
            continue
        for p in sorted(d.rglob("*.py")):
            if "__pycache__" in p.parts or "lint_guards_lib" in p.parts:
                continue
            if p.name in ("lint_guards.py", "test_lint_guards.py"):
                continue
            rel = p.relative_to(repo).as_posix()
            tree = ast.parse(_read_text(p), str(p))
            report.checks += 1
            fn_map: Dict[int, str] = {}
            for n in ast.walk(tree):
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for sub in _walk_own_stmts(n):
                        fn_map[id(sub)] = n.name
            for node in ast.walk(tree):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if isinstance(node.func.value, ast.Name) and node.func.value.id == "subprocess":
                        kw = {k.arg: k.value for k in node.keywords if k.arg}
                        fn_name = fn_map.get(id(node), "<module>")
                        cmd_h = _cmd_head_name(node).strip("\"'").split("/")[-1]
                        fp = f"{rel}:{fn_name}:{cmd_h}"
                        if node.func.attr == "run" and _is_none_kw(kw.get("timeout")):
                            obs_to.append((fp, f"{rel}:{node.lineno}", f"subprocess.run missing non-None timeout= ({fp})"))
                        if node.func.attr in ("run", "check_output", "Popen"):
                            is_text = any(
                                isinstance(kw.get(k), ast.Constant) and kw[k].value is True
                                for k in ("text", "universal_newlines")
                            )
                            if is_text and _is_none_kw(kw.get("encoding")):
                                obs_enc.append((fp, f"{rel}:{node.lineno}", f"subprocess text=True missing non-None encoding= ({fp})"))
    _check_multiset_ratchet(report, "LG-018", obs_to, to_base)
    _check_multiset_ratchet(report, "LG-018", obs_enc, enc_base)


# ---- Guard 19: LG-019 Optional keel-benchmarks cross-platform lint ----

def _ast_is_status_ok_and_not_parity(node: ast.AST) -> bool:
    if not isinstance(node, ast.BoolOp) or not isinstance(node.op, ast.And):
        return False
    has_ok = False
    has_not_parity = False
    for val in node.values:
        if isinstance(val, ast.Compare) and len(val.ops) == 1 and isinstance(val.ops[0], ast.Eq):
            s = ast.unparse(val)
            if "status" in s and ("'OK'" in s or '"OK"' in s):
                has_ok = True
        if isinstance(val, ast.UnaryOp) and isinstance(val.op, ast.Not):
            if "parity_ok" in ast.unparse(val.operand):
                has_not_parity = True
    return has_ok and has_not_parity


def check_benchmarks(bench_dir: pathlib.Path, report: GuardReport) -> None:
    if not bench_dir.is_dir():
        return
    rb_path = bench_dir / "run_bench.py"
    if rb_path.is_file():
        lines = _read_text(rb_path).splitlines()
        report.checks += 1
        cur_def = ""
        for idx, line in enumerate(lines, 1):
            m_def = re.match(r"^\s*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", line)
            if m_def:
                cur_def = m_def.group(1)
            elif line and not line[0].isspace() and not line.startswith("#"):
                cur_def = ""
            if cur_def == "_ensure_linux_rss_helper" or "measure_rss" in line:
                continue
            ctx = "\n".join(lines[max(0, idx - 3):idx + 3])
            if re.search(r'"(?:-O[23]|-optc-O[23])"', line) and "-ffp-contract=off" not in line:
                if "-ffp-contract=off" not in ctx and re.search(r"clang|-ccopt|-optc", ctx):
                    report.err(
                        "LG-019",
                        f"run_bench.py:{idx}",
                        f"C/stub -O2/-O3 compile command missing `-ffp-contract=off`: {line.strip()[:100]}",
                    )

    for gp in sorted(bench_dir.glob("generate*.py")):
        txt = _read_text(gp)
        report.checks += 1
        # AST check catches redundant parens and reordered operands in Python expressions.
        try:
            tree = ast.parse(txt, str(gp))
            for node in ast.walk(tree):
                if _ast_is_status_ok_and_not_parity(node):
                    report.err(
                        "LG-019",
                        f"{gp.name}:{getattr(node, 'lineno', 1)}",
                        "mismatch counter checks `status == 'OK' and not parity_ok` (always 0 because status becomes CHECKSUM_MISMATCH)",
                    )
        except SyntaxError:
            pass
        # Also scan embedded JS/HTML string lines (Python `==` is handled by AST above).
        lines = txt.splitlines()
        for idx, line in enumerate(lines, 1):
            if re.search(r'status["\']?\]?\s*===\s*["\']OK["\']', line) and "parity_ok" in "\n".join(lines[idx - 1:idx + 4]):
                report.err(
                    "LG-019",
                    f"{gp.name}:{idx}",
                    "mismatch counter checks `status === 'OK'` with `parity_ok` (always 0 because status becomes CHECKSUM_MISMATCH)",
                )
            if re.search(r'"arm64 FMA"', line) and ("OCaml" in line or "darwin" in line):
                report.err(
                    "LG-019",
                    f"{gp.name}:{idx}",
                    "hardcoded OS/toolchain FMA checksum bypass hides real drift",
                )
            if "expected_checksum is None" in line and "trust" in line.lower():
                report.err("LG-019", f"{gp.name}:{idx}", "first-target checksum fallback forbidden")
