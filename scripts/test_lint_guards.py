#!/usr/bin/env python3
"""Unit tests for scripts/lint_guards.py.

Verifies every guard rule LG-001..LG-019 catches deliberately injected bugs
(100% recall on test fixtures) and emits zero false positives on clean code
and on the live repository baseline.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import tempfile
import unittest

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import lint_guards as lg  # noqa: E402


def _write(root: pathlib.Path, rel: str, content: str) -> pathlib.Path:
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8", newline="\n")
    return p


def _rules_with(report: lg.GuardReport, rule: str, severity: str = "ERROR"):
    return [f for f in report.findings if f.rule == rule and f.severity == severity]


class TestLintGuards(unittest.TestCase):
    def test_lg001_arch_budget_cycle_upper_and_fanout(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, ".arch-budget.json", json.dumps({
                "version": 1, "disabled": False,
                "limits": {"scc_count": 0, "max_scc_size": 0, "upper_triangle_edges": 0, "max_module_fan_out": 2},
            }))
            # Clean graph (composition layer cli may import >2 layers without tripping fan-out).
            _write(r, "compiler/support/a.keel", "pub fn a() -> Int = 1\n")
            _write(r, "compiler/syntax/b.keel", "import module support.a\n")
            _write(r, "compiler/pkg/c.keel", "import module support.a\nimport module syntax.b\n")
            _write(r, "compiler/cli/d.keel", "import module support.a\nimport module syntax.b\nimport module pkg.c\n")
            rep = lg.GuardReport()
            lg.check_arch_budget(r, rep)
            self.assertEqual(rep.errors, [])

            # Inject intra-layer cycle + upper-triangle edge + non-composition fan-out >2.
            _write(r, "compiler/support/a.keel", "import module support.a2\nimport module syntax.b\n")
            _write(r, "compiler/support/a2.keel", "import module support.a\n")
            _write(r, "compiler/ir/e.keel", "import module support.a\nimport module syntax.b\nimport module pkg.c\n")
            rep2 = lg.GuardReport()
            lg.check_arch_budget(r, rep2)
            msgs = " | ".join(f.message for f in _rules_with(rep2, "LG-001"))
            self.assertIn("scc_count=", msgs)
            self.assertIn("upper_triangle_edges=", msgs)
            self.assertIn("cross-layer fan-out=3 > 2", msgs)

    def test_lg002_inv003_soft_and_hard(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "compiler/llvm/ok.keel", "x\n" * 100)
            _write(r, "compiler/llvm/warn.keel", "x\n" * 2300)
            _write(r, "compiler/llvm/bad.keel", "x\n" * 2501)
            rep = lg.GuardReport()
            lg.check_inv003_and_monoliths(r, rep)
            self.assertEqual(len(_rules_with(rep, "LG-002", "WARN")), 1)
            self.assertEqual(len(_rules_with(rep, "LG-002", "ERROR")), 1)

    def test_lg003_c11_msvc_portability(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            # Positive fixture: guarded GNU ext, guarded POSIX header, <fcntl.h> under _WIN32, winsock before internal hdr.
            _write(r, "runtime/native/keel_good.c", (
                "#ifdef _WIN32\n#include <winsock2.h>\n#endif\n"
                '#include "keel_rt_internal.h"\n'
                "#ifdef _WIN32\n#include <fcntl.h>\n#endif\n"
                "#ifndef _WIN32\n#include <unistd.h>\n#endif\n"
                "#if defined(__GNUC__) || defined(__clang__)\n"
                "int f(int x) { return __builtin_expect(x, 1); }\n"
                "#else\nint f(int x) { return x; }\n#endif\n"
            ))
            rep = lg.GuardReport()
            lg.check_c11_msvc_portability(r, rep)
            self.assertEqual(rep.errors, [])

            # Negative fixture: stdlib before internal hdr, unguarded POSIX hdr, unguarded __builtin_expect, stmt expr.
            _write(r, "runtime/native/keel_bad.c", (
                "#include <errno.h>\n"
                '#include "keel_rt_internal.h"\n'
                "#include <unistd.h>\n"
                "int g(int x) { return __builtin_expect(x, 0); }\n"
                "int h(void) { return ({ int y = 1; y; }); }\n"
            ))
            rep2 = lg.GuardReport()
            lg.check_c11_msvc_portability(r, rep2)
            errs = _rules_with(rep2, "LG-003")
            self.assertEqual(len(errs), 4)

    def test_lg004_gc_ptr_sub(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_ok.c", "size_t avail = nlim > ncur ? (size_t)(nlim - ncur) : 0;\n")
            _write(r, "runtime/native/keel_bad.c", "size_t avail = (size_t)(rt->nursery_limit - rt->nursery_cur);\n")
            rep = lg.GuardReport()
            lg.check_gc_ptr_sub(r, rep)
            errs = _rules_with(rep, "LG-004")
            self.assertEqual(len(errs), 1)
            self.assertIn("keel_bad.c", errs[0].location)

    def test_lg005_safe_strto_and_atoi(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_ok.c", (
                "static int parse_ok(const char *s) {\n"
                "  if (s[0] < '0' || s[0] > '9') return -1;\n"
                "  errno = 0;\n"
                "  unsigned long long v = strtoull(s, &end, 10);\n"
                "  if (errno != 0 || *end != '\\0') return -1;\n"
                "  return (int)v;\n}\n"
            ))
            _write(r, "runtime/native/keel_bad.c", (
                "static int parse_bad(const char *s) {\n"
                "  int a = atoi(s);\n"
                "  unsigned long long v = strtoull(s, &end, 10);\n"
                "  return a + (int)v;\n}\n"
            ))
            rep = lg.GuardReport()
            lg.check_safe_strto_and_atoi(r, rep)
            self.assertEqual([f for f in _rules_with(rep, "LG-005") if "keel_ok.c" in f.location], [])
            self.assertEqual(len([f for f in _rules_with(rep, "LG-005") if "keel_bad.c" in f.location]), 2)

    def test_lg006_wait_and_local_static(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_ok.c", (
                "void ok(void) {\n"
                "  static uint32_t cached = 0;\n"
                "  uint32_t c = par_atomic_load_u32(&cached);\n"
                "  if (WaitForSingleObject(h, INFINITE) == WAIT_OBJECT_0) return;\n"
                "  (void)c;\n}\n"
            ))
            _write(r, "runtime/native/keel_bad.c", (
                "void bad(void) {\n"
                "  static int unsync = 0;\n"
                "  WaitForSingleObject(h, INFINITE);\n"
                "  unsync++;\n}\n"
            ))
            rep = lg.GuardReport()
            lg.check_wait_and_local_static(r, rep)
            self.assertEqual(len([f for f in _rules_with(rep, "LG-006") if "keel_bad.c" in f.location]), 2)

    def test_lg007_thread_boundary(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_sched.c", "int x = pthread_create(&t, 0, f, 0);\n")
            _write(r, "runtime/native/keel_par.c", "int x = pthread_create(&t, 0, f, 0);\n")
            _write(r, "runtime/native/keel_host_win.c", "HANDLE h = CreateThread(0, 0, f, 0, 0, 0);\n")
            _write(r, "runtime/native/keel_reactor.c", "int x = pthread_create(&t, 0, f, 0);\n")
            rep = lg.GuardReport()
            lg.check_runtime_thread_boundary(r, rep)
            errs = _rules_with(rep, "LG-007")
            self.assertEqual(len(errs), 1)
            self.assertIn("keel_reactor.c", errs[0].location)

    def test_lg008_gc_core_bypass(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_gc_core.c", "void *p = malloc(16);\n")
            _write(r, "runtime/native/keel_ops.c", "if (o->flags & KEEL_GC_OLD) return;\n")
            _write(r, "runtime/native/keel_gc.c", "rt->remset[0] = o;\no->flags |= KEEL_GC_MARKED;\n")
            _write(r, "runtime/native/keel_sched.c", "free(sc->rt.remset);\n")
            rep = lg.GuardReport()
            lg.check_gc_core_bypass(r, rep)
            errs = _rules_with(rep, "LG-008")
            self.assertEqual(len(errs), 4)

    def test_lg009_snapshot_manifest_bidirectional(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            data = b"int x = 1;\n"
            _write(r, "runtime/native/keel_a.c", data.decode())
            _write(r, "bootstrap/seeds/runtime_snapshot/keel_a.c", data.decode())
            prov = json.dumps({"abi_version": 2, "runtime_snapshot_files": ["keel_a.c"]}).encode()
            _write(r, "bootstrap/seeds/provenance.json", prov.decode())
            man = (
                f"{hashlib.sha256(prov).hexdigest()}  provenance.json\n"
                f"{hashlib.sha256(data).hexdigest()}  runtime_snapshot/keel_a.c\n"
            )
            _write(r, "bootstrap/seeds/MANIFEST.sha256", man)
            rep = lg.GuardReport()
            lg.check_snapshot_manifest_sync(r, rep)
            self.assertEqual(rep.errors, [])

            # Delete live file (one-directional drift bug M2).
            (r / "runtime/native/keel_a.c").unlink()
            rep2 = lg.GuardReport()
            lg.check_snapshot_manifest_sync(r, rep2)
            self.assertGreaterEqual(len(_rules_with(rep2, "LG-009")), 1)

    def test_lg011_bool_param_mismatch(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "compiler/llvm/emit.keel", (
                "pub fn emit_f(x: Int, use_tbaa: Bool, opt_reuse: Bool) -> Int = x\n"
                "pub fn good(a: Int, use_tbaa: Bool, opt_reuse: Bool) -> Int = emit_f(a, use_tbaa, opt_reuse)\n"
                "pub fn bad(a: Int, opt_reuse: Bool, use_tbaa: Bool) -> Int = emit_f(a, opt_reuse, use_tbaa)\n"
            ))
            rep = lg.GuardReport()
            lg.check_compiler_bool_param_mismatch(r, rep)
            errs = _rules_with(rep, "LG-011")
            self.assertEqual(len(errs), 2)

    def test_lg012_llvm_ir_safety(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            # Positive: multi-line string literal with ptr align ${ptr_align} then i64 align 8 must NOT FP.
            _write(r, "compiler/llvm/ok.keel", (
                'let s = "load ptr, ptr %p, align ${ptr_align}\\n  load i64, ptr %q, align 8"\n'
                'let g = "getelementptr inbounds %T, ptr %p, i64 1"\n'
            ))
            rep = lg.GuardReport()
            lg.check_llvm_ir_safety(r, rep)
            self.assertEqual(rep.errors, [])

            # Negative: missing inbounds, ptr align 8, lg.pass -> %ubb_, noreturn on @keel_rt_.
            _write(r, "compiler/llvm/bad.keel", (
                'let a = "getelementptr %T, ptr %p, i64 1"\n'
                'let b = "store ptr %v, ptr %p, align 8"\n'
                'let c = "br i1 %lg.pass, label %lg.head.L1, label %ubb_L1"\n'
                'let d = "declare i32 @keel_rt_panic(ptr) noreturn"\n'
            ))
            rep2 = lg.GuardReport()
            lg.check_llvm_ir_safety(r, rep2)
            self.assertEqual(len(_rules_with(rep2, "LG-012")), 4)

    def test_lg013_014_compiler_guards(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "compiler/build/new.keel", 'let x = "powershell.exe"\nlet y = par.map(xs, i => i)\n')
            rep = lg.GuardReport()
            lg.check_compiler_powershell_ratchet(r, rep)
            lg.check_compiler_par_map_guard(r, rep)
            self.assertEqual(len(_rules_with(rep, "LG-013")), 1)
            self.assertEqual(len(_rules_with(rep, "LG-014")), 1)

    def test_lg015_wasm_host_anti_patterns(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/keel_wasm_host.mjs", (
                'import { KeelPanicError } from "./wasm_host/abi.mjs";\n'
                "export { KeelPanicError };\n"
                "setTimeout(fn, Math.min(ms, 2147483647));\n"
            ))
            _write(r, "runtime/wasm_host/abi.mjs", (
                "class KeelPanicError extends Error {}\n"
                "export { KeelPanicError };\n"
            ))
            rep = lg.GuardReport()
            lg.check_wasm_host_anti_patterns(r, rep)
            self.assertEqual(rep.errors, [])

            _write(r, "runtime/keel_wasm_host.mjs", (
                "class CancelToken extends Error {}\n"
                "const a = sargs.map(x => x);\n"
            ))
            _write(r, "runtime/wasm_host/abi.mjs", (
                "export class InternalPanic extends Error {}\n"
            ))
            _write(r, "runtime/wasm_host/jit_vm.mjs", (
                "const b = params.map(x => x);\n"
                "setTimeout(fn, 3000000000);\n"
            ))
            rep2 = lg.GuardReport()
            lg.check_wasm_host_anti_patterns(r, rep2)
            self.assertEqual(len(_rules_with(rep2, "LG-015")), 5)

    def test_lg016_jvm_clr_msbuild_tmpdll(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/jvm/KeelRt.java", (
                "class KTable {\n"
                "  void ok() { ordered.remove(ordered.size() - 1); }\n"
                "  void del1() { ordered.remove(i); }\n"
                "}\n"
            ))
            _write(r, "runtime/jvm/KeelColOps.java", (
                "final class KeelColOps {\n"
                "  void del2() { items.remove(j); }\n"
                "}\n"
            ))
            _write(r, "runtime/clr/KeelTable.cs", (
                "public sealed class Table\n"
                "{\n"
                "  void Ok() { items.RemoveAt(items.Count - 1); }\n"
                "  void Bad() { items.RemoveAt(idx); }\n"
                "}\n"
            ))
            _write(r, ".github/workflows/ci.yml", 'MSBuildSDKsPath: ""\n')
            _write(r, "compiler/clr/x.keel", 'let cmd = "/out:KeelClrRt.tmp.dll"\n')
            rep = lg.GuardReport()
            lg.check_jvm_clr_anti_patterns(r, rep)
            self.assertEqual(len(_rules_with(rep, "LG-016")), 5)

    def test_lg017_ci_and_release_hygiene(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, ".github/workflows/ci.yml", (
                "jobs:\n"
                "  asan-only-ok:\n"
                "    steps:\n"
                "      - run: python3 scripts/test_self_hosted.py --only native_c_runtime_asan\n"
                "  smoke-win-ok:\n"
                "    steps:\n"
                "      - run: python scripts/test_self_hosted.py --keel k --no-bootstrap --only native_c_runtime_abi_gc,runtime_dir_precedence,package_manifest_sync\n"
                "  only-node-missing:\n"
                "    steps:\n"
                "      - run: python3 scripts/test_self_hosted.py --keel k --only five_way_differential_parity\n"
                "  bootstrap-linux-x64:\n"
                "    steps:\n"
                "      - uses: actions/setup-java@v4\n"
                "      - run: apt install dotnet-sdk-10.0\n"
                "      - run: python3 scripts/test_self_hosted.py --keel k\n"
            ))
            _write(r, ".github/workflows/release.yml", "jobs:\n  build:\n    steps:\n      - run: echo pkg\n")
            _write(r, "proofs/Makefile", "verify:\n\tpython3 check.py --jobs 4\n")
            _write(r, "scripts/test_self_hosted.py", "def _new_check():\n  if not node:\n    return 0\n")
            _write(r, ".gitattributes", "compiler/**/*.keel text eol=lf\n")
            rep = lg.GuardReport()
            lg.check_ci_and_release_hygiene(r, rep)
            errs = _rules_with(rep, "LG-017")
            locs = {e.location for e in errs}
            self.assertNotIn(".github/workflows/ci.yml:asan-only-ok", locs)
            self.assertNotIn(".github/workflows/ci.yml:smoke-win-ok", locs)
            self.assertIn(".github/workflows/ci.yml:only-node-missing", locs)
            self.assertIn(".github/workflows/ci.yml:bootstrap-linux-x64", locs)
            self.assertIn(".github/workflows/release.yml", locs)
            self.assertGreaterEqual(len(errs), 9)

    def test_lg018_python_subprocess_safety(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "scripts/new_helper.py", (
                "import subprocess\n"
                "subprocess.run(['echo', 'hi'], text=True)\n"
            ))
            rep = lg.GuardReport()
            lg.check_python_subprocess_safety(r, rep)
            self.assertEqual(len(_rules_with(rep, "LG-018")), 2)

    def test_lg019_benchmarks_lint(self):
        with tempfile.TemporaryDirectory() as td:
            b = pathlib.Path(td)
            _write(b, "run_bench.py", 'cmd = [oc, "-c", "-ccopt", "-O3", "ocaml_ext.c"]\n')
            _write(b, "generate_report.py", (
                'mismatches = sum(1 for r in rows if (r["status"] == "OK") and not r["parity_ok"])\n'
                'if "OCaml" in name: label = "arm64 FMA"\n'
            ))
            rep = lg.GuardReport()
            lg.check_benchmarks(b, rep)
            self.assertEqual(len(_rules_with(rep, "LG-019")), 3)

    def test_astra_round1_regressions(self):
        # 1. C token merging via block comment, line splicing, stmt expr spacing, #elif/#else, conditional internal hdr.
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_r1.c", (
                "#if defined(OPT)\n#include \"keel_rt_internal.h\"\n#endif\n"
                "#include <stdio.h>\n"
                "#if !defined(_WIN32)\n#elif defined(ALT)\n#else\n#include <unistd.h>\n#endif\n"
                "int f(int x) { return/**/__builtin_abs(x); }\n"
                "int g(void) { return ( { 1; } ); }\n"
                "int h(int x) { return __built\\\nin_trap(); }\n"
            ))
            rep = lg.GuardReport()
            lg.check_c11_msvc_portability(r, rep)
            self.assertGreaterEqual(len(_rules_with(rep, "LG-003")), 5)

        # 2. Preprocessor evaluator unit checks
        self.assertFalse(lg._pp_implies_gnu(["!defined(__GNUC__)"]))
        self.assertFalse(lg._pp_implies_gnu(["defined(__clang__) || defined(_MSC_VER)"]))
        self.assertFalse(lg._pp_excludes_win32(["!defined(_WIN32) || defined(FEATURE)"]))
        self.assertFalse(lg._pp_excludes_win32(["!defined(__linux__)"]))
        self.assertTrue(lg._pp_excludes_win32(["!(defined _WIN32)"]))

        # 3. Interpolation-aware Keel lexer (no RecursionError, nested quote preserved, escaped newline line count).
        deep = '"${' * 300 + '0' + '}"' * 300
        rep_lex = lg.GuardReport()
        lg._lex_keel_imports_and_strings(deep, report=rep_lex)
        self.assertEqual(len(_rules_with(rep_lex, "LG-001")), 1)
        lits = lg._extract_keel_string_literals('"${f("Panic")}"\n"a\\\nb"\n"target"')
        self.assertTrue(any(s == "Panic" for _, s in lits))
        self.assertTrue(any(ln == 4 and s == "target" for ln, s in lits))

        # 4. Malformed / string-disabled .arch-budget.json & duplicate module key.
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, ".arch-budget.json", '{"disabled": "false", "limits": {"scc_count": 0}}')
            _write(r, "compiler/support/a.keel", "pub fn a() -> Int = 1\n")
            rep_b = lg.GuardReport()
            lg.check_arch_budget(r, rep_b)
            self.assertEqual(len(_rules_with(rep_b, "LG-001")), 1)
            (r / ".arch-budget.json").write_bytes(b'{"lim\xffits": {}}')
            rep_b2 = lg.GuardReport()
            lg.check_arch_budget(r, rep_b2)
            self.assertEqual(len(_rules_with(rep_b2, "LG-001")), 1)

        # 5. LG-005 digit bound & ordering, LG-006 statement wait & bound static, LG-008 &= / ^=, LG-017 --jobs 10 & is None, LG-018 timeout=None.
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_r5.c", (
                "int parse_bad(const char *s) {\n"
                "  if (s[0] > 90) return -1;\n"
                "  int a = ((atoi))(s);\n"
                "  long v = (strtol)(s, 0, 10);\n"
                "  errno = 0;\n"
                "  if (errno == ERANGE) return -1;\n"
                "  return a + (int)v;\n}\n"
                "void w(HANDLE h) { DWORD t = 1; WaitForSingleObject(h, t); if (t) WaitForSingleObject(h, t); else (void)WaitForSingleObject(h, t); for (int i = 0; i < 2; ++i) WaitForSingleObject(h, t); if (t) t = (DWORD)WaitForSingleObject(h, t); }\n"
                "void st(void) { static int c = 0; c++; atomic_fetch_add(&other, 1); }\n"
            ))
            _write(r, "runtime/native/keel_gc.c", (
                "void g(KeelObjHdr *o, KeelRt *rt, int i) {\n"
                "  o->flags &= ~KEEL_GC_MARKED;\n"
                "  (rt->remset[i]) = 0;\n}\n"
            ))
            _write(r, "runtime/native/keel_hdr.h", "static inline int sp(pthread_t *t) { return pthread_create(t,0,0,0); }\n")
            _write(r, "proofs/Makefile", "x:\n\tpython3 a.py --jobs 10\n")
            _write(r, "scripts/test_self_hosted.py", "def f():\n  if node is None:\n    return 0\n")
            _write(r, "scripts/h.py", "import subprocess\nsubprocess.run(c, timeout=None, text=True, encoding=None)\n")
            rep_m = lg.GuardReport()
            lg.check_safe_strto_and_atoi(r, rep_m)
            lg.check_wait_and_local_static(r, rep_m)
            lg.check_gc_core_bypass(r, rep_m)
            lg.check_runtime_thread_boundary(r, rep_m)
            lg.check_ci_and_release_hygiene(r, rep_m)
            lg.check_python_subprocess_safety(r, rep_m)
            self.assertGreaterEqual(len(_rules_with(rep_m, "LG-005")), 2)
            self.assertEqual(len(_rules_with(rep_m, "LG-006")), 5)
            self.assertGreaterEqual(len(_rules_with(rep_m, "LG-008")), 2)
            self.assertGreaterEqual(len(_rules_with(rep_m, "LG-007")), 1)
            self.assertGreaterEqual(len(_rules_with(rep_m, "LG-017")), 2)
            self.assertGreaterEqual(len(_rules_with(rep_m, "LG-018")), 2)

    def test_tightened_wave7_baselines(self):
        self.assertEqual(len(lg.BASELINES["unsafe_strto_fingerprints"]), 0)
        self.assertEqual(len(lg.BASELINES["unchecked_wait_fingerprints"]), 0)
        self.assertEqual(len(lg.BASELINES["bool_param_mismatch_fingerprints"]), 0)
        self.assertEqual(len(lg.BASELINES["wasm_error_classes"]), 0)
        self.assertEqual(len(lg.BASELINES["jvm_ktable_remove_fingerprints"]), 0)
        self.assertEqual(lg.BASELINES["ci_missing_jvm_require_jobs"], frozenset())
        self.assertEqual(len(lg.BASELINES["silent_skip_fingerprints"]), 0)
        self.assertFalse(lg.BASELINES["release_missing_corpus_verify"])
        self.assertEqual(len(lg.BASELINES["subprocess_no_timeout_fingerprints"]), 0)
        self.assertEqual(len(lg.BASELINES["subprocess_no_encoding_fingerprints"]), 0)

    def test_lg020_concurrency_runtime_invariants(self):
        with tempfile.TemporaryDirectory() as td:
            r = pathlib.Path(td)
            _write(r, "runtime/native/keel_rt_internal.h", (
                "static inline int64_t keel_atomic_load_i64(const int64_t *p) {\n#error x\n}\n"
                "static inline void keel_atomic_store_i64(int64_t *p, int64_t v) {\n#error x\n}\n"
                "static inline int keel_atomic_cas_i64(int64_t *p, int64_t *e, int64_t d) {\n#error x\n}\n"
                "static inline uint64_t keel_atomic_load_u64(const uint64_t *p) {\n#error x\n}\n"
                "static inline void keel_atomic_store_u64(uint64_t *p, uint64_t v) {\n#error x\n}\n"
                "static inline uint64_t keel_atomic_fetch_add_u64(uint64_t *p, uint64_t d) {\n#error x\n}\n"
                "static inline bool keel_atomic_cas_u64(uint64_t *p, uint64_t *e, uint64_t d) {\n#error x\n}\n"
                "static inline uintptr_t keel_atomic_load_ptr(const uintptr_t *p) {\n#error x\n}\n"
                "static inline void keel_atomic_store_ptr(uintptr_t *p, uintptr_t v) {\n#error x\n}\n"
            ))
            _write(r, "compiler/ir/ir_validate_types.keel", (
                "pub fn concrete_data(c: Env, t: ir.IrTy) -> Bool / Mut =\n"
                "  r.vars(t).len == 0 && structural_mode(c, .DataReq, false, t, [])\n"
            ))
            _write(r, "runtime/native/keel_ops.c", (
                "void ok(KeelRt *rt) {\n"
                "  KeelObjAtomic *a = (KeelObjAtomic *)keel_gc_alloc_old(rt, KEEL_OBJ_ATOMIC, sizeof(*a));\n"
                "  int64_t x = keel_atomic_load_i64(&a->payload);\n"
                "  keel_atomic_store_i64(&a->payload, x);\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_sched.c", (
                "void s(KeelObjMutex *m, KeelRt *rt, size_t cap) {\n"
                "  keel_atomic_store_ptr(&m->owner_rt, (uintptr_t)rt);\n"
                "  size_t i = (1 + 2) % cap;\n"
                "  (void)i;\n"
                "}\n"
                "static int32_t step_cont_async_scope(KeelRt *rt, KeelFrame *f) {\n"
                "  return scope_child_unjoined_failure(rt, f) ? 1 : 0;\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_reactor.c", (
                "static void win_sleep_hires_ms(uint32_t ms);\n"
                "void reactor_ok(KeelReactor *r, size_t slots) {\n"
                "  void *buf = realloc(NULL, slots * 8);\n"
                "  (void)r; (void)buf;\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_par.c", (
                "static void par_cleanup_stack_frame(KeelRt *wrt, KeelObjTask *t, KeelFrame *sf) {\n"
                "  KeelFrame *pushed = t->top_frame;\n"
                "  keel_mutex_unlock_abandoned(0);\n"
                "  t->top_frame = pushed->parent;\n"
                "  keel_frame_free_guards(sf);\n"
                "}\n"
            ))
            rep_ok = lg.GuardReport()
            lg.check_concurrency_runtime_invariants(r, rep_ok)
            self.assertEqual(rep_ok.errors, [])

            # Inject all regression classes (non-atomic fallbacks, missing r.vars, atomic/mutex/channel/par/reactor/scope).
            _write(r, "runtime/native/keel_rt_internal.h", (
                "static inline int64_t keel_atomic_load_i64(const int64_t *p) { return *p; }\n"
                "static inline void keel_atomic_store_i64(int64_t *p, int64_t v) { *p = v; }\n"
                "static inline int keel_atomic_cas_i64(int64_t *p, int64_t *e, int64_t d) { (void)p;(void)e;(void)d;return 0; }\n"
                "static inline uint64_t keel_atomic_load_u64(const uint64_t *p) { return *p; }\n"
                "static inline void keel_atomic_store_u64(uint64_t *p, uint64_t v) { *p = v; }\n"
                "static inline uint64_t keel_atomic_fetch_add_u64(uint64_t *p, uint64_t d) { return *p += d; }\n"
                "static inline bool keel_atomic_cas_u64(uint64_t *p, uint64_t *e, uint64_t d) { (void)p;(void)e;(void)d;return false; }\n"
                "static inline uintptr_t keel_atomic_load_ptr(const uintptr_t *p) { return *p; }\n"
                "static inline void keel_atomic_store_ptr(uintptr_t *p, uintptr_t v) { *p = v; }\n"
            ))
            _write(r, "compiler/ir/ir_validate_types.keel", (
                "pub fn concrete_data(c: Env, t: ir.IrTy) -> Bool / Mut =\n"
                "  structural_mode(c, .DataReq, false, t, [])\n"
            ))
            _write(r, "runtime/native/keel_ops.c", (
                "void bad(KeelRt *rt) {\n"
                "  KeelObjAtomic *a = (KeelObjAtomic *)keel_gc_alloc_young(rt, KEEL_OBJ_ATOMIC, sizeof(*a));\n"
                "  a->payload = 1;\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_sched.c", (
                "void s(KeelObjMutex *m, KeelRt *rt, size_t cap) {\n"
                "  m->owner_id = rt->worker_id + 1u;\n"
                "  size_t i = (1 + 2) & (cap - 1);\n"
                "  (void)i;\n"
                "}\n"
                "static int32_t step_cont_async_scope(KeelRt *rt, KeelFrame *f) {\n"
                "  KeelObjTask *t = NULL;\n"
                "  return (*t).outcome_failure ? 1 : 0;\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_reactor.c", (
                "void bad_reactor(KeelReactor *r) {\n"
                "  void *old = r->slots;\n"
                "  r->slots = realloc(old, 1024);\n"
                "  (win_sleep_hires_ms)(5);\n"
                "}\n"
            ))
            _write(r, "runtime/native/keel_par.c", (
                "static void par_cleanup_stack_frame(KeelRt *wrt, KeelObjTask *t, KeelFrame *sf) {\n"
                "  (void)wrt; (void)t; (void)sf;\n"
                "}\n"
                "static void other(KeelObjTask *t) {\n"
                "  KeelFrame *pushed = t->top_frame;\n"
                "  t->top_frame = pushed->parent;\n"
                "}\n"
            ))
            rep_bad = lg.GuardReport()
            lg.check_concurrency_runtime_invariants(r, rep_bad)
            errs = _rules_with(rep_bad, "LG-020")
            self.assertEqual(len(errs), 20)

    def test_live_repo_zero_errors(self):
        report = lg.run_all_guards(REPO_ROOT)
        self.assertGreater(report.checks, 200)
        self.assertEqual(report.errors, [], f"unexpected errors on live repo:\n{report.errors}")


if __name__ == "__main__":
    unittest.main()
