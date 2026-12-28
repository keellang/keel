#!/usr/bin/env python3
"""Unit tests for Phase 2 bootstrap IR sharding and CI Stage 2 artifact verification."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]


def _load(name: str, rel: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


BOOT = _load("keel_boot_p2_test", "bootstrap/bootstrap.py")
FETCH = _load("keel_fetch_s2_test", "scripts/fetch_ci_stage2.py")


SAMPLE_IR = rb"""; Keel Core test IR
target triple = "x86_64-pc-windows-msvc"
%KeelVal = type { i64, i64 }
%KeelModule = type { i32, ptr }

declare i32 @keel_rt_main(ptr)

@.str.0 = private unnamed_addr constant [6 x i8] c"hi {]\00", align 1
@.tbl.0 = private unnamed_addr constant [2 x ptr] [
  ptr @.str.0,
  ptr @keel_fn_2
], align 8
@keel_mod = internal constant %KeelModule {
  i32 1,
  ptr @.tbl.0
}, align 8

define internal fastcc i64 @keel_fast_leaf(i64 %x) nounwind alwaysinline {
entry:
  %r = add i64 %x, 1
  ret i64 %r
}

define internal fastcc i64 @keel_fast_mid(i64 %x) nounwind alwaysinline {
entry:
  %p = ptrtoint ptr @.str.0 to i64
  %y = call fastcc i64 @keel_fast_leaf(i64 %x)
  %z = add i64 %y, %p
  ret i64 %z
}

define internal fastcc i64 @keel_fn_1(i64 %a) {
entry:
  %b = call fastcc i64 @keel_fast_mid(i64 %a)
  %c = call fastcc i64 @keel_fn_2(i64 %b)
  ret i64 %c
}

define internal fastcc i64 @keel_fn_2(i64 %a) {
entry:
  ret i64 %a
}

define i32 @main(i32 %argc, ptr %argv) {
entry:
  %m = ptrtoint ptr @keel_mod to i64
  %r = call fastcc i64 @keel_fn_1(i64 %m)
  %t = trunc i64 %r to i32
  ret i32 %t
}

!0 = !{!"Keel TBAA"}
"""


class TestBootstrapShard(unittest.TestCase):
    def test_shards_multiline_globals_and_transitive_fast_helpers(self):
        with tempfile.TemporaryDirectory() as td:
            ir = Path(td) / "prog.ll"
            ir.write_bytes(SAMPLE_IR)
            out = Path(td) / "shards"
            shards = BOOT.shard_ir_file(ir, out, 3)
            self.assertEqual(len(shards), 4)  # globals + 3 fn shards
            glob_txt = shards[0].read_bytes()
            self.assertIn(b"@.str.0 = dso_local unnamed_addr constant", glob_txt)
            self.assertIn(b"@.tbl.0 = dso_local unnamed_addr constant", glob_txt)
            self.assertIn(b"@keel_mod = dso_local constant", glob_txt)
            self.assertIn(b"declare fastcc i64 @keel_fn_2(i64 %a)", glob_txt)
            # Find shard containing keel_fn_1; it must include both transitive keel_fast helpers.
            fn1_shards = [p for p in shards[1:] if b"define dso_local fastcc i64 @keel_fn_1(" in p.read_bytes()]
            self.assertEqual(len(fn1_shards), 1)
            s1 = fn1_shards[0].read_bytes()
            self.assertIn(b"define internal fastcc i64 @keel_fast_mid(", s1)
            self.assertIn(b"define internal fastcc i64 @keel_fast_leaf(", s1)
            self.assertIn(b"@.str.0 = external constant i8", s1)
            self.assertIn(b'!0 = !{!"Keel TBAA"}', s1)

    def test_linux_uses_hidden_visibility(self):
        linux_ir = SAMPLE_IR.replace(b"x86_64-pc-windows-msvc", b"x86_64-unknown-linux-gnu")
        with tempfile.TemporaryDirectory() as td:
            ir = Path(td) / "prog.ll"
            ir.write_bytes(linux_ir)
            shards = BOOT.shard_ir_file(ir, Path(td) / "s", 2)
            self.assertIn(b"dso_local hidden unnamed_addr constant", shards[0].read_bytes())
            all_fn = b"".join(p.read_bytes() for p in shards[1:])
            self.assertIn(b"define dso_local hidden fastcc i64 @keel_fn_1(", all_fn)
            self.assertIn(b"define i32 @main(", all_fn)

    def test_rejects_quoted_symbol(self):
        bad = SAMPLE_IR + b'@\"bad\" = private unnamed_addr constant i8 0\n'
        with tempfile.TemporaryDirectory() as td:
            ir = Path(td) / "bad.ll"
            ir.write_bytes(bad)
            with self.assertRaisesRegex(ValueError, "quoted LLVM symbol"):
                BOOT.shard_ir_file(ir, Path(td) / "s", 2)

    def test_rejects_global_referencing_internal_alwaysinline(self):
        bad = SAMPLE_IR.replace(b"ptr @keel_fn_2", b"ptr @keel_fast_leaf")
        with tempfile.TemporaryDirectory() as td:
            ir = Path(td) / "bad.ll"
            ir.write_bytes(bad)
            with self.assertRaisesRegex(ValueError, "alwaysinline"):
                BOOT.shard_ir_file(ir, Path(td) / "s", 2)


class TestFetchCiStage2(unittest.TestCase):
    def test_select_ci_runs_and_bootstrap_step_gate(self):
        sha = "a" * 40
        runs = [
            {"id": 10, "path": ".github/workflows/other.yml", "head_sha": sha, "event": "pull_request",
             "repository": {"full_name": "keellang/keel"}, "conclusion": "success"},
            {"id": 11, "path": ".github/workflows/ci.yml", "head_sha": sha, "event": "pull_request",
             "repository": {"full_name": "evil/fork"}, "conclusion": "success"},
            {"id": 12, "path": ".github/workflows/ci.yml", "head_sha": sha, "event": "pull_request",
             "repository": {"full_name": "keellang/keel"}, "conclusion": None},
            {"id": 13, "path": ".github/workflows/ci.yml", "head_sha": sha, "event": "pull_request",
             "repository": {"full_name": "keellang/keel"}, "conclusion": "failure"},
        ]
        selected = FETCH.select_ci_runs(runs, "keellang/keel", sha)
        self.assertEqual([r["id"] for r in selected], [12])
        good_jobs = [{"name": "bootstrap-linux-x64", "steps": [
            {"name": "Clean-machine zero-OCaml bootstrap", "status": "completed", "conclusion": "success"},
        ]}]
        bad_jobs = [{"name": "bootstrap-linux-x64", "steps": [
            {"name": "Clean-machine zero-OCaml bootstrap", "status": "completed", "conclusion": "failure"},
        ]}]
        self.assertTrue(FETCH.bootstrap_step_succeeded(good_jobs))
        self.assertFalse(FETCH.bootstrap_step_succeeded(bad_jobs))

    def test_select_artifact_checks_exact_run_sha_and_expiry(self):
        sha = "a" * 40
        tree = "b" * 40
        name = f"stage2-linux-x64-{tree}"
        arts = [
            {"id": 1, "name": name, "expired": True, "workflow_run": {"id": 99, "head_sha": sha}},
            {"id": 2, "name": name, "expired": False, "workflow_run": {"id": 88, "head_sha": sha}},
            {"id": 3, "name": name, "expired": False, "workflow_run": {"id": 99, "head_sha": "c" * 40}},
            {"id": 4, "name": name, "expired": False, "workflow_run": {"id": 99, "head_sha": sha}},
        ]
        chosen = FETCH.select_artifact(arts, name, 99, sha)
        self.assertIsNotNone(chosen)
        self.assertEqual(chosen["id"], 4)
        self.assertIsNone(FETCH.select_artifact(arts[:3], name, 99, sha))

    def test_safe_extract_rejects_unexpected_member_and_traversal(self):
        with tempfile.TemporaryDirectory() as td:
            zp = Path(td) / "bad.zip"
            with zipfile.ZipFile(zp, "w") as zf:
                zf.writestr("../evil", b"x")
            with self.assertRaisesRegex(ValueError, "unexpected archive member"):
                FETCH.safe_extract_zip(zp, Path(td) / "out")

    def test_safe_extract_rejects_encrypted_member(self):
        with tempfile.TemporaryDirectory() as td:
            zp = Path(td) / "enc.zip"
            with zipfile.ZipFile(zp, "w") as zf:
                zf.writestr("keel", b"abc")
                zf.writestr("stage2-meta.json", b"{}")
            raw = bytearray(zp.read_bytes())
            # Flip general purpose bit 0 (encrypted) in both local header and central directory.
            lfh = raw.index(b"PK\x03\x04")
            cdh = raw.index(b"PK\x01\x02")
            raw[lfh + 6] |= 0x1
            raw[cdh + 8] |= 0x1
            zp.write_bytes(bytes(raw))
            with self.assertRaisesRegex(ValueError, "encrypted"):
                FETCH.safe_extract_zip(zp, Path(td) / "out")

    def test_validate_meta_rejects_tree_sha_and_binary_tampering(self):
        with tempfile.TemporaryDirectory() as td:
            keel = Path(td) / "keel"
            keel.write_bytes(b"ELF-dummy")
            exp = {
                "schema_version": 2,
                "workflow_path": ".github/workflows/ci.yml",
                "head_sha": "c" * 40,
                "checkout_sha": "1" * 40,
                "checkout_tree_sha": "2" * 40,
                "archive_commit": "d" * 40,
                "seed_manifest_sha256": "e" * 64,
                "runtime_native_sha256": "f" * 64,
                "clang_version": "clang version 20.0",
            }
            good = dict(exp, keel_sha256=FETCH.sha256_file(keel), keel_bytes=keel.stat().st_size)
            FETCH.validate_meta(good, exp, keel)
            bad = dict(good, keel_sha256="0" * 64)
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                FETCH.validate_meta(bad, exp, keel)
            bad_tree = dict(good, checkout_tree_sha="9" * 40)
            with self.assertRaisesRegex(ValueError, "checkout_tree_sha"):
                FETCH.validate_meta(bad_tree, exp, keel)

    def test_cmd_fetch_rejects_deeply_nested_meta_json(self):
        import io
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            zp = td_path / "deep.zip"
            with zipfile.ZipFile(zp, "w") as zf:
                zf.writestr("keel", b"dummy")
                zf.writestr("stage2-meta.json", b"[" * 2500 + b"]" * 2500)
            sha = "a" * 40
            tree = "b" * 40
            out_dir = td_path / "out"
            out_file = td_path / "gh_out.txt"
            args = FETCH.argparse.Namespace(
                out_dir=str(out_dir),
                head_sha=sha,
                checkout_sha=sha,
                checkout_tree_sha=tree,
                repo="keellang/keel",
                seeds_dir=FETCH.SEEDS_DIR,
                runtime_dir=FETCH.RUNTIME_DIR,
                clang="clang",
                github_output=str(out_file),
            )

            def fake_api(endpoint):
                if "/workflows/ci.yml/runs" in endpoint:
                    return {"workflow_runs": [{"id": 1, "path": ".github/workflows/ci.yml",
                            "head_sha": sha, "event": "push", "repository": {"full_name": "keellang/keel"},
                            "conclusion": "success"}]}
                if "/runs/1/jobs" in endpoint:
                    return {"jobs": [{"name": "bootstrap-linux-x64", "steps": [
                        {"name": "Clean-machine zero-OCaml bootstrap", "status": "completed", "conclusion": "success"}
                    ]}]}
                if "/runs/1/artifacts" in endpoint:
                    return {"artifacts": [{"id": 7, "name": f"stage2-linux-x64-{tree}", "expired": False,
                            "workflow_run": {"id": 1, "head_sha": sha}}]}
                raise AssertionError(f"unexpected endpoint: {endpoint}")

            def fake_dl(_endpoint, dest):
                Path(dest).write_bytes(zp.read_bytes())

            with mock.patch.dict("os.environ", {"GH_TOKEN": "tok"}), \
                 mock.patch.object(FETCH, "_gh_api_json", side_effect=fake_api), \
                 mock.patch.object(FETCH, "_gh_api_download", side_effect=fake_dl), \
                 mock.patch("sys.stdout", new=io.StringIO()) as cap:
                rc = FETCH.cmd_fetch(args)
            self.assertEqual(rc, 0)
            self.assertIn("rejected artifact", cap.getvalue())
            self.assertFalse((out_dir / "keel").exists())
            self.assertFalse((out_dir / "stage2-meta.json").exists())
            self.assertFalse(out_file.exists())


class TestBootstrapConvergence(unittest.TestCase):
    def _run_main(self, ir_by_stage, extra_args=(), fail_link_stage=None, fail_emit_stage=None, link_raises=None):
        import io
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            out_bin = td_path / "out" / ("keel" + BOOT.EXE)
            work_dir = td_path / "work"
            calls = []

            def fake_verify(_seeds, _target, jobs=None, archive_commit=None):
                return b"; seed\n"

            def fake_compile_rt(_clang, _rt, obj_dir, jobs=None, opt="-O1"):
                obj_dir.mkdir(parents=True, exist_ok=True)
                obj = obj_dir / ("rt" + BOOT.OBJ)
                obj.write_bytes(b"obj")
                return [obj]

            def fake_link(_clang, ir, _rt, output, **_kw):
                calls.append(("link", output.name, ir.name))
                if fail_link_stage and output.name.startswith(fail_link_stage):
                    raise link_raises or RuntimeError(f"link failed for {output.name}")
                output.write_bytes(f"BIN:{output.name}:{ir.read_bytes().decode('utf-8', 'replace')}".encode())
                return output

            def fake_emit(binary, work, stage):
                cwd_name = {2: "cwd_a", 3: "cwd b", 4: "cwd_c"}[stage]
                cwd = work / cwd_name
                cwd.mkdir()
                out = cwd / f"stage{stage}.ll"
                calls.append(("emit", stage, binary.name, cwd_name))
                if fail_emit_stage == stage:
                    raise RuntimeError(f"emit failed for stage{stage}")
                data = ir_by_stage[stage]
                if data is not None:
                    out.write_bytes(data)
                if not out.exists() or not out.stat().st_size:
                    raise ValueError(f"{out} is empty")
                return out

            argv = ["bootstrap.py", "--out", str(out_bin), "--work-dir", str(work_dir), *extra_args]
            buf = io.StringIO()
            err = None
            with mock.patch.object(sys, "argv", argv), \
                 mock.patch.object(BOOT, "verify", side_effect=fake_verify), \
                 mock.patch.object(BOOT, "check_runtime_snapshot_drift"), \
                 mock.patch.object(BOOT, "compile_runtime_objs", side_effect=fake_compile_rt), \
                 mock.patch.object(BOOT, "link", side_effect=fake_link), \
                 mock.patch.object(BOOT, "emit", side_effect=fake_emit), \
                 mock.patch("sys.stdout", new=buf):
                try:
                    BOOT.main()
                except Exception as exc:
                    err = exc
            installed = out_bin.read_bytes() if out_bin.exists() else None
            return err, buf.getvalue(), calls, installed

    def test_fast_path_stage2_eq_stage3(self):
        err, out, calls, installed = self._run_main({2: b"IR_A", 3: b"IR_A"})
        self.assertIsNone(err)
        self.assertIn("stage2.ll == stage3.ll", out)
        self.assertNotIn("NOTICE:", out)
        self.assertIn("Installed stage2" + BOOT.EXE + " (verified stage2.ll == stage3.ll)", out)
        self.assertIn("stage3_link=0.00s stage4_emit=0.00s", out)
        self.assertTrue(installed.startswith(b"BIN:stage2" + BOOT.EXE.encode()))
        self.assertEqual([c[0] for c in calls], ["link", "emit", "link", "emit"])

    def test_fast_path_with_link_stage3(self):
        err, out, calls, installed = self._run_main({2: b"IR_A", 3: b"IR_A"}, extra_args=("--link-stage3",))
        self.assertIsNone(err)
        self.assertNotIn("NOTICE:", out)
        self.assertIn("Installed stage3" + BOOT.EXE + " (verified stage2.ll == stage3.ll)", out)
        self.assertTrue(installed.startswith(b"BIN:stage3" + BOOT.EXE.encode()))
        self.assertEqual([c[0] for c in calls], ["link", "emit", "link", "emit", "link"])

    def test_skip_stage3_labeled_unverified(self):
        err, out, calls, installed = self._run_main({2: b"IR_A"}, extra_args=("--skip-stage3",))
        self.assertIsNone(err)
        self.assertIn("(unverified: --skip-stage3)", out)
        self.assertTrue(installed.startswith(b"BIN:stage2" + BOOT.EXE.encode()))
        self.assertEqual([c[0] for c in calls], ["link", "emit", "link"])

    def test_fallback_stage3_eq_stage4_installs_stage3(self):
        err, out, calls, installed = self._run_main({2: b"IR_SEED", 3: b"IR_NEW", 4: b"IR_NEW"})
        self.assertIsNone(err)
        self.assertIn("NOTICE:", out)
        self.assertIn("stage2.ll", out)
        self.assertIn("stage3.ll == stage4.ll", out)
        self.assertIn("Installed stage3" + BOOT.EXE + " (verified stage3.ll == stage4.ll)", out)
        self.assertTrue(installed.startswith(b"BIN:stage3" + BOOT.EXE.encode() + b":IR_NEW"))
        emit_cwds = [c[3] for c in calls if c[0] == "emit"]
        self.assertEqual(emit_cwds, ["cwd_a", "cwd b", "cwd_c"])
        self.assertEqual([c[1] for c in calls if c[0] == "link"], ["stage1" + BOOT.EXE, "stage2" + BOOT.EXE, "stage3" + BOOT.EXE])

    def test_persistent_divergence_and_alternating_ir_fail(self):
        for ir_map in (
            {2: b"IR_1", 3: b"IR_2", 4: b"IR_3"},
            {2: b"IR_A", 3: b"IR_B", 4: b"IR_A"},
        ):
            err, _out, calls, installed = self._run_main(ir_map)
            self.assertIsInstance(err, BOOT.ConvergenceMismatch)
            self.assertIsNone(installed)
            self.assertEqual(len([c for c in calls if c[0] == "link"]), 3)

    def test_empty_missing_and_stage3_failures_stay_fatal(self):
        # Empty IR raises ValueError (not ConvergenceMismatch) and must not trigger stage3 fallback.
        with tempfile.TemporaryDirectory() as td:
            p2 = Path(td) / "stage2.ll"
            p3 = Path(td) / "stage3.ll"
            p2.write_bytes(b"")
            p3.write_bytes(b"IR")
            with self.assertRaises(ValueError) as ctx:
                BOOT.compare(p2, p3)
            self.assertNotIsInstance(ctx.exception, BOOT.ConvergenceMismatch)
        err, _out, calls, installed = self._run_main({2: b"IR_A", 3: b""})
        self.assertIsInstance(err, ValueError)
        self.assertIsNone(installed)
        self.assertEqual(len([c for c in calls if c[0] == "link"]), 2)
        err, _out, calls, installed = self._run_main({2: b"IR_A", 3: None})
        self.assertIsInstance(err, ValueError)
        self.assertIsNone(installed)
        self.assertEqual(len([c for c in calls if c[0] == "link"]), 2)
        err, _out, _calls, installed = self._run_main({2: b"IR_A", 3: b"IR_B", 4: b"IR_B"}, fail_link_stage="stage3")
        self.assertIsInstance(err, RuntimeError)
        self.assertIsNone(installed)
        err, _out, _calls, installed = self._run_main({2: b"IR_A", 3: b"IR_B", 4: b"IR_B"}, fail_emit_stage=4)
        self.assertIsInstance(err, RuntimeError)
        self.assertIsNone(installed)

    def test_emit_uses_distinct_cwd_with_space_contrast(self):
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            seen = []

            def fake_run(cmd, cwd=None, env=None, check=None, timeout=None):
                out_path = Path(cmd[2])
                out_path.write_bytes(b"; ir\n")
                seen.append((cwd.name, out_path.name))

            with mock.patch.object(BOOT.subprocess, "run", side_effect=fake_run):
                for stage in (2, 3, 4):
                    BOOT.emit(work / "keel", work, stage)
            self.assertEqual(seen, [("cwd_a", "stage2.ll"), ("cwd b", "stage3.ll"), ("cwd_c", "stage4.ll")])

    def test_generate_seeds_remains_strict(self):
        import types
        from unittest import mock

        gen_spec = importlib.util.spec_from_file_location("keel_gen_seeds_test", ROOT / "bootstrap/generate_seeds.py")
        gen_mod = importlib.util.module_from_spec(gen_spec)
        with mock.patch.object(sys, "path", [str(ROOT / "bootstrap"), *sys.path]):
            sys.modules["bootstrap"] = BOOT
            try:
                gen_spec.loader.exec_module(gen_mod)
            finally:
                sys.modules.pop("bootstrap", None)

        def fake_emit(_compiler, work, stage):
            p = work / f"stage{stage}.ll"
            p.write_bytes(b"; seed\n" if stage == 2 else b"; diverged\n")
            return p

        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            fake_keel = work / "keel"
            fake_keel.write_bytes(b"bin")
            args = types.SimpleNamespace(stage0_ocaml=None, keel=fake_keel)
            with mock.patch.object(gen_mod.subprocess, "check_output", return_value="keelc 1.4.0\n"), \
                 mock.patch.object(gen_mod, "emit", side_effect=fake_emit), \
                 mock.patch.object(gen_mod, "link", return_value=work / "stage2"):
                with self.assertRaises(BOOT.ConvergenceMismatch):
                    gen_mod.normalized_ir(args, work)


if __name__ == "__main__":
    unittest.main()
