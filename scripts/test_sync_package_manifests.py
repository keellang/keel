#!/usr/bin/env python3
"""Offline unit tests for scripts/sync_package_manifests.py.

Fixtures are byte-exact copies of the real downstream manifests at v1.0.0
(tests/fixtures/package_manifests/). Nothing touches the network, GitHub or
the sibling packaging checkouts.

    python3 scripts/test_sync_package_manifests.py
"""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sync_package_manifests as sync  # noqa: E402

FIXTURES = HERE.parent / "tests" / "fixtures" / "package_manifests"

OLD_MAC = "17c4cf5b447c03a7bfe31bfcaf94b79e5f6f00995101626e22b9023447301e76"
OLD_LINUX = "dee18499d5599514d1f37c1e37f573c965fdf40c0665dfc4317452fcba8d3aa0"
OLD_WIN = "9d163b7f80cefd97a2bcc60611e5701ec6dba324b662b1ad5de34b16dc34cf54"
NEW_MAC = "a" * 64
NEW_LINUX = "b" * 64
NEW_WIN = "c" * 64


def sums_text(version: str, mac=NEW_MAC, linux=NEW_LINUX, win=NEW_WIN, extra=True) -> str:
    lines = [
        f"{mac}  keel-{version}-aarch64-apple-darwin.tar.gz",
        f"{linux}  keel-{version}-x86_64-unknown-linux-gnu.tar.gz",
        f"{win} *keel-{version}-x86_64-pc-windows-msvc.zip",
    ]
    if extra:
        lines.append(f"{'d' * 64}  keel-{version}-wasm.tar.gz")
    return "\n".join(lines) + "\n"


class SyncTestBase(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="keel_sync_"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.brew = self.tmp / "homebrew-tap"
        self.scoop = self.tmp / "scoop-bucket"
        self.aur = self.tmp / "keel-aur"
        shutil.copytree(FIXTURES / "homebrew", self.brew)
        shutil.copytree(FIXTURES / "scoop", self.scoop)
        shutil.copytree(FIXTURES / "aur", self.aur)
        self.sums = self.tmp / "SHA256SUMS.txt"

    def write_sums(self, text: str):
        self.sums.write_bytes(text.encode())

    def run_main(self, *extra, tag="v1.0.1"):
        argv = [
            "--tag", tag, "--sums", str(self.sums),
            "--homebrew-dir", str(self.brew),
            "--scoop-dir", str(self.scoop),
            "--aur-dir", str(self.aur),
            *extra,
        ]
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = sync.main(argv)
        return code, out.getvalue(), err.getvalue()

    def snapshot(self) -> dict[str, bytes]:
        return {str(p): p.read_bytes() for d in (self.brew, self.scoop, self.aur) for p in sorted(d.rglob("*")) if p.is_file()}

    def fixture_bytes(self, rel: str) -> str:
        return (FIXTURES / rel).read_bytes().decode()


class ParsingTests(unittest.TestCase):
    def test_tag(self):
        self.assertEqual(sync.parse_tag("v1.2.3"), "1.2.3")
        self.assertEqual(sync.parse_tag("1.2.3"), "1.2.3")
        for bad in ("v1.2", "v1.2.3-rc1", "latest", "v1.2.3.4", ""):
            with self.assertRaises(sync.SyncError, msg=bad):
                sync.parse_tag(bad)

    def test_sums_formats(self):
        text = f"# comment\n\n{'A' * 64}  dist/a.zip\n{'b' * 64} *b.tar.gz\n"
        self.assertEqual(sync.parse_sums(text), {"a.zip": "a" * 64, "b.tar.gz": "b" * 64})

    def test_sums_rejects_bad_digest_and_conflicts(self):
        with self.assertRaises(sync.SyncError):
            sync.parse_sums("xyz  a.zip\n")
        with self.assertRaises(sync.SyncError):
            sync.parse_sums(f"{'a' * 64}  a.zip\n{'b' * 64}  a.zip\n")
        with self.assertRaises(sync.SyncError):
            sync.parse_sums("onlyonefield\n")


class ExactUpdateTests(SyncTestBase):
    def test_fixtures_are_v1_0_0(self):
        self.assertIn(OLD_MAC, self.fixture_bytes("homebrew/Formula/keel.rb"))
        self.assertIn(OLD_LINUX, self.fixture_bytes("aur/PKGBUILD"))
        self.assertIn(OLD_WIN, self.fixture_bytes("scoop/bucket/keel.json"))

    def test_exact_outputs(self):
        self.write_sums(sums_text("1.0.1"))
        code, out, err = self.run_main()
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(out.count("updated"), 4)

        formula = self.fixture_bytes("homebrew/Formula/keel.rb")
        formula = formula.replace('version "1.0.0"', 'version "1.0.1"').replace(OLD_MAC, NEW_MAC).replace(OLD_LINUX, NEW_LINUX)
        self.assertEqual((self.brew / "Formula" / "keel.rb").read_bytes().decode(), formula)

        scoop = self.fixture_bytes("scoop/bucket/keel.json")
        # Only the pinned architecture entry changes; autoupdate's `$version`
        # templates must be untouched.
        scoop = (
            scoop.replace('"version": "1.0.0"', '"version": "1.0.1"')
            .replace("download/v1.0.0/keel-1.0.0-x86_64", "download/v1.0.1/keel-1.0.1-x86_64")
            .replace('"extract_dir": "keel-1.0.0-', '"extract_dir": "keel-1.0.1-')
            .replace(OLD_WIN, NEW_WIN)
        )
        got_scoop = (self.scoop / "bucket" / "keel.json").read_bytes().decode()
        self.assertEqual(got_scoop, scoop)
        self.assertEqual(json.loads(got_scoop)["autoupdate"]["architecture"]["64bit"]["url"].count("$version"), 2)

        pkgbuild = self.fixture_bytes("aur/PKGBUILD").replace("pkgver=1.0.0", "pkgver=1.0.1").replace(OLD_LINUX, NEW_LINUX)
        self.assertEqual((self.aur / "PKGBUILD").read_bytes().decode(), pkgbuild)

        srcinfo = (
            self.fixture_bytes("aur/.SRCINFO")
            .replace("pkgver = 1.0.0", "pkgver = 1.0.1")
            .replace("keel-1.0.0-x86_64-unknown-linux-gnu.tar.gz::", "keel-1.0.1-x86_64-unknown-linux-gnu.tar.gz::")
            .replace("download/v1.0.0/keel-1.0.0-", "download/v1.0.1/keel-1.0.1-")
            .replace(OLD_LINUX, NEW_LINUX)
        )
        self.assertEqual((self.aur / ".SRCINFO").read_bytes().decode(), srcinfo)

    def test_idempotent(self):
        self.write_sums(sums_text("1.0.1"))
        self.assertEqual(self.run_main()[0], 0)
        first = self.snapshot()
        code, out, _ = self.run_main()
        self.assertEqual(code, 0)
        self.assertEqual(out.count("unchanged"), 4)
        self.assertEqual(self.snapshot(), first)
        self.assertEqual(self.run_main("--check")[0], 0)

    def test_same_version_new_digest_bumps_pkgrel(self):
        self.write_sums(sums_text("1.0.0"))
        self.assertEqual(self.run_main(tag="v1.0.0")[0], 0)
        self.assertIn("pkgrel=2", (self.aur / "PKGBUILD").read_text(encoding="utf-8"))
        self.assertIn("pkgrel = 2", (self.aur / ".SRCINFO").read_text(encoding="utf-8"))
        # Same digests again: no further bump.
        self.assertEqual(self.run_main(tag="v1.0.0")[0], 0)
        self.assertIn("pkgrel=2", (self.aur / "PKGBUILD").read_text(encoding="utf-8"))

    def test_new_version_resets_pkgrel(self):
        (self.aur / "PKGBUILD").write_text((self.aur / "PKGBUILD").read_text(encoding="utf-8").replace("pkgrel=1", "pkgrel=4"), encoding="utf-8", newline="")
        (self.aur / ".SRCINFO").write_text((self.aur / ".SRCINFO").read_text(encoding="utf-8").replace("pkgrel = 1", "pkgrel = 4"), encoding="utf-8", newline="")
        self.write_sums(sums_text("1.1.0"))
        self.assertEqual(self.run_main(tag="v1.1.0")[0], 0)
        self.assertIn("pkgrel=1", (self.aur / "PKGBUILD").read_text(encoding="utf-8"))
        self.assertIn("pkgrel = 1", (self.aur / ".SRCINFO").read_text(encoding="utf-8"))

    def test_unchanged_when_current(self):
        self.write_sums(sums_text("1.0.0", OLD_MAC, OLD_LINUX, OLD_WIN))
        before = self.snapshot()
        code, _, _ = self.run_main("--check", tag="v1.0.0")
        self.assertEqual(code, 0)
        self.assertEqual(self.snapshot(), before)

    def test_crlf_preserved(self):
        for p in (self.brew / "Formula" / "keel.rb", self.scoop / "bucket" / "keel.json", self.aur / "PKGBUILD", self.aur / ".SRCINFO"):
            p.write_bytes(p.read_bytes().replace(b"\n", b"\r\n"))
        self.write_sums(sums_text("1.0.1"))
        self.assertEqual(self.run_main()[0], 0)
        for p in (self.brew / "Formula" / "keel.rb", self.scoop / "bucket" / "keel.json", self.aur / "PKGBUILD", self.aur / ".SRCINFO"):
            data = p.read_bytes()
            self.assertEqual(data.count(b"\n"), data.count(b"\r\n"), p.name)
        self.assertIn(NEW_LINUX, (self.aur / ".SRCINFO").read_text(encoding="utf-8"))


class ModeTests(SyncTestBase):
    def test_dry_run_writes_nothing_and_prints_diff(self):
        self.write_sums(sums_text("1.0.1"))
        before = self.snapshot()
        code, out, _ = self.run_main("--dry-run")
        self.assertEqual(code, 0)
        self.assertEqual(self.snapshot(), before)
        self.assertIn('-  version "1.0.0"', out)
        self.assertIn('+  version "1.0.1"', out)
        self.assertIn(f"+\tsha256sums = {NEW_LINUX}", out)
        self.assertIn(f'+            "hash": "{NEW_WIN}"', out)

    def test_check_detects_drift(self):
        self.write_sums(sums_text("1.0.1"))
        before = self.snapshot()
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn("out of date", err)
        self.assertEqual(self.snapshot(), before)

    def test_subset_of_targets(self):
        self.write_sums(sums_text("1.0.1"))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = sync.main(["--tag", "v1.0.1", "--sums", str(self.sums), "--scoop-dir", str(self.scoop)])
        self.assertEqual(code, 0)
        self.assertIn("1.0.1", (self.scoop / "bucket" / "keel.json").read_text(encoding="utf-8"))
        self.assertIn('version "1.0.0"', (self.brew / "Formula" / "keel.rb").read_text(encoding="utf-8"))


class FailureTests(SyncTestBase):
    def test_missing_asset_fails_without_partial_writes(self):
        # Windows asset missing: scoop would fail, but nothing may be written.
        self.write_sums(sums_text("1.0.1").replace("windows-msvc.zip", "windows-msvc.zip.sig"))
        before = self.snapshot()
        code, _, err = self.run_main()
        self.assertEqual(code, 2)
        self.assertIn("x86_64-pc-windows-msvc.zip", err)
        self.assertEqual(self.snapshot(), before)

    def test_wrong_version_in_sums(self):
        self.write_sums(sums_text("1.0.0"))
        code, _, err = self.run_main(tag="v1.0.1")
        self.assertEqual(code, 2)
        self.assertIn("keel-1.0.1-", err)

    def test_prerelease_tag_rejected(self):
        self.write_sums(sums_text("1.0.1"))
        code, _, err = self.run_main(tag="v1.0.1-rc1")
        self.assertEqual(code, 2)
        self.assertIn("unsupported release tag", err)

    def test_no_target(self):
        self.write_sums(sums_text("1.0.1"))
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = sync.main(["--tag", "v1.0.1", "--sums", str(self.sums)])
        self.assertEqual(code, 2)

    def test_manifest_shape_drift(self):
        self.write_sums(sums_text("1.0.1"))
        p = self.brew / "Formula" / "keel.rb"
        p.write_text(p.read_text(encoding="utf-8").replace('version "1.0.0"', "# no version"), encoding="utf-8", newline="")
        code, _, err = self.run_main()
        self.assertEqual(code, 2)
        self.assertIn("formula version", err)

    def test_missing_manifest(self):
        self.write_sums(sums_text("1.0.1"))
        (self.aur / ".SRCINFO").unlink()
        code, _, err = self.run_main()
        self.assertEqual(code, 2)
        self.assertIn("missing manifest", err)


if __name__ == "__main__":
    unittest.main(verbosity=2)
