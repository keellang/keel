#!/usr/bin/env python3
"""Sync Keel release metadata into the downstream package manifests.

Inputs: a release tag (``v1.2.3``) and the release's ``SHA256SUMS.txt``.
Targets (each optional, each a local checkout directory):

  --homebrew-dir  keellang/homebrew-tap  -> Formula/keel.rb
  --scoop-dir     keellang/scoop-bucket  -> bucket/keel.json
  --aur-dir       keellang/keel-aur      -> PKGBUILD + .SRCINFO

Edits are minimal, regex-anchored text substitutions (bytes, line endings and
formatting of everything else are preserved), so the result is a clean one-line
diff per field and the script is idempotent. Everything runs offline; nothing is
downloaded and no git operation is performed.

Modes:
  default     rewrite files in place
  --dry-run   print a unified diff, write nothing
  --check     write nothing; exit 1 if any manifest is out of date

Exit codes: 0 ok, 1 drift (--check only), 2 usage/input error.
"""

from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from pathlib import Path

REPO = "keellang/keel"
TAG_RE = re.compile(r"^v?(\d+\.\d+\.\d+)$")
HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")

TARGET_MAC_ARM = "aarch64-apple-darwin"
TARGET_LINUX_X64 = "x86_64-unknown-linux-gnu"
TARGET_WIN_X64 = "x86_64-pc-windows-msvc"


class SyncError(Exception):
    pass


def parse_tag(tag: str) -> str:
    m = TAG_RE.match(tag.strip())
    if not m:
        raise SyncError(
            f"unsupported release tag {tag!r}: expected vMAJOR.MINOR.PATCH "
            "(prereleases are not published to package managers)"
        )
    return m.group(1)


def parse_sums(text: str) -> dict[str, str]:
    """Parse ``sha256sum`` output: ``<hex>  <name>`` or ``<hex> *<name>``."""
    sums: dict[str, str] = {}
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            raise SyncError(f"SHA256SUMS line {lineno}: malformed: {raw!r}")
        digest, name = parts
        name = name.lstrip("*").strip()
        name = name.rsplit("/", 1)[-1]
        if not HEX64_RE.match(digest):
            raise SyncError(f"SHA256SUMS line {lineno}: bad sha256 for {name!r}")
        digest = digest.lower()
        if name in sums and sums[name] != digest:
            raise SyncError(f"SHA256SUMS: conflicting digests for {name!r}")
        sums[name] = digest
    return sums


def asset_name(version: str, target: str) -> str:
    ext = "zip" if "windows" in target else "tar.gz"
    return f"keel-{version}-{target}.{ext}"


def need(sums: dict[str, str], version: str, target: str) -> str:
    name = asset_name(version, target)
    if name not in sums:
        raise SyncError(f"SHA256SUMS.txt has no entry for {name}")
    return sums[name]


def sub_once(pattern: str, repl, text: str, what: str, flags: int = re.M) -> str:
    """Replace exactly one match; error if the manifest shape drifted."""
    new, n = re.subn(pattern, repl, text, flags=flags)
    if n != 1:
        raise SyncError(f"{what}: expected exactly 1 match, found {n}")
    return new


# --------------------------------------------------------------------------
# Homebrew (Formula/keel.rb)
# --------------------------------------------------------------------------

def _brew_block_sha(text: str, target: str, digest: str) -> str:
    # `url ".../keel-#{version}-<target>.tar.gz"` is immediately followed by
    # its `sha256 "<hex>"` line; anchor on the url to pick the right block.
    pat = (
        r'(url "[^"\n]*keel-#\{version\}-' + re.escape(target) + r'\.tar\.gz"[ \t]*\r?\n'
        r'[ \t]*sha256 ")[0-9a-fA-F]{64}(")'
    )
    return sub_once(pat, lambda m: m.group(1) + digest + m.group(2), text, f"formula sha256 ({target})")


def update_formula(text: str, version: str, sums: dict[str, str]) -> str:
    text = sub_once(r'^(  version ")[^"\n]*(")', lambda m: m.group(1) + version + m.group(2), text, "formula version")
    text = _brew_block_sha(text, TARGET_MAC_ARM, need(sums, version, TARGET_MAC_ARM))
    text = _brew_block_sha(text, TARGET_LINUX_X64, need(sums, version, TARGET_LINUX_X64))
    return text


# --------------------------------------------------------------------------
# Scoop (bucket/keel.json)
# --------------------------------------------------------------------------

def update_scoop(text: str, version: str, sums: dict[str, str]) -> str:
    digest = need(sums, version, TARGET_WIN_X64)
    stem = f"keel-{version}-{TARGET_WIN_X64}"
    # Top-level fields only: 4-space indent keys (autoupdate uses deeper indents
    # and the `$version` template, which must stay untouched).
    text = sub_once(r'^(    "version": ")[^"\n]*(")', lambda m: m.group(1) + version + m.group(2), text, "scoop version")
    text = sub_once(
        r'^(            "url": ")https://github\.com/' + re.escape(REPO) + r'/releases/download/[^"\n]*(")',
        lambda m: f"{m.group(1)}https://github.com/{REPO}/releases/download/v{version}/{stem}.zip{m.group(2)}",
        text,
        "scoop url",
    )
    text = sub_once(r'^(            "hash": ")[0-9a-fA-F]{64}(")', lambda m: m.group(1) + digest + m.group(2), text, "scoop hash")
    text = sub_once(r'^(            "extract_dir": ")[^"\n]*(")', lambda m: m.group(1) + stem + m.group(2), text, "scoop extract_dir")
    json.loads(text)  # must stay valid JSON
    return text


# --------------------------------------------------------------------------
# AUR (PKGBUILD + .SRCINFO)
# --------------------------------------------------------------------------

def _current(pattern: str, text: str, what: str) -> str:
    m = re.search(pattern, text, flags=re.M)
    if not m:
        raise SyncError(f"{what}: not found")
    return m.group(1)


def _next_pkgrel(old_ver: str, old_rel: str, new_ver: str, old_sha: str, new_sha: str) -> str:
    if old_ver != new_ver:
        return "1"
    if old_sha != new_sha:  # same version re-released with different bytes
        return str(int(old_rel) + 1)
    return old_rel


def update_aur(pkgbuild: str, srcinfo: str, version: str, sums: dict[str, str]) -> tuple[str, str]:
    digest = need(sums, version, TARGET_LINUX_X64)
    old_ver = _current(r"^pkgver=(\S+)", pkgbuild, "PKGBUILD pkgver")
    old_rel = _current(r"^pkgrel=(\d+)", pkgbuild, "PKGBUILD pkgrel")
    old_sha = _current(r"^sha256sums=\('([0-9a-fA-F]{64})'\)", pkgbuild, "PKGBUILD sha256sums")
    rel = _next_pkgrel(old_ver, old_rel, version, old_sha, digest)

    # PKGBUILD's source line uses ${pkgver}, so only pkgver/pkgrel/sha change.
    pkgbuild = sub_once(r"^(pkgver=)\S+", lambda m: m.group(1) + version, pkgbuild, "PKGBUILD pkgver")
    pkgbuild = sub_once(r"^(pkgrel=)\d+", lambda m: m.group(1) + rel, pkgbuild, "PKGBUILD pkgrel")
    pkgbuild = sub_once(
        r"^(sha256sums=\(')[0-9a-fA-F]{64}('\))", lambda m: m.group(1) + digest + m.group(2), pkgbuild, "PKGBUILD sha256sums"
    )

    # .SRCINFO is the expanded form (tab-indented, no variables).
    asset = asset_name(version, TARGET_LINUX_X64)
    url = f"https://github.com/{REPO}/releases/download/v{version}/{asset}"
    srcinfo = sub_once(r"^(\tpkgver = )\S+", lambda m: m.group(1) + version, srcinfo, ".SRCINFO pkgver")
    srcinfo = sub_once(r"^(\tpkgrel = )\d+", lambda m: m.group(1) + rel, srcinfo, ".SRCINFO pkgrel")
    srcinfo = sub_once(r"^(\tsource = )[^\r\n]*", lambda m: f"{m.group(1)}{asset}::{url}", srcinfo, ".SRCINFO source")
    srcinfo = sub_once(
        r"^(\tsha256sums = )[0-9a-fA-F]{64}", lambda m: m.group(1) + digest, srcinfo, ".SRCINFO sha256sums"
    )
    return pkgbuild, srcinfo


# --------------------------------------------------------------------------
# Driver
# --------------------------------------------------------------------------

def read_text(path: Path) -> str:
    if not path.is_file():
        raise SyncError(f"missing manifest: {path}")
    return path.read_bytes().decode("utf-8")  # no newline translation


def plan(args: argparse.Namespace) -> list[tuple[Path, str, str]]:
    """Return [(path, old_text, new_text)] for every selected target."""
    version = parse_tag(args.tag)
    sums = parse_sums(Path(args.sums).read_bytes().decode("utf-8"))
    out: list[tuple[Path, str, str]] = []
    if args.homebrew_dir:
        p = Path(args.homebrew_dir) / "Formula" / "keel.rb"
        old = read_text(p)
        out.append((p, old, update_formula(old, version, sums)))
    if args.scoop_dir:
        p = Path(args.scoop_dir) / "bucket" / "keel.json"
        old = read_text(p)
        out.append((p, old, update_scoop(old, version, sums)))
    if args.aur_dir:
        pb, si = Path(args.aur_dir) / "PKGBUILD", Path(args.aur_dir) / ".SRCINFO"
        old_pb, old_si = read_text(pb), read_text(si)
        new_pb, new_si = update_aur(old_pb, old_si, version, sums)
        out.append((pb, old_pb, new_pb))
        out.append((si, old_si, new_si))
    if not out:
        raise SyncError("no target selected: pass at least one of --homebrew-dir/--scoop-dir/--aur-dir")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--tag", required=True, help="release tag, e.g. v1.0.1")
    ap.add_argument("--sums", required=True, help="path to the release SHA256SUMS.txt")
    ap.add_argument("--homebrew-dir")
    ap.add_argument("--scoop-dir")
    ap.add_argument("--aur-dir")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="print diffs, write nothing")
    mode.add_argument("--check", action="store_true", help="write nothing; exit 1 if out of date")
    args = ap.parse_args(argv)

    try:
        changes = plan(args)
    except (SyncError, OSError, UnicodeDecodeError, json.JSONDecodeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2

    dirty = 0
    for path, old, new in changes:
        if old == new:
            print(f"unchanged {path}")
            continue
        dirty += 1
        if args.dry_run or args.check:
            sys.stdout.writelines(
                difflib.unified_diff(
                    old.splitlines(keepends=True),
                    new.splitlines(keepends=True),
                    fromfile=f"a/{path.name}",
                    tofile=f"b/{path.name}",
                )
            )
        else:
            path.write_bytes(new.encode("utf-8"))
            print(f"updated   {path}")
    if args.check and dirty:
        print(f"{dirty} manifest file(s) out of date", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
