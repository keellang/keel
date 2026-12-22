#!/usr/bin/env python3
"""Regression tests for LSP `textDocument/inlayHint` and `keel lint --strict-sigs`.

Run standalone:  python3 tests/self_hosted/test_lint_inlay.py --keel target/bootstrap/keel
or through `scripts/test_self_hosted.py` (suite `lint_and_inlay_hints`).
"""

import json
import os
import pathlib
import subprocess
import sys
import tempfile

REPO = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts"))
import test_self_hosted as h  # noqa: E402  (helpers only; main() is guarded)


def write_bytes(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)


# ---- LSP inlay hints --------------------------------------------------------

HINT_SRC = (
    "fn helper(x: Int) = x + 1\n"
    'fn pair() = (1, "é")\n'
    "fn nothing() { }\n"
    "{MAIN} {\n"
    "  let a = helper(1)\n"
    '  let s = "😀"; let n = 5\n'
    "  let c: Int = 3\n"
    "  fn inner(y: Int) = y * 2\n"
    "  let b = pair()\n"
    "  a + inner(c) + b.0 + n\n"
    "}\n"
)

# (text the hint follows, label). Anchors are unique prefixes of the source.
HINT_SITES = [
    ("fn helper(x: Int)", "-> Int"),
    ("fn pair()", "-> (Int, String)"),
    ("fn nothing()", "-> Unit"),
    ("  let a", ": Int"),
    ('  let s', ": String"),
    ("let n", ": Int"),
    ("  fn inner(y: Int)", "-> Int"),
    ("  let b", ": (Int, String)"),
]


def utf16_pos(text, idx):
    line = text.count("\n", 0, idx)
    start = text.rfind("\n", 0, idx) + 1
    return line, len(text[start:idx].encode("utf-16-le")) // 2


def expected_hints(text):
    out = []
    for anchor, label in HINT_SITES:
        i = text.index(anchor) + len(anchor)
        line, ch = utf16_pos(text, i)
        out.append((line, ch, label))
    return sorted(out)


class Lsp:
    def __init__(self, keel, args, env):
        self.proc = subprocess.Popen([keel] + args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, env=env)
        self.next_id = 1

    def send(self, method, params, request=True):
        msg = {"jsonrpc": "2.0", "method": method, "params": params}
        rid = None
        if request:
            rid = self.next_id
            self.next_id += 1
            msg["id"] = rid
        self.proc.stdin.write(h.lsp_encode(msg))
        self.proc.stdin.flush()
        if not request:
            return None
        while True:
            got = h.lsp_read(self.proc.stdout)
            assert got is not None, f"LSP closed before answering {method}"
            if got.get("id") == rid:
                return got

    def hints(self, uri, rng=None):
        params = {"textDocument": {"uri": uri}}
        if rng is not None:
            params["range"] = {"start": {"line": rng[0], "character": rng[1]},
                               "end": {"line": rng[2], "character": rng[3]}}
        res = self.send("textDocument/inlayHint", params)
        assert "error" not in res, res
        got = res["result"]
        assert isinstance(got, list), res
        for item in got:
            assert item["kind"] == 1 and item["paddingRight"] is False, item
        return sorted((x["position"]["line"], x["position"]["character"], x["label"]) for x in got), got

    def open(self, uri, text, version=1):
        self.send("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "keel", "version": version, "text": text}}, False)

    def change(self, uri, text, version):
        self.send("textDocument/didChange", {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}]}, False)

    def finish(self):
        try:
            self.send("shutdown", {})
            self.send("exit", {}, False)
        finally:
            try:
                self.proc.stdin.close()
            except OSError:
                pass
            try:
                self.proc.wait(timeout=30)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait(timeout=10)
                for st in (self.proc.stdout, self.proc.stderr):
                    try:
                        st.close()
                    except OSError:
                        pass


def lsp_session(keel, args, root_uri, uri, main_decl, env):
    """Exercise one server mode; returns number of checks."""
    checks = 0
    lf = HINT_SRC.replace("{MAIN}", main_decl)
    crlf = lf.replace("\n", "\r\n")
    lsp = Lsp(keel, args, env)
    try:
        init = lsp.send("initialize", {"rootUri": root_uri} if root_uri else {})
        assert init["result"]["capabilities"]["inlayHintProvider"] is True, init
        checks += 1
        lsp.send("initialized", {}, False)

        # unopened document: empty result, not an error
        assert lsp.hints(uri)[0] == []
        checks += 1

        # LF document: every site, UTF-16 columns after an astral character
        lsp.open(uri, lf)
        got, raw = lsp.hints(uri)
        assert got == expected_hints(lf), (got, expected_hints(lf))
        s_line = lf.split("\n").index('  let s = "😀"; let n = 5')
        n_hint = [g for g in got if g[2] == ": Int" and g[0] == s_line][0]
        assert n_hint[1] == len('  let s = "😀"; let n'.encode("utf-16-le")) // 2 == 21, n_hint
        assert all(x["label"] for x in raw) and len(raw) == 8
        pad = {x["label"]: x["paddingLeft"] for x in raw}
        assert pad["-> Unit"] is True and pad[": String"] is False
        checks += 3

        # range filter (main body only; one line; empty window elsewhere)
        main_line = lf.split("\n").index(main_decl + " {")
        in_main = [e for e in expected_hints(lf) if e[0] > main_line]
        assert lsp.hints(uri, (main_line + 1, 0, 10, 0))[0] == in_main
        a_line = lf.split("\n").index("  let a = helper(1)")
        assert lsp.hints(uri, (a_line, 0, a_line + 1, 0))[0] == [e for e in expected_hints(lf) if e[0] == a_line]
        assert lsp.hints(uri, (0, 0, 0, 3))[0] == []
        # half the UTF-16 columns of line 0 still contains the `-> Int` anchor at its end
        helper_end = utf16_pos(lf, lf.index("fn helper(x: Int)") + len("fn helper(x: Int)"))
        assert lsp.hints(uri, (0, helper_end[1], 0, helper_end[1]))[0] == [(0, helper_end[1], "-> Int")]
        checks += 4

        # incremental edit: cached queries must follow the new text
        edited = lf.replace("fn nothing() { }", "fn nothing() = 7")
        lsp.change(uri, edited, 2)
        got = lsp.hints(uri)[0]
        want = sorted([(l, c, "-> Int" if lab == "-> Unit" else lab) for (l, c, lab) in expected_hints(lf)])
        assert got == want, (got, want)
        checks += 1

        # CRLF document: same lines/columns (CR never counts)
        lsp.change(uri, crlf, 3)
        assert lsp.hints(uri)[0] == expected_hints(crlf) == expected_hints(lf)
        checks += 1

        # parse error and type error: clean empty fallback, server stays alive
        lsp.change(uri, lf.replace("fn pair() =", "fn pair( ="), 4)
        assert lsp.hints(uri)[0] == []
        lsp.change(uri, lf + 'fn bad() = 1 + "x"\n', 5)
        assert lsp.hints(uri)[0] == []
        lsp.change(uri, lf, 6)
        assert lsp.hints(uri)[0] == expected_hints(lf)
        checks += 3

        # malformed params
        bad = lsp.send("textDocument/inlayHint", {})
        assert bad["error"]["code"] == -32602, bad
        checks += 1
    finally:
        lsp.finish()
    return checks


def suite_inlay(keel):
    with tempfile.TemporaryDirectory(prefix="keel_inlay_") as tmp:
        root = os.path.realpath(tmp)
        app = os.path.join(root, "app")
        write_bytes(os.path.join(app, "keel.toml"), b'[package]\nname = "app"\nversion = "0.1.0"\n')
        main_p = os.path.join(app, "src", "main.keel")
        write_bytes(main_p, b"pub fn main() -> Int / {} = 0\n")
        single_norm = h.file_uri(os.path.join(root, "single_norm", "single.keel"))
        single_gc = h.file_uri(os.path.join(root, "single_gc", "single.keel"))
        home_gc = os.path.join(root, "home_gc")
        home_ws = os.path.join(root, "home_ws")
        home_norm = os.path.join(root, "home_norm")
        for d in (home_gc, home_ws, home_norm):
            os.makedirs(d, exist_ok=True)
        # Start the slowest KEEL_GC_STRESS=1 session first so all 3 LSP sessions overlap cleanly.
        tasks = [
            lambda: h.run_with_permits(
                lambda: lsp_session(keel, ["--lsp"], None, single_gc, "fn main() -> Int", h.make_env({"KEEL_HOME": home_gc, "KEEL_GC_STRESS": "1"})),
                stress=True,
            ),
            lambda: h.run_with_permits(
                lambda: lsp_session(keel, ["lsp"], h.file_uri(app), h.file_uri(main_p), "pub fn main() -> Int / {}", h.make_env({"KEEL_HOME": home_ws})),
            ),
            lambda: h.run_with_permits(
                lambda: lsp_session(keel, ["--lsp"], None, single_norm, "fn main() -> Int", h.make_env({"KEEL_HOME": home_norm})),
            ),
        ]
        return sum(h.parallel_call(tasks))


# ---- keel lint --------------------------------------------------------------

LINT_SRC = (
    "record Point(x: Int, y: Int) {\n"
    "  fn total(self) = self.x + self.y\n"
    '  fn label(self) -> String = "p"\n'
    "}\n"
    "\n"
    "fn helper(x: Int) = x + 1\n"
    'fn pair() = (1, "é")\n'
    "fn nothing() { }\n"
    "fn origin() = Point(0, 0)\n"
    "fn pts() = [Point(1, 2)]\n"
    "fn tick() / Mut { }\n"
    'fn die() = panic("boom")\n'
    "\n"
    "pub fn main() -> Int / {} = helper(1) + pair().0 + origin().total() + pts().len\n"
)

# name -> (kind, inferred, fixed signature text or None when not auto-fixable)
LINT_EXPECT = {
    "total": ("method", "Int", ("fn total(self)", "fn total(self) -> Int")),
    "helper": ("fn", "Int", ("fn helper(x: Int)", "fn helper(x: Int) -> Int")),
    "pair": ("fn", "(Int, String)", ("fn pair()", "fn pair() -> (Int, String)")),
    "nothing": ("fn", "Unit", ("fn nothing()", "fn nothing() -> Unit")),
    "origin": ("fn", "Point", ("fn origin()", "fn origin() -> Point")),
    "pts": ("fn", "List[Point]", ("fn pts()", "fn pts() -> List[Point]")),
    "tick": ("fn", "Unit", ("fn tick()", "fn tick() -> Unit")),
    "die": ("fn", "Never", None),
}


def name_pos(text, name):
    """1-based (line, byte column) of the declaration name of `fn NAME`."""
    marker = f"fn {name}("
    i = text.index(marker) + len("fn ")
    line = text.count("\n", 0, i) + 1
    start = text.rfind("\n", 0, i) + 1
    return line, len(text[start:i].encode("utf-8")) + 1


def lint_project(root, src_bytes):
    write_bytes(os.path.join(root, "keel.toml"), b'[package]\nname = "lintapp"\nversion = "0.1.0"\n')
    main_p = os.path.join(root, "src", "main.keel")
    write_bytes(main_p, src_bytes)
    return main_p


def keel_lint(keel, root, *flags, check=False):
    return h.run_cmd([keel, "lint", "--project", root, *flags], cwd=root, check=check)


def suite_lint(keel):
    checks = 0
    with tempfile.TemporaryDirectory(prefix="keel_lint_") as tmp:
        root = os.path.realpath(tmp)
        proj = os.path.join(root, "p")
        main_p = lint_project(proj, LINT_SRC.encode("utf-8"))

        # help, and no rules enabled by default
        res = h.run_cmd([keel, "lint", "--help"], check=True)
        assert b"--strict-sigs" in res.stdout
        res = keel_lint(keel, proj)
        assert res.returncode == 0 and b"no rules enabled" in res.stdout, res.stdout
        res = keel_lint(keel, proj, "--fix")
        assert res.returncode != 0 and b"--strict-sigs" in res.stderr + res.stdout
        checks += 3

        # text diagnostics: file:line:col with the inferred type
        res = keel_lint(keel, proj, "--strict-sigs")
        out = res.stdout.decode("utf-8")
        assert res.returncode == 1, (res.returncode, out, res.stderr)
        for name, (kind, inferred, fix) in LINT_EXPECT.items():
            line, col = name_pos(LINT_SRC, name)
            want = f"src/main.keel:{line}:{col}: warning[W_STRICT_SIG]: {kind} '{name}' has no explicit return type (inferred: {inferred}"
            assert want in out, (want, out)
            assert ("; fixable with --fix)" in out.split(want)[1].split("\n")[0]) == (fix is not None), name
        assert "'main'" not in out and "'label'" not in out
        assert "lint: 8 finding(s), 7 fixable with --fix" in out, out
        checks += 1

        # JSON report
        res = keel_lint(keel, proj, "--strict-sigs", "--json")
        rep = json.loads(res.stdout.decode("utf-8"))
        assert res.returncode == 1 and rep["version"] == 1 and rep["rules"] == ["strict-sigs"]
        assert rep["fixed"] == 0 and rep["fixable"] == 7 and len(rep["diagnostics"]) == 8
        by_name = {d["name"]: d for d in rep["diagnostics"]}
        for name, (kind, inferred, fix) in LINT_EXPECT.items():
            d = by_name[name]
            line, col = name_pos(LINT_SRC, name)
            assert (d["file"], d["line"], d["column"]) == ("src/main.keel", line, col), d
            assert d["code"] == "W_STRICT_SIG" and d["severity"] == "warning" and d["kind"] == kind
            assert d["inferred"] == inferred and d["fixable"] == (fix is not None), d
        assert json.loads(keel_lint(keel, proj, "--json").stdout)["rules"] == []
        checks += 2
        before = open(main_p, "rb").read()
        assert before == LINT_SRC.encode("utf-8")  # reporting never writes

        # semantic baseline for --fix
        base = h.run_cmd([keel, "run", "--eval", "--project", proj], cwd=proj, check=False)

        # --fix on LF and CRLF copies
        for eol in (b"\n", b"\r\n"):
            fx = os.path.join(root, "fix_" + ("lf" if eol == b"\n" else "crlf"))
            fx_main = lint_project(fx, LINT_SRC.encode("utf-8").replace(b"\n", eol))
            res = keel_lint(keel, fx, "--strict-sigs", "--fix")
            out = res.stdout.decode("utf-8")
            assert res.returncode == 1, (res.returncode, out, res.stderr)  # `die` cannot be fixed
            assert "fixed 7 signature(s)" in out, out
            assert "'die'" in out and out.count("warning[W_STRICT_SIG]") == 1, out
            after = open(fx_main, "rb").read()
            want = LINT_SRC
            for _, _, fix in LINT_EXPECT.values():
                if fix:
                    want = want.replace(fix[0], fix[1], 1)
            assert after == want.encode("utf-8").replace(b"\n", eol), after.decode("utf-8")
            if eol == b"\r\n":
                assert after.count(b"\n") == after.count(b"\r\n")
            assert os.listdir(os.path.join(fx, "src")) == ["main.keel"]
            # idempotent: nothing left to fix, file untouched, project still checks
            res = keel_lint(keel, fx, "--strict-sigs", "--fix")
            assert b"fixed" not in res.stdout and open(fx_main, "rb").read() == after
            res = keel_lint(keel, fx, "--strict-sigs", "--json")
            rep = json.loads(res.stdout.decode("utf-8"))
            assert [d["name"] for d in rep["diagnostics"]] == ["die"] and rep["fixable"] == 0
            h.run_cmd([keel, "check", "--project", fx], cwd=fx, check=True)
            post = h.run_cmd([keel, "run", "--eval", "--project", fx], cwd=fx, check=False)
            assert (post.returncode, post.stdout) == (base.returncode, base.stdout), (post.returncode, base.returncode)
            checks += 7

        # clean project passes
        clean = os.path.join(root, "clean")
        lint_project(clean, b"fn helper(x: Int) -> Int = x + 1\npub fn main() -> Int / {} = helper(1)\n")
        res = keel_lint(keel, clean, "--strict-sigs")
        assert res.returncode == 0 and b"strict-sigs clean" in res.stdout, res.stdout
        checks += 1

        # a project that does not check is an error, never linted or edited
        broken = os.path.join(root, "broken")
        broken_src = b"fn helper(x: Int) = x + 1\npub fn main() -> Int / {} = helper(\"s\")\n"
        broken_main = lint_project(broken, broken_src)
        res = keel_lint(keel, broken, "--strict-sigs", "--fix")
        assert res.returncode not in (0, 1) or b"E_" in res.stderr + res.stdout
        assert b"E_" in res.stderr + res.stdout and open(broken_main, "rb").read() == broken_src
        checks += 2

        # --fix never follows a symlink out of the project: nothing is written anywhere
        link = os.path.join(root, "link")
        outside = os.path.join(root, "outside_extra.keel")
        outside_src = b"fn helper() = 1\npub fn get() -> Int / {} = helper()\n"
        main_src = b"import module extra\nfn local() = 2\npub fn main() -> Int / {} = extra.get() + local()\n"
        link_main = lint_project(link, main_src)
        write_bytes(outside, outside_src)
        try:
            os.symlink(outside, os.path.join(link, "src", "extra.keel"))
        except (OSError, NotImplementedError):
            pass  # symlinks unavailable (unprivileged Windows): covered by unit tests
        else:
            res = keel_lint(keel, link, "--strict-sigs", "--fix")
            msg = (res.stdout + res.stderr).decode("utf-8", "replace")
            assert res.returncode not in (0,) and "refusing to edit" in msg, msg
            assert open(outside, "rb").read() == outside_src and open(link_main, "rb").read() == main_src
            checks += 2
    return checks


def run(keel):
    return sum(h.parallel_call([lambda: suite_inlay(keel), lambda: suite_lint(keel)]))


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--keel", required=True)
    ap.add_argument("--only", choices=["inlay", "lint"])
    ns = ap.parse_args()
    keel_bin = os.path.abspath(ns.keel)
    n = {"inlay": suite_inlay, "lint": suite_lint}[ns.only](keel_bin) if ns.only else run(keel_bin)
    print(f"test_lint_inlay: {n} checks passed")
