from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

from . import ctx
from .ctx import (
    ALLOWED_PRIVATE_KEEL_RT,
    COMPILER_LAYER_ALLOWLIST,
    EXE_EXT,
    FROZEN_KEEL_RT_H_BLAKE256,
    GC_CORE_SYMBOLS,
    IS_WIN,
    LINK_LIBS,
    OBJ_EXT,
    REPO,
    RETIRED_V02_TOKENS,
    THREAD_LIBS,
    file_uri,
    make_env,
    parallel_call,
    run_cmd,
    run_with_permits,
    toml_escape_path,
    write_file,
)

def suite_plugins_and_parallel(keel):
    """INV-085: keelc version identity and deterministic -j / DAG-wave parallel builds (plugin dispatch moved to tidal)."""
    checks = 0
    with tempfile.TemporaryDirectory(prefix="keel_v12_plug_par_") as tmp:
        kh = os.path.join(tmp, "keel_home")
        os.makedirs(kh, exist_ok=True)
        env = make_env({"KEEL_HOME": kh})

        # 1. Version check
        vres = run_cmd([keel, "--version"], env=env)
        assert vres.stdout.decode("utf-8").strip() == "keelc 1.4.0", f"unexpected version: {vres.stdout!r}"
        checks += 1

        # 5. Deterministic DAG-wave parallel compilation (-j 1 vs -j 4) + parallel keel test -j 2
        dag = os.path.join(tmp, "dag_proj")
        os.makedirs(os.path.join(dag, "src"), exist_ok=True)
        write_file(os.path.join(dag, "keel.toml"), '[package]\nname = "dag_proj"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n[dependencies]\nstd = { builtin = "std" }\n')
        for nm, val in (("a", 10), ("b", 20), ("c", 30), ("d", 40)):
            write_file(os.path.join(dag, "src", f"{nm}.keel"), f'package dag_proj version "0.1.0"\nmodule {nm}\npub fn val() -> Int / {{}} = {val}\n')
        write_file(
            os.path.join(dag, "src", "main.keel"),
            'package dag_proj version "0.1.0"\nmodule main\nimport module a\nimport module b\nimport module c\nimport module d\n'
            'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
            '  let s = a.val() + b.val() + c.val() + d.val()\n'
            '  io.println("sum=${s}")\n'
            '}\n',
        )
        write_file(
            os.path.join(dag, "src", "dag_test.keel"),
            'package dag_proj version "0.1.0"\nmodule dag_test\nimport module a\nimport module b\nimport module c\nimport module d\n'
            'pub fn test_one() -> Unit / {} = if a.val() + b.val() != 30 { panic("bad") }\n'
            'pub fn test_two() -> Unit / {} = if c.val() + d.val() != 70 { panic("bad") }\n'
            'pub fn test_three() -> Unit / {} = if a.val() * 4 != d.val() { panic("bad") }\n',
        )
        c1 = os.path.join(tmp, "cache_j1")
        c4 = os.path.join(tmp, "cache_j4")
        exe1 = os.path.join(tmp, "dag_j1" + EXE_EXT)
        exe4 = os.path.join(tmp, "dag_j4" + EXE_EXT)
        # Capture actual emitted unit + glue .ll files produced inside the DAG-wave parallel
        # `build -j 1` vs `build -j 4` path via a thin --clang wrapper (INV-017).
        real_clang = shutil.which("clang")
        assert real_clang, "clang not found on PATH for DAG-wave IR determinism check"
        cap_py = os.path.join(tmp, "capture_clang.py")
        write_file(
            cap_py,
            "import hashlib, os, shlex, subprocess, sys, time\n"
            "real_clang = sys.argv[1]\n"
            "args = sys.argv[2:]\n"
            "cap_dir = os.environ.get('TEST_CAPTURE_LL_DIR', '')\n"
            "def scan(argv):\n"
            "    idx = 0\n"
            "    for raw_a in argv:\n"
            "        a = raw_a.strip('\"')\n"
            "        if a.startswith('@'):\n"
            "            rp = a[1:].strip('\"')\n"
            "            if os.path.isfile(rp):\n"
            "                scan(shlex.split(open(rp, 'r', encoding='utf-8').read(), posix=(os.name != 'nt')))\n"
            "        elif a.endswith('.ll') and os.path.isfile(a) and cap_dir:\n"
            "            raw = open(a, 'rb').read()\n"
            "            h = hashlib.sha256(raw).hexdigest()\n"
            "            os.makedirs(cap_dir, exist_ok=True)\n"
            "            idx += 1\n"
            "            dst = os.path.join(cap_dir, f'{h}_{os.getpid()}_{time.monotonic_ns()}_{idx}.ll')\n"
            "            open(dst, 'wb').write(raw)\n"
            "scan(args)\n"
            "sys.exit(subprocess.call([real_clang, *args]))\n",
        )
        if os.name == "nt":
            cap_bin = os.path.join(tmp, "capture_clang.cmd")
            write_file(cap_bin, f'@echo off\r\n"{sys.executable}" "{cap_py}" "{real_clang}" %*\r\n')
        else:
            cap_bin = os.path.join(tmp, "capture_clang.sh")
            write_file(cap_bin, f'#!/bin/sh\nexec "{sys.executable}" "{cap_py}" "{real_clang}" "$@"\n')
            os.chmod(cap_bin, 0o755)
        ll_dir1 = os.path.join(tmp, "dag_ll_j1")
        ll_dir4 = os.path.join(tmp, "dag_ll_j4")
        st1_p = os.path.join(tmp, "dag_stats_j1.json")
        st4_p = os.path.join(tmp, "dag_stats_j4.json")
        env_cap1 = dict(env); env_cap1["TEST_CAPTURE_LL_DIR"] = ll_dir1; env_cap1["KEEL_CLANG"] = cap_bin; env_cap1["KEEL_BUILD_STATS_FILE"] = st1_p
        env_cap4 = dict(env); env_cap4["TEST_CAPTURE_LL_DIR"] = ll_dir4; env_cap4["KEEL_CLANG"] = cap_bin; env_cap4["KEEL_BUILD_STATS_FILE"] = st4_p
        r_b1 = run_cmd([keel, "build", "--project", dag, "-j", "1", "--build-cache", c1, "-o", exe1], env=env_cap1)
        r_b4 = run_cmd([keel, "build", "--project", dag, "-j", "4", "--build-cache", c4, "-o", exe4], env=env_cap4)
        err4 = r_b4.stderr.decode("utf-8", "replace")
        assert "[keel-wave]" not in err4, f"DAG -j 4 wave worker fell back to serial check:\n{err4}"
        st4 = json.loads(open(st4_p, "r", encoding="utf-8").read())
        assert st4.get("sig_hits", 0) > 0, f"expected positive sig_hits from parallel wave prewarm on cold -j 4 build, got {st4}"
        def _cache_bucket_bytes(root_dir, bucket):
            bdir = os.path.join(root_dir, bucket)
            out = {}
            for r, _, fs in os.walk(bdir):
                for fn in sorted(fs):
                    p = os.path.join(r, fn)
                    rel = os.path.relpath(p, bdir).replace("\\", "/")
                    out[rel] = open(p, "rb").read()
            return out
        kmi1, kmi4 = _cache_bucket_bytes(c1, "kmi"), _cache_bucket_bytes(c4, "kmi")
        sig1, sig4 = _cache_bucket_bytes(c1, "sigs"), _cache_bucket_bytes(c4, "sigs")
        assert len(kmi1) >= 5 and kmi1 == kmi4, f"DAG -j 1 vs -j 4 KMI bytes diverged (count {len(kmi1)} vs {len(kmi4)})"
        assert len(sig1) >= 4 and sig1 == sig4, f"DAG -j 1 vs -j 4 KSIG bytes diverged (count {len(sig1)} vs {len(sig4)})"
        ll_units1 = sorted(open(os.path.join(ll_dir1, fn), "rb").read() for fn in os.listdir(ll_dir1) if fn.endswith(".ll"))
        ll_units4 = sorted(open(os.path.join(ll_dir4, fn), "rb").read() for fn in os.listdir(ll_dir4) if fn.endswith(".ll"))
        assert len(ll_units1) >= 2 and ll_units1 == ll_units4, (
            f"DAG -j 1 vs -j 4 per-unit/glue LLVM IR bytes diverged (INV-017: {len(ll_units1)} vs {len(ll_units4)} units)"
        )
        o1 = run_cmd([exe1], env=env).stdout.decode("utf-8").strip()
        o4 = run_cmd([exe4], env=env).stdout.decode("utf-8").strip()
        assert o1 == "sum=100" and o4 == "sum=100", f"DAG build mismatch: {o1!r} vs {o4!r}"
        t1 = run_cmd([keel, "test", "--project", dag, "-j", "1", "--build-cache", c1], env=env).stdout.decode("utf-8")
        t2 = run_cmd([keel, "test", "--project", dag, "-j", "2", "--build-cache", c4], env=env).stdout.decode("utf-8")
        assert "3 passed; 0 failed" in t1 and t1 == t2, f"parallel keel test output diverged:\n{t1}\n---\n{t2}"
        bad_j = run_cmd([keel, "build", "--project", dag, "-j", "0"], env=env, check=False)
        assert bad_j.returncode != 0
        checks += 5
    return checks


def suite_postcore_any(keel):
    """Post-Core Dynamic Erasure (`Any`, `TypeInfo`, `tryCast`): negative rules, opaque/cross-mod, 5-backend parity."""
    checks = 0
    neg_cases = [
        ("scoped_mut_list", "E_SCOPED", 'fn main() -> Unit / {} { ignore(List[Int].build { b => ignore(any(b)) }) }\n'),
        ("scoped_mut_bytes", "E_SCOPED", 'fn main() -> Unit / {} { ignore(Bytes.build { b => ignore(any(b)) }) }\n'),
        ("scoped_mut_record", "E_SCOPED", 'record R(x: Int)\nfn main() -> Unit / {} { ignore(R.build(R(1)) { b => ignore(any(b)) }) }\n'),
        ("scoped_byte_slice", "E_SCOPED", 'fn main() -> Unit / {} { b"abc".with_slice(0..<2) { s => ignore(any(s)) } }\n'),
        ("scoped_mutex_guard", "E_SCOPED", 'fn main() -> Unit / {} { let m = Mutex[Int].new(1); m.with_lock { g => ignore(any(g)) } }\n'),
        ("scoped_hash_state", "E_SCOPED", 'record K(x: Int) : Eq, Hashable {\n  fn eq(self, o: K) -> Bool / {} = self == o\n  fn hash(self, st: scoped HashState) -> Unit / {} { ignore(any(st)) }\n}\nfn main() -> Unit / {} {}\n'),
        ("scoped_fn_box", "E_SCOPED", 'fn take(cb: scoped fn(Int) -> Int / {}) -> Any / {} = any(cb)\nfn main() -> Unit / {} {}\n'),
        ("scoped_assign_to_any", "E_SCOPED", 'fn main() -> Unit / {} { b"abc".with_slice(0..<2) { s => let a: Any = s; ignore(a) } }\n'),
        ("trycast_scoped_view", "E_SCOPED", 'fn f(a: Any) -> Unit / {} { ignore(tryCast[ByteSlice](a)) }\nfn main() -> Unit / {} {}\n'),
        ("typeof_scoped_view", "E_SCOPED", 'fn main() -> Unit / {} { ignore(type_of[HashState]()) }\n'),
        ("no_implicit_boxing", "E_TYPE", 'fn main() -> Unit / {} { let a: Any = 42; ignore(a) }\n'),
        ("generic_any_tvar", "E_TYPE", 'fn wrap[T](x: T) -> Any / {} = any(x)\nfn main() -> Unit / {} {}\n'),
        ("generic_any_nested_tvar", "E_TYPE", 'fn wrap[T](x: List[T]) -> Any / {} = any(x)\nfn main() -> Unit / {} {}\n'),
        ("generic_trycast_tvar", "E_TYPE", 'fn unwrap[T](x: Any) -> Option[T] / {} = tryCast[T](x)\nfn main() -> Unit / {} {}\n'),
        ("generic_typeof_tvar", "E_TYPE", 'fn ti[T]() -> TypeInfo / {} = type_of[T]()\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_const", "E_CTFE", 'const C: Any = any(1)\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_set_key", "E_CAPABILITY", 'fn f(s: Set[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_map_key", "E_CAPABILITY", 'fn f(m: Map[Any, Int]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_eq", "E_", 'fn f(a: Any, b: Any) -> Bool / {} = a == b\nfn main() -> Unit / {} {}\n'),
        ("any_not_data_par_map", "E_CAPABILITY", 'fn f(xs: List[Int]) -> List[Any] / {} = par.map(xs, x => any(x))\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_mutex", "E_CAPABILITY", 'fn f(m: Mutex[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_channel", "E_CAPABILITY", 'fn f(c: Channel[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_task", "E_CAPABILITY", 'fn f(t: Task[Any]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_not_sendable_spawn", "E_CAPABILITY", 'fn f(a: Any) -> Task[Int] / Async = await async.spawn { ignore(a); 1 }\nfn main() -> Unit / {} {}\n'),
        ("record_with_any_not_data", "E_CAPABILITY", 'record Wrap(x: Any)\nfn f(s: Set[Wrap]) -> Unit / {} {}\nfn main() -> Unit / {} {}\n'),
        ("any_show_rejected", "E_WITNESS", 'fn f(a: Any) -> String / {} = "${a}"\nfn main() -> Unit / {} {}\n'),
        ("trycast_non_any_arg", "E_TYPE", 'fn main() -> Unit / {} { ignore(tryCast[Int](42)) }\n'),
        ("trycast_missing_type_arg", "E_ARITY", 'fn main() -> Unit / {} { ignore(tryCast(any(42))) }\n'),
    ]
    parity_src = (
        'package parity_any version "0.1.0"\n'
        'record RecA(x: Int)\n'
        'record RecB(x: Int)\n'
        'record Box[T](val: T)\n'
        'class Counter(mut n: Int)\n'
        'enum Color { Red, Green(code: Int) }\n'
        'fn check_b(cond: Bool, label: String) -> Unit / {} { if !cond { panic("FAIL: ${label}") } }\n'
        'fn is_none[T](o: Option[T]) -> Bool / {} = match o { .None => true, .Some(_) => false }\n'
        'fn main() -> Unit / {IO, Mut} {\n'
        '  let a_unit = any(unit)\n'
        '  let a_bool = any(true)\n'
        '  let a_int = any(42)\n'
        '  let a_f = any(-0.0)\n'
        '  let a_nan = any(0.0 / 0.0)\n'
        '  let a_rune = any(\'z\')\n'
        '  let a_str = any("hello")\n'
        '  let a_bytes = any(b"\\x00\\xFFKL")\n'
        '  let a_range = any(2..<9)\n'
        '  check_b(tryCast[Unit](a_unit) == .Some(unit), "unit")\n'
        '  check_b(tryCast[Bool](a_bool) == .Some(true), "bool")\n'
        '  check_b(tryCast[Int](a_int) == .Some(42), "int")\n'
        '  check_b(is_none(tryCast[String](a_int)), "int->str none")\n'
        '  check_b(is_none(tryCast[Float](a_int)), "int->float none")\n'
        '  check_b(tryCast[Rune](a_rune) == .Some(\'z\'), "rune")\n'
        '  check_b(tryCast[String](a_str) == .Some("hello"), "str")\n'
        '  check_b(tryCast[Bytes](a_bytes) == .Some(b"\\x00\\xFFKL"), "bytes")\n'
        '  check_b(tryCast[Range](a_range) == .Some(2..<9), "range")\n'
        '  match tryCast[Float](a_f) { .Some(v) => check_b(v.to_bits() == (-0.0).to_bits(), "-0.0"), .None => panic("-0.0") }\n'
        '  match tryCast[Float](a_nan) { .Some(v) => check_b(v != v, "NaN"), .None => panic("NaN") }\n'
        '  let nested = any(any(123))\n'
        '  check_b(type_info(nested) == type_of[Int]() && nested.type_info() == type_of[Int](), "nested ti")\n'
        '  check_b(tryCast[Int](nested) == .Some(123), "nested int")\n'
        '  match tryCast[Any](nested) { .Some(x) => check_b(tryCast[Int](x) == .Some(123), "cast Any"), .None => panic("Any") }\n'
        '  check_b(type_of[Int]().name == "Int" && "${type_of[Int]()}" == "Int", "Int name/show")\n'
        '  check_b(type_of[Int]() != type_of[Float]() && type_of[Any]() != type_of[TypeInfo](), "prim distinct")\n'
        '  check_b(type_of[(Int, String)]() != type_of[(String, Int)]() && type_of[(Int, Int)]() != type_of[(Int, Int, Int)](), "tup")\n'
        '  check_b(tryCast[(Int, String)](any((1, "a"))) == .Some((1, "a")) && is_none(tryCast[(String, Int)](any((1, "a")))), "tup cast")\n'
        '  check_b(type_of[Option[Int]]() != type_of[Option[String]]() && type_of[Result[Int, String]]() != type_of[Result[String, Int]](), "opt/res")\n'
        '  check_b(type_of[List[Int]]() != type_of[List[String]]() && type_of[Map[String, Int]]() != type_of[Map[String, Bool]](), "col")\n'
        '  check_b(type_of[RecA]() != type_of[RecB]() && is_none(tryCast[RecB](any(RecA(5)))) && tryCast[RecA](any(RecA(5))) == .Some(RecA(5)), "nom")\n'
        '  check_b(type_of[Box[Int]]() != type_of[Box[String]]() && is_none(tryCast[Box[String]](any(Box(5)))) && tryCast[Box[Int]](any(Box(5))) == .Some(Box(5)), "box")\n'
        '  check_b(type_of[fn(Int) -> Int / {}]() != type_of[Sendable fn(Int) -> Int / {}](), "send fn")\n'
        '  check_b(type_of[fn(Int) -> Int / {}]() != type_of[fn(Int) -> Int / IO](), "eff fn")\n'
        '  check_b(type_of[fn(Int) -> Int / {IO, Mut}]() == type_of[fn(Int) -> Int / {Mut, IO}](), "eff norm")\n'
        '  check_b(type_of[U8x16]() != type_of[I32x4]() && type_of[I64x2]() != type_of[F64x2](), "simd")\n'
        '  let m = Map[TypeInfo, String].build { b => ignore(b.insert(type_of[Int](), "i")); ignore(b.insert(type_of[String](), "s")) }\n'
        '  check_b(m.get(type_info(a_int)) == .Some("i") && is_none(m.get(type_info(a_bool))), "map")\n'
        '  let c = Counter(1)\n'
        '  let f: fn(Int) -> Int / {} = x => x * 2\n'
        '  let xs: List[Any] = [any(c), any(Color.Green(7)), any(f)]\n'
        '  match tryCast[Counter](xs[0]) { .Some(c2) => { check_b(ref_eq(c, c2), "ref_eq"); c2.n = 9; check_b(c.n == 9, "mut") }, .None => panic("Counter") }\n'
        '  check_b(tryCast[Color](xs[1]) == .Some(Color.Green(7)), "enum")\n'
        '  match tryCast[fn(Int) -> Int / {}](xs[2]) { .Some(g) => check_b(g(21) == 42, "fn"), .None => panic("fn") }\n'
        '  check_b(is_none(tryCast[fn(Int) -> Int / IO](xs[2])), "fn eff")\n'
        '  let s1 = type_info(a_int).name\n'
        '  let s2 = type_of[Box[Int]]().id.to_string()\n'
        '  let s3 = type_of[Map[String, List[(Int, Bool)]]]().name\n'
        '  ignore(io.println(s1))\n'
        '  ignore(io.println(s2))\n'
        '  ignore(io.println(s3))\n'
        '  trace(s1)\n'
        '  trace(s2)\n'
        '  trace(s3)\n'
        '}\n'
    )
    with tempfile.TemporaryDirectory(prefix="keel_sh_any_") as tmp:
        env = make_env()
        for name, expected_code, src in neg_cases:
            fpath = os.path.join(tmp, f"neg_{name}.keel")
            write_file(fpath, src)
            res = run_cmd([keel, "--check-single", os.path.basename(fpath), fpath], env=env, check=False)
            out = res.stdout.decode("utf-8", "replace")
            err = res.stderr.decode("utf-8", "replace")
            parsed = json.loads(out) if out.strip().startswith("{") else {"ok": res.returncode == 0}
            assert parsed.get("ok") is False, f"[postcore_any neg:{name}] unexpectedly passed: {out}\n{err}"
            assert expected_code in (out + "\n" + err), f"[postcore_any neg:{name}] expected {expected_code}, got: {out}\n{err}"
            checks += 1

        # Cross-module nominal distinction & opaque encapsulation
        proj = os.path.join(tmp, "xmod")
        write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "xmod"\nversion = "0.1.0"\n')
        write_file(os.path.join(proj, "src", "a.keel"), 'package xmod version "0.1.0"\nmodule a\npub record Foo(x: Int)\npub opaque record Secret(v: Int)\npub fn mk_secret(v: Int) -> Secret / {} = Secret(v)\npub fn read_secret(s: Secret) -> Int / {} = s.v\n')
        write_file(os.path.join(proj, "src", "b.keel"), 'package xmod version "0.1.0"\nmodule b\npub record Foo(x: Int)\n')
        write_file(os.path.join(proj, "src", "main.keel"), 'package xmod version "0.1.0"\nimport module a\nimport module b\nfn main() -> Unit / IO {\n  let aa = any(a.Foo(1))\n  let bb = any(b.Foo(1))\n  if type_info(aa) == type_info(bb) { panic("a.Foo == b.Foo") }\n  match tryCast[b.Foo](aa) { .Some(_) => panic("cross-mod"), .None => unit }\n  match tryCast[a.Foo](aa) { .Some(v) => { if v.x != 1 { panic("bad") } }, .None => panic("missing") }\n  match tryCast[a.Secret](any(a.mk_secret(77))) { .Some(s) => { if a.read_secret(s) != 77 { panic("secret") } }, .None => panic("missing secret") }\n  trace("xmod-ok")\n}\n')
        xr = run_cmd([keel, "--run-eval", "--project", proj], env=env)
        assert "xmod-ok" in xr.stdout.decode("utf-8", "replace") + xr.stderr.decode("utf-8", "replace")
        checks += 1
        write_file(os.path.join(proj, "src", "main.keel"), 'package xmod version "0.1.0"\nimport module a\nfn main() -> Unit / {} { match tryCast[a.Secret](any(a.mk_secret(77))) { .Some(s) => ignore(s.v), .None => unit } }\n')
        xo = run_cmd([keel, "--check-project", proj], env=env, check=False)
        xoj = json.loads(xo.stdout.decode("utf-8", "replace"))
        assert xoj.get("ok") is False and xoj.get("code") == "E_OPAQUE", f"expected E_OPAQUE, got {xoj}"
        checks += 1

        # 5-backend parity in --project mode
        pproj = os.path.join(tmp, "parity_proj")
        write_file(os.path.join(pproj, "keel.toml"), '[package]\nname = "parity_any"\nversion = "0.1.0"\n')
        write_file(os.path.join(pproj, "src", "main.keel"), parity_src)
        eval_r = run_cmd([keel, "--run-eval", "--json", "--project", pproj], env=env)
        eval_j = json.loads(eval_r.stdout.decode("utf-8", "replace"))
        ref_trace = eval_j.get("trace")
        assert len(ref_trace) == 3 and ref_trace[0] == "Int" and ref_trace[2] == "Map[String, List[(Int, Bool)]]"
        checks += 1

        nat_bin = os.path.join(tmp, "parity" + EXE_EXT)
        run_cmd([keel, "--emit-native", nat_bin, "--project", pproj, "--no-cache"], env=env)
        nat_r = run_cmd([nat_bin], env=make_env({"KEEL_RT_JSON": "1", "KEEL_GC_STRESS": "1"}), stress=True)
        nat_j = json.loads(nat_r.stdout.decode("utf-8", "replace"))
        assert nat_j.get("trace") == ref_trace and nat_j.get("value") == eval_j.get("value"), f"native mismatch: {nat_j} vs {eval_j}"
        checks += 1

        wasm_r = run_cmd([keel, "--run-wasm", "--project", pproj], env=env)
        wasm_lines = [ln.strip() for ln in wasm_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
        assert wasm_lines == ref_trace, f"wasm stdout mismatch: {wasm_lines} != {ref_trace}"
        checks += 1

        if shutil.which("node") or os.environ.get("KEEL_REQUIRE_NODE") == "1":
            wasm_bin = os.path.join(tmp, "parity.wasm")
            run_cmd([keel, "--emit-wasm", wasm_bin, "--project", pproj], env=env)
            v8_r = run_cmd(["node", os.path.join(REPO, "runtime", "keel_wasm_host.mjs"), wasm_bin, "--json"], env=env)
            v8_j = json.loads(v8_r.stdout.decode("utf-8", "replace"))
            assert v8_j.get("trace") == ref_trace and v8_j.get("value") == eval_j.get("value"), f"v8 mismatch: {v8_j} vs {eval_j}"
            checks += 1

        if (shutil.which("javac") and shutil.which("java")) or os.environ.get("KEEL_REQUIRE_JVM") == "1":
            jvm_r = run_cmd([keel, "--run-jvm", "--project", pproj], env=env)
            jvm_lines = [ln.strip() for ln in jvm_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
            assert jvm_lines == ref_trace, f"jvm stdout mismatch: {jvm_lines} != {ref_trace}"
            checks += 1

        if shutil.which("dotnet") or os.environ.get("KEEL_REQUIRE_CLR") == "1":
            clr_r = run_cmd([keel, "--run-clr", "--project", pproj], env=env)
            clr_lines = [ln.strip() for ln in clr_r.stdout.decode("utf-8", "replace").splitlines() if ln.strip()]
            assert clr_lines == ref_trace, f"clr stdout mismatch: {clr_lines} != {ref_trace}"
            checks += 1
    return checks
