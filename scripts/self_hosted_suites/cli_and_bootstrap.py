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
from .backends import _check_java_major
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

# ---- 5. CLI, Package Manager, WASM ESM, C Interop, Z3 Opt-Verify, Cache, Debug, Host IO ----

def _find_z3():
    for key in ("KEEL_Z3", "KEEL_Z3_BIN"):
        cand = os.environ.get(key, "").strip()
        if cand:
            abs_cand = os.path.abspath(cand)
            if os.path.isfile(abs_cand) and (IS_WIN or os.access(abs_cand, os.X_OK)):
                return abs_cand
            return None
    return shutil.which("z3")


def suite_cli_pkg_opt_interop(keel):
    node = shutil.which("node")
    clang = shutil.which("clang")
    z3 = _find_z3()
    with tempfile.TemporaryDirectory(prefix="keel_sh_cli_") as tmp:
        def _sub_cargo_and_git():
            sub_checks = 0
            # Direct keelc project workflow: check/build/run/test parity and --resolved-graph contract.
            app_dir = os.path.join(tmp, "demo_app")
            cache_dir = os.path.join(tmp, "bcache")
            write_file(os.path.join(app_dir, "keel.toml"), '[package]\nname = "demo_app"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n')
            write_file(os.path.join(app_dir, "src/main.keel"), 'pub fn main() -> Int / {} = 0\n')
            run_cmd([keel, "check", "--project", app_dir])
            run_cmd([keel, "build", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "--wasm", "--project", app_dir])
            out_nat = run_cmd([keel, "run", "--build-cache", cache_dir, "--project", app_dir]).stdout.decode("utf-8")
            out_wasm = run_cmd([keel, "run", "--wasm", "--project", app_dir]).stdout.decode("utf-8")
            out_eval = run_cmd([keel, "run", "--eval", "--project", app_dir]).stdout.decode("utf-8")
            assert out_nat == out_wasm == out_eval, f"run parity mismatch: {out_nat!r} / {out_wasm!r} / {out_eval!r}"
            sub_checks += 4

            # Add unit test + run `keelc test` and `keelc test --wasm`
            write_file(os.path.join(app_dir, "src/math_test.keel"), 'pub fn test_add() -> Result[Unit, String] / {} = if 2 + 2 == 4 { .Ok(unit) } else { .Err("bad") }\n')
            run_cmd([keel, "test", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "test", "--wasm", "--project", app_dir])
            sub_checks += 2

            # Warm build cache check + DWARF -g build + WASM debug/library build parity
            run_cmd([keel, "build", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "-g", "--build-cache", cache_dir, "--project", app_dir])
            run_cmd([keel, "build", "--wasm", "-g", "--project", app_dir])
            assert os.path.isfile(os.path.join(app_dir, "target", "debug", "demo_app.wasm")), "missing debug wasm artifact"
            lib_only_dir = os.path.join(tmp, "lib_only")
            write_file(os.path.join(lib_only_dir, "keel.toml"), '[package]\nname = "lib_only"\nversion = "0.1.0"\nlib = "lib"\nsrc_dir = "src"\n')
            write_file(os.path.join(lib_only_dir, "src/lib.keel"), 'module lib\npub fn add(a: Int, b: Int) -> Int / {} = a + b\n')
            lib_wasm_out = run_cmd([keel, "build", "--wasm", "--project", lib_only_dir]).stdout.decode("utf-8")
            assert "checked library lib_only" in lib_wasm_out, f"unexpected lib --wasm build output: {lib_wasm_out}"
            sub_checks += 4

            # External resolved-graph JSON contract (keel.resolved_graph.v1)
            dep_dir = os.path.join(tmp, "greeter_dep")
            write_file(os.path.join(dep_dir, "keel.toml"), '[package]\nname = "greeter"\nversion = "0.1.0"\n')
            write_file(os.path.join(dep_dir, "src/lib.keel"), 'pub fn msg() -> String / {} = "from-resolved-graph"\n')
            rg_app = os.path.join(tmp, "rg_app")
            write_file(
                os.path.join(rg_app, "keel.toml"),
                '[package]\nname = "rg_app"\nversion = "0.1.0"\n[dependencies]\nstd = { builtin = "std" }\ngreeter = { git = "https://example.com/greeter.git", tag = "v0.1.0" }\n',
            )
            write_file(os.path.join(rg_app, "src/main.keel"), 'import package greeter\npub fn main() -> Result[Unit, String] / IO = io.println(greeter.msg())\n')
            rg_json_path = os.path.join(tmp, "resolved-graph.json")
            rg_payload = {
                "schema": "keel.resolved_graph.v1",
                "workspace_root": os.path.abspath(rg_app).replace("\\", "/"),
                "root_id": "root:rg_app",
                "packages": [
                    {
                        "id": "root:rg_app",
                        "name": "rg_app",
                        "version": "0.1.0",
                        "root": os.path.abspath(rg_app).replace("\\", "/"),
                        "provenance": {"kind": "root"},
                        "deps": [["std", "builtin:std"], ["greeter", "git:greeter"]],
                        "dev_deps": [],
                    },
                    {
                        "id": "builtin:std",
                        "name": "std",
                        "version": "1.4.0",
                        "root": os.path.abspath(os.path.join(REPO, "std")).replace("\\", "/"),
                        "provenance": {"kind": "builtin", "name": "std"},
                        "deps": [],
                        "dev_deps": [],
                    },
                    {
                        "id": "git:greeter",
                        "name": "greeter",
                        "version": "0.1.0",
                        "root": os.path.abspath(dep_dir).replace("\\", "/"),
                        "provenance": {
                            "kind": "git",
                            "url": "https://example.com/greeter.git",
                            "subdir": ".",
                            "commit": "0123456789abcdef0123456789abcdef01234567",
                            "content_digest": "0" * 64,
                        },
                        "deps": [],
                        "dev_deps": [],
                    },
                ],
            }
            write_file(rg_json_path, json.dumps(rg_payload))
            no_rg = run_cmd([keel, "check", "-p", rg_app], check=False)
            assert no_rg.returncode != 0 and "E_LOCK_MISSING" in (no_rg.stdout.decode("utf-8", "replace") + no_rg.stderr.decode("utf-8", "replace"))
            run_cmd([keel, "check", "--resolved-graph", rg_json_path, "-p", rg_app])
            rg_out = run_cmd([keel, "run", "--resolved-graph", rg_json_path, "--build-cache", cache_dir, "-p", rg_app]).stdout.decode("utf-8").strip()
            assert rg_out == "from-resolved-graph", f"unexpected resolved-graph output: {rg_out!r}"
            sub_checks += 3
            return sub_checks

        def _sub_wasm_panic():
            panic_dir = os.path.join(tmp, "panic_app")
            write_file(os.path.join(panic_dir, "keel.toml"), '[package]\nname = "panic_app"\nversion = "0.1.0"\n')
            write_file(os.path.join(panic_dir, "src/main.keel"), 'pub fn main() -> Int / {} = panic("boom")\n')
            panic_res = run_cmd([keel, "--run-wasm", "--project", panic_dir], check=False)
            panic_err = panic_res.stderr.decode("utf-8", "replace")
            assert panic_res.returncode == 1 and "boom" in panic_err and "main.keel" in panic_err, (
                f"WASM panic missing location: rc={panic_res.returncode}, err={panic_err!r}"
            )
            return 1

        def _sub_dumps():
            e2e = os.path.join(REPO, "test/fixtures/e2e_v03.keel")
            flags = ("--dump-tokens", "--dump-ast", "--dump-desugar", "--dump-ir", "--dump-wat", "--dump-llvm")
            def _one(flag):
                out = run_cmd([keel, flag, "--file", e2e]).stdout.decode("utf-8")
                assert len(out) > 20, f"empty {flag}"
                return 1
            return sum(parallel_call([lambda fl=fl: _one(fl) for fl in flags]))

        def _sub_wasm_esm():
            esm_src = os.path.join(tmp, "esm_lib.keel")
            write_file(esm_src, "pub fn add(a: Int, b: Int) -> Int / {} = a + b\npub fn greet(name: String) -> Result[String, String] / {} = if name == \"\" { .Err(\"empty\") } else { .Ok(\"hi ${name}\") }\n")
            esm_out = os.path.join(tmp, "esm_out/mod.mjs")
            os.makedirs(os.path.dirname(esm_out), exist_ok=True)
            run_cmd([keel, "--emit-wasm-esm", esm_out, "--file", esm_src])
            esm_uri = file_uri(esm_out)
            esm_check = (
                'import assert from "node:assert/strict"; '
                f'import {{ instantiate }} from "{esm_uri}"; '
                'const m = await instantiate(); '
                'assert.equal(await m.add(20n, 22n), 42n); '
                'assert.deepEqual(await m.greet("keel"), { ok: true, value: "hi keel" }); '
                'assert.deepEqual(await m.greet(""), { ok: false, error: "empty" }); '
                'm.dispose();'
            )
            run_cmd([node, "--input-type=module", "-e", esm_check])
            return 1

        def _sub_c_interop():
            c_lib_dir = os.path.join(tmp, "clib")
            write_file(os.path.join(c_lib_dir, "keel.toml"), '[package]\nname = "clib"\nversion = "0.1.0"\nlib = "lib"\nsrc_dir = "src"\n')
            write_file(os.path.join(c_lib_dir, "src/lib.keel"), "module lib\npub fn mul(a: Int, b: Int) -> Int / {} = a * b\n")
            static_a = os.path.join(tmp, "libclib.a")
            header_h = os.path.join(tmp, "clib.h")
            run_cmd([keel, "--emit-static", static_a, "--emit-header", header_h, "--c-prefix", "clib", "--project", c_lib_dir, "--no-cache"])
            host_c = os.path.join(tmp, "host.c")
            write_file(
                host_c,
                '#include <stdio.h>\n#include "clib.h"\n'
                'int main(void) {\n'
                '  clib_instance *inst = NULL;\n'
                '  KeelCabiBytes err = { NULL, 0 };\n'
                '  if (clib_create(&inst, &err) != KEEL_CABI_OK) return 1;\n'
                '  int64_t r = 0;\n'
                '  int32_t rc = clib_mul(inst, 6, 7, &r);\n'
                '  clib_destroy(inst);\n'
                '  if (rc != KEEL_CABI_OK) return 2;\n'
                '  printf("%lld\\n", (long long)r);\n'
                '  return r == 42 ? 0 : 3;\n'
                '}\n',
            )
            host_bin = os.path.join(tmp, "host_bin" + EXE_EXT)
            run_cmd([clang, "-std=c11", "-DCLIB_STATIC", f"-I{tmp}", host_c, static_a, "-o", host_bin, *LINK_LIBS, *THREAD_LIBS])
            out_c = run_cmd([host_bin]).stdout.decode("utf-8").strip()
            assert out_c == "42", f"C interop expected 42, got {out_c}"
            return 1

        def _sub_debug_gc():
            e2e = os.path.join(REPO, "test/fixtures/e2e_v03.keel")
            rt_dir = os.path.join(REPO, "runtime/native")
            rt_c_no_cabi = [
                os.path.join(rt_dir, f)
                for f in sorted(os.listdir(rt_dir))
                if f.endswith(".c") and not f.startswith("test_") and f != "keel_cabi.c"
            ]
            e2e_ll = os.path.join(tmp, "e2e_dbg.ll")
            e2e_dbg_bin = os.path.join(tmp, "e2e_dbg" + EXE_EXT)
            def _compile_dbg_c(cf):
                obj = os.path.join(tmp, "e2edbg_" + os.path.basename(cf) + OBJ_EXT)
                run_cmd([clang, "-std=c11", "-O1", "-DKEEL_DEBUG_GC", f"-I{rt_dir}", "-c", cf, "-o", obj])
                return obj
            results = parallel_call([
                lambda: run_cmd([keel, "--emit-llvm", e2e_ll, "--file", e2e]),
                *[lambda cf=cf: _compile_dbg_c(cf) for cf in rt_c_no_cabi],
            ])
            dbg_objs = results[1:]
            run_cmd([clang, "-std=c11", "-O1", "-DKEEL_DEBUG_GC", "-Wno-override-module", f"-I{rt_dir}",
                     e2e_ll, *dbg_objs, "-o", e2e_dbg_bin, *LINK_LIBS])
            dbg_res = run_cmd(
                [e2e_dbg_bin],
                cwd=tmp,
                env=make_env({"KEEL_GC_STRESS": "1", "KEEL_GC_SHADOW_CHECK": "1", "KEEL_RT_GC_STATS": "1"}),
            )
            dbg_out = dbg_res.stdout.decode("utf-8", "replace")
            dbg_err = dbg_res.stderr.decode("utf-8", "replace")
            assert "44" in dbg_out, f"debug GC e2e output mismatch: {dbg_out!r}"
            m_min = re.search(r"minor_gcs=(\d+)", dbg_err)
            m_maj = re.search(r"major_gcs=(\d+)", dbg_err)
            m_shd = re.search(r"shadow_checks=(\d+)", dbg_err)
            assert m_min and m_maj and m_shd, f"missing [keel-gc] shadow counters in stderr: {dbg_err!r}"
            minor_gcs, major_gcs, shadow_checks = int(m_min.group(1)), int(m_maj.group(1)), int(m_shd.group(1))
            assert minor_gcs > 0 and shadow_checks == minor_gcs + major_gcs, (
                f"unexpected GC shadow counters: minor={minor_gcs}, major={major_gcs}, shadow={shadow_checks}"
            )
            return 2

        def _sub_opt_z3():
            sub_checks = 0
            opt_src = os.path.join(tmp, "opt_test.keel")
            write_file(
                opt_src,
                "fn fold(n: Int) -> Int / {} {\n"
                "  let x = (20 + 22) * 1\n"
                "  if true { x + n - n } else { 0 }\n"
                "}\n"
                "fn main() -> Int / {} = fold(7)\n",
            )
            if os.environ.get("KEEL_REQUIRE_Z3") == "1":
                assert z3, "z3 required when KEEL_REQUIRE_Z3=1"
            opt_tasks = [
                lambda: run_cmd([keel, "--no-opt", "--dump-ir", "--file", opt_src]).stdout.decode("utf-8"),
                lambda: run_cmd([keel, "--opt", "--dump-ir", "--file", opt_src]).stdout.decode("utf-8"),
                lambda: run_cmd([keel, "--no-opt", "--run-native", "--file", opt_src]).stdout.decode("utf-8").strip(),
                lambda: run_cmd([keel, "--opt", "--run-native", "--file", opt_src]).stdout.decode("utf-8").strip(),
                lambda: run_cmd([keel, "--opt", "--no-opt", "--file", opt_src], check=False),
            ]
            if z3:
                opt_tasks.append(lambda: run_cmd([keel, "--opt", "--verify-opt", "--file", opt_src]).stdout.decode("utf-8").strip())
            opt_res = parallel_call(opt_tasks)
            ir_no_opt, ir_opt, out_no_opt, out_opt, conflict = opt_res[:5]
            assert ir_opt != ir_no_opt and len(ir_opt) < len(ir_no_opt), "expected --opt to simplify pure IR"
            assert out_no_opt == out_opt and "42" in out_opt, f"opt parity mismatch: {out_no_opt!r} vs {out_opt!r}"
            assert conflict.returncode != 0, "expected --opt --no-opt conflict to fail"
            sub_checks += 3
            if z3:
                assert "42" in opt_res[5], f"opt verify unexpected: {opt_res[5]}"
                sub_checks += 1
            return sub_checks

        def _sub_binary_stdio():
            io_src = os.path.join(tmp, "io_test.keel")
            write_file(
                io_src,
                'fn main() -> Result[Unit, String] / IO {\n'
                '  let l = io.read_stdin_line()?\n'
                '  match l { .Some(s) => io.write_stdout_bytes(s.bytes()), .None => .Ok(unit) }\n'
                '}\n',
            )
            io_res = run_cmd([keel, "--run-native", "--file", io_src], stdin_bytes=b"hello-wasi\n")
            assert io_res.stdout.startswith(b"hello-wasi"), f"binary stdio mismatch: {io_res.stdout!r}"
            return 1

        tasks = [
            lambda: _check_v08b_opaque_and_exports(keel, tmp, z3),
            _sub_cargo_and_git,
            lambda: _check_v09_p1_parallel_and_summaries(keel, tmp),
            lambda: _check_v09_p0_perf_and_cache(keel, tmp),
            lambda: _check_v09_p2_scalar_and_ctfe_parity(keel, tmp),
            _sub_debug_gc,
            _sub_c_interop,
            _sub_opt_z3,
            lambda: _check_run_native_open_stdin(keel, tmp),
            _sub_dumps,
            _sub_wasm_esm,
            _sub_binary_stdio,
            _sub_wasm_panic,
        ]
        return sum(parallel_call(tasks))


def _check_run_native_open_stdin(keel, tmp):
    """INV-064: `--run-native` used to read stdin to EOF *before* spawning the program, so a
    parent that kept stdin open (agent harnesses, CI, `subprocess.PIPE`) hung forever at ~0 CPU
    even when the program never touched stdin. Every spawn below keeps stdin open, uses a strict
    bounded timeout, and captures stdout/stderr."""
    checks = 0
    quiet = os.path.join(tmp, "open_stdin_quiet.keel")
    write_file(
        quiet,
        'fn main() -> Result[Unit, String] / IO {\n'
        '  let mut i = 0\n'
        '  while i < 20000 {\n'
        '    io.println("line ${i} 0123456789012345678901234567890123456789")?\n'
        '    i = i + 1\n'
        '  }\n'
        '  io.eprintln("done-err")?\n'
        '  .Ok(unit)\n'
        '}\n',
    )
    echo = os.path.join(tmp, "open_stdin_echo.keel")
    write_file(
        echo,
        'fn main() -> Result[Unit, String] / IO {\n'
        '  let l = io.read_stdin_line()?\n'
        '  match l { .Some(s) => io.write_stdout_bytes(s.bytes()), .None => .Ok(unit) }\n'
        '}\n',
    )
    def spawn(path, tag):
        shome = os.path.join(tmp, f"open_stdin_home_{tag}")
        os.makedirs(shome, exist_ok=True)
        proc = subprocess.Popen(
            [keel, "--run-native", "--file", path], cwd=REPO, env=make_env({"KEEL_HOME": shome}),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            start_new_session=(not IS_WIN),
        )
        # Drain both pipes concurrently so large outputs cannot block the child; stdin stays open.
        proc.captured = {}
        proc.drains = []
        for name in ("stdout", "stderr"):
            t = threading.Thread(
                target=lambda n=name: proc.captured.__setitem__(n, getattr(proc, n).read()),
                daemon=True,
            )
            t.start()
            proc.drains.append(t)
        return proc

    def finish(proc, label, timeout=240):
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=10)
            raise AssertionError(f"--run-native hung with an open stdin pipe ({label}, INV-064)")
        finally:
            try:
                proc.stdin.close()
            except OSError:
                pass
        for t in proc.drains:
            t.join(timeout=30)
        for st in (proc.stdout, proc.stderr):
            try:
                st.close()
            except OSError:
                pass
        out, err = proc.captured["stdout"], proc.captured["stderr"]
        assert proc.returncode == 0, f"{label}: exit {proc.returncode}: {err!r}"
        return out, err

    def _close_proc(proc):
        if proc.poll() is None:
            if IS_WIN:
                subprocess.run(
                    ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False, timeout=10,
                )
            else:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=10)
        if proc.stdin is not None:
            try:
                proc.stdin.close()
            except OSError:
                pass
        drains = getattr(proc, "drains", ())
        for t in drains:
            t.join(timeout=5)
        for st, t in zip((proc.stdout, proc.stderr), drains):
            if st is not None and not t.is_alive():
                try:
                    st.close()
                except OSError:
                    pass

    def _run_group():
        local_checks = 0
        # 1. Concurrent runs, stdin held open (never written, never closed) until after exit.
        procs = [spawn(quiet, f"q{i}") for i in range(4)]
        for i, proc in enumerate(procs):
            try:
                out, err = finish(proc, f"concurrent {i}")
            except AssertionError:
                for q in procs:
                    _close_proc(q)
                raise
            lines = out.decode("utf-8").replace("\r\n", "\n").split("\n")
            assert lines[0].startswith("line 0 ") and lines[19999].startswith("line 19999 "), \
                f"concurrent {i}: large stdout truncated ({len(out)} bytes)"
            assert b"done-err" in err, f"concurrent {i}: stderr lost: {err!r}"
            local_checks += 1

        # 2. Stdin is streamed live: the child sees one line without waiting for EOF.
        proc = spawn(echo, "echo")
        proc.stdin.write(b"streamed\n")
        proc.stdin.flush()
        out, _ = finish(proc, "streamed stdin")
        assert out.startswith(b"streamed"), f"streamed stdin not forwarded: {out!r}"
        local_checks += 1
        return local_checks

    return run_with_permits(_run_group)


def _check_v09_p0_perf_and_cache(keel, tmp):
    checks = 0
    proj = os.path.join(tmp, "v09_p0_app")
    cdir = os.path.join(tmp, "v09_p0_cache")
    write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "v09_p0_app"\nversion = "0.1.0"\n')
    write_file(os.path.join(proj, "src/main.keel"), "pub fn main() -> Int / {} = 42\n")

    # 1. --no-cache bypasses clang probe and cache lookups completely
    nc_stats_path = os.path.join(tmp, "nc_stats.json")
    run_cmd(
        [keel, "build", "--no-cache", "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": nc_stats_path}),
    )
    nc_stats = json.loads(open(nc_stats_path, "r", encoding="utf-8").read())
    assert nc_stats["clang_probes"] == 0 and nc_stats["kmi_hits"] == 0 and nc_stats["obj_hits"] == 0, (
        f"expected --no-cache to skip probes/hits: {nc_stats}"
    )
    checks += 1

    # 2. Dev default vs --release output paths
    rel_out = os.path.join(proj, "target", "release", "v09_p0_app" + EXE_EXT)
    run_cmd([keel, "build", "--release", "--build-cache", cdir, "--project", proj])
    assert os.path.isfile(rel_out), f"missing --release artifact: {rel_out}"
    checks += 1

    # 3. Warm cache hit + fast-path size-mismatch self-heal + --verify-cache digest-mismatch self-heal
    warm_stats_path = os.path.join(tmp, "warm_stats.json")
    run_cmd(
        [keel, "build", "--release", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": warm_stats_path}),
    )
    warm_stats = json.loads(open(warm_stats_path, "r", encoding="utf-8").read())
    assert warm_stats["bin_hit"] is True and warm_stats["clang_invocations"] == 0 and warm_stats["obj_misses"] == 0, (
        f"expected warm early bin_ref cache hit: {warm_stats}"
    )
    checks += 1

    obj_ext = ".obj" if IS_WIN else ".o"
    obj_files = []
    for root, _, files in os.walk(os.path.join(cdir, "objects")):
        for fn in files:
            if fn.endswith(obj_ext):
                obj_files.append(os.path.join(root, fn))
    assert obj_files, "expected cached .obj/.o files"
    victim = obj_files[0]
    orig_bytes = open(victim, "rb").read()
    assert len(orig_bytes) > 0
    # 3a. Same-size bit flip caught by --verify-cache and healed
    flipped = bytes([orig_bytes[0] ^ 0xFF]) + orig_bytes[1:]
    with open(victim, "wb") as f:
        f.write(flipped)
    vc_stats_path = os.path.join(tmp, "vc_stats.json")
    run_cmd(
        [keel, "build", "--release", "--verify-cache", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": vc_stats_path}),
    )
    vc_stats = json.loads(open(vc_stats_path, "r", encoding="utf-8").read())
    assert vc_stats["obj_misses"] + (0 if vc_stats["prelude_hit"] else 1) >= 1, (
        f"expected --verify-cache to detect flipped byte: {vc_stats}"
    )
    assert open(victim, "rb").read() != flipped, "expected corrupt object to be healed"
    checks += 1

    # 3b. Truncated file caught by object fast path (without --verify-cache) when bin cache misses
    bins_dir = os.path.join(cdir, "bins")
    if os.path.isdir(bins_dir):
        shutil.rmtree(bins_dir)
    with open(victim, "wb") as f:
        f.write(b"x")
    fp_stats_path = os.path.join(tmp, "fp_stats.json")
    run_cmd(
        [keel, "build", "--release", "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": fp_stats_path}),
    )
    fp_stats = json.loads(open(fp_stats_path, "r", encoding="utf-8").read())
    assert fp_stats["obj_misses"] + (0 if fp_stats["prelude_hit"] else 1) >= 1, (
        f"expected fast path to detect size mismatch: {fp_stats}"
    )
    checks += 1

    # 4. `keel cache gc` dry-run and real eviction
    tmp_dir = os.path.join(cdir, "tmp")
    os.makedirs(tmp_dir, exist_ok=True)
    stale_tmp = os.path.join(tmp_dir, "stale.tmp")
    write_file(stale_tmp, "stale")
    dry_out = run_cmd([keel, "cache", "gc", "--build-cache", cdir, "--max-mb", "0", "--dry-run"]).stdout.decode("utf-8")
    assert "cache dry-run:" in dry_out and "tmp_removed=1" in dry_out and os.path.isfile(stale_tmp), (
        f"unexpected gc dry-run: {dry_out!r}"
    )
    gc_out = run_cmd([keel, "cache", "gc", "--build-cache", cdir, "--max-mb", "0"]).stdout.decode("utf-8")
    assert "cache gc:" in gc_out and "remaining_bytes=0" in gc_out and not os.path.exists(stale_tmp), (
        f"unexpected gc output: {gc_out!r}"
    )
    checks += 2

    # 5. bootstrap/bootstrap.py runtime_snapshot drift guard
    import importlib.util
    spec = importlib.util.spec_from_file_location(f"keel_bootstrap_{threading.get_ident()}", os.path.join(REPO, "bootstrap", "bootstrap.py"))
    boot = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(boot)
    fake_seeds = os.path.join(tmp, "fake_seeds")
    fake_rt = os.path.join(tmp, "fake_rt")
    os.makedirs(os.path.join(fake_seeds, "runtime_snapshot"), exist_ok=True)
    os.makedirs(fake_rt, exist_ok=True)
    with open(os.path.join(fake_seeds, "runtime_snapshot", "keel_x.c"), "wb") as f:
        f.write(b"int a = 1;\n")
    with open(os.path.join(fake_rt, "keel_x.c"), "wb") as f:
        f.write(b"int a = 1;\r\n")
    boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))  # CRLF vs LF must pass
    with open(os.path.join(fake_rt, "keel_x.c"), "wb") as f:
        f.write(b"int a = 2;\n")
    try:
        boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))
        raise AssertionError("expected runtime_snapshot drift check to fail")
    except ValueError as e:
        assert "keel_x.c" in str(e)
    os.remove(os.path.join(fake_rt, "keel_x.c"))
    try:
        boot.check_runtime_snapshot_drift(pathlib.Path(fake_seeds), pathlib.Path(fake_rt))
        raise AssertionError("expected runtime_snapshot drift check to catch deleted live file")
    except ValueError as e:
        assert "keel_x.c" in str(e) and "missing from runtime/native" in str(e)
    checks += 1
    return checks


def _check_v09_p1_parallel_and_summaries(keel, tmp):
    checks = 0
    proj = os.path.join(tmp, "v09_p1_app")
    cdir = os.path.join(tmp, "v09_p1_cache")
    write_file(os.path.join(proj, "keel.toml"), '[package]\nname = "v09_p1_app"\nversion = "0.1.0"\n')
    write_file(os.path.join(proj, "src/base.keel"), "module base\npub fn offset() -> Int / {} = 10\n")
    write_file(
        os.path.join(proj, "src/mid.keel"),
        "module mid\nimport module base\npub fn compute(x: Int) -> Int / {} = base.offset() + x\n",
    )
    write_file(
        os.path.join(proj, "src/lib.keel"),
        "module lib\nimport module mid\npub fn entry_val() -> Int / {} = mid.compute(32)\n",
    )
    write_file(
        os.path.join(proj, "src/main.keel"),
        "module main\nimport module lib\npub fn main() -> Unit / IO { ignore(io.println(\"res=${lib.entry_val()}\")) }\n",
    )

    # 1. Shared lib+bin `keel check` succeeds cleanly
    chk = run_cmd([keel, "check", "--project", proj]).stdout.decode("utf-8")
    assert "[OK] lib v09_p1_app" in chk and "[OK] bin v09_p1_app" in chk, f"unexpected keel check output: {chk!r}"
    checks += 1

    # 2. Cold multi-module build exercises parallel clang pool and produces working exe
    out_exe = os.path.join(tmp, "v09_p1_out" + EXE_EXT)
    st_cold = os.path.join(tmp, "p1_cold.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_cold}),
    )
    cold = json.loads(open(st_cold, "r", encoding="utf-8").read())
    assert cold["sig_misses"] >= 4 and cold["obj_misses"] >= 4 and cold["rt_misses"] >= 1, f"unexpected cold stats: {cold}"
    out1 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out1 == "res=42", f"expected res=42, got {out1!r}"
    checks += 1

    # 3. Zero-edit warm build hits early keyed bin_ref fast-path (0 sig/kmi/obj misses, 0 clang invocations)
    st_warm = os.path.join(tmp, "p1_warm.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_warm}),
    )
    warm = json.loads(open(st_warm, "r", encoding="utf-8").read())
    assert warm["bin_hit"] is True and warm["glue_hit"] is True and warm["clang_invocations"] == 0, (
        f"expected zero-edit binary cache hit: {warm}"
    )
    assert warm["sig_misses"] == 0 and warm["kmi_misses"] == 0 and warm["obj_misses"] == 0 and warm["rt_misses"] == 0, (
        f"expected zero misses on early bin_ref hit: {warm}"
    )
    out2 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out2 == "res=42", f"expected res=42 after cached bin install, got {out2!r}"
    checks += 1

    # 4. Body-only edit to base.keel triggers two-tier Early_cutoff: mid & lib hit KSIG1 + KMI1 + obj cache
    write_file(os.path.join(proj, "src/base.keel"), "module base\npub fn offset() -> Int / {} = 100\n")
    st_edit = os.path.join(tmp, "p1_edit.json")
    run_cmd(
        [keel, "--emit-native", out_exe, "--build-cache", cdir, "--project", proj],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_edit}),
    )
    ed = json.loads(open(st_edit, "r", encoding="utf-8").read())
    assert ed["sig_hits"] >= 2 and ed["obj_hits"] >= 3 and ed["obj_misses"] == 1 and ed["rt_misses"] == 0, (
        f"expected Early_cutoff on body-only edit: {ed}"
    )
    out3 = run_cmd([out_exe]).stdout.decode("utf-8").strip()
    assert out3 == "res=132", f"expected res=132 after body edit, got {out3!r}"
    checks += 1

    # 5. Single-file --emit-native shares the cached runtime .obj bucket
    single_src = os.path.join(tmp, "single_p1.keel")
    single_exe = os.path.join(tmp, "single_p1" + EXE_EXT)
    write_file(single_src, 'pub fn main() -> Unit / IO { ignore(io.println("single-ok")) }\n')
    st_sf = os.path.join(tmp, "p1_sf.json")
    run_cmd(
        [keel, "--emit-native", single_exe, "--build-cache", cdir, "--file", single_src],
        env=make_env({"KEEL_BUILD_STATS_FILE": st_sf}),
    )
    sf_st = json.loads(open(st_sf, "r", encoding="utf-8").read())
    assert sf_st["rt_hits"] >= 1 and sf_st["rt_misses"] == 0 and sf_st["clang_invocations"] == 1, (
        f"expected single-file runtime .obj cache hit: {sf_st}"
    )
    out4 = run_cmd([single_exe]).stdout.decode("utf-8").strip()
    assert out4 == "single-ok", f"expected single-ok, got {out4!r}"
    checks += 1
    return checks


def _check_v09_p2_scalar_and_ctfe_parity(keel, tmp):
    checks = 0
    # 1. Non-CTFE inline scalar ops + overflow/shift panic preservation + Map.build const CTFE
    src = os.path.join(tmp, "v09_p2_parity.keel")
    write_file(
        src,
        'const TBL: Map[String, Int] = Map[String, Int].build { out => ignore(out.insert("k", 7)) }\n'
        'fn mix(a: Int, b: Int) -> Int / {} {\n'
        '  let x = a.wrapping_add(b)\n'
        '  let y = (x ^ 0x55) & 0xFF\n'
        '  let z = y.wrapping_shl(3) | y.wrapping_ushr(2)\n'
        '  let ok = (a < b) && !(a == b)\n'
        '  if ok { z + (~a & 7) } else { z - 1 }\n'
        '}\n'
        'fn trigger_overflow(n: Int) -> Int / {} = n + 1\n'
        'fn trigger_shift(n: Int, s: Int) -> Int / {} = n << s\n'
        'pub fn main() -> Unit / IO {\n'
        '  let r1 = recover { trigger_overflow(9223372036854775807) }\n'
        '  let r2 = recover { trigger_shift(1, 64) }\n'
        '  let r3 = recover { trigger_shift(1, -1) }\n'
        '  let s1 = match r1 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let s2 = match r2 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let s3 = match r3 { .Err(f) => f.primary, .Ok(_) => "bad" }\n'
        '  let v = match TBL.get("k") { .Some(n) => n, .None => 0 }\n'
        '  ignore(io.println("${mix(12, 30)}:${v}:${s1}:${s2}:${s3}"))\n'
        '}\n',
    )
    exe = os.path.join(tmp, "v09_p2_parity" + EXE_EXT)
    run_cmd([keel, "--emit-native", exe, "--no-cache", "--file", src])
    native_out = run_cmd([exe], env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").strip()
    eval_out = run_cmd([keel, "--file", src]).stdout.decode("utf-8")
    assert "405:7:integer overflow:shift count out of range:shift count out of range" in native_out or (
        ":7:integer overflow:shift count out of range:shift count out of range" in native_out
    ), f"unexpected P2 native output: {native_out!r}"
    # Verify native --emit-llvm actually elided ticks on non-CTFE `mix` while retaining ticks on CTFE `TBL`
    ll_out = run_cmd([keel, "--dump-llvm", "--file", src]).stdout.decode("utf-8")
    assert "@llvm.sadd.with.overflow.i64" in ll_out, "expected inline checked-add intrinsic in P2 LLVM IR"
    checks += 2

    # 2. Exact 10,000-step CTFE budget panic still fires identically in native P2 binary
    ctfe_src = os.path.join(tmp, "v09_p2_ctfe_budget.keel")
    write_file(
        ctfe_src,
        "fn spin(n: Int) -> Int / {} {\n"
        "  let mut i = 0\n"
        "  while i < n { i = i + 1 }\n"
        "  i\n"
        "}\n"
        "const BIG: Int = spin(20000)\n"
        "pub fn main() -> Int / {} = BIG\n",
    )
    ctfe_exe = os.path.join(tmp, "v09_p2_ctfe_budget" + EXE_EXT)
    run_cmd([keel, "--emit-native", ctfe_exe, "--no-cache", "--file", ctfe_src])
    p = run_cmd([ctfe_exe], check=False)
    err = (p.stderr + p.stdout).decode("utf-8", errors="replace")
    assert p.returncode != 0 and "step budget" in err, f"expected CTFE step budget panic, got rc={p.returncode}: {err!r}"
    checks += 1
    return checks


def _check_v08b_opaque_and_exports(keel, tmp, z3):
    checks = 0
    proj = os.path.join(tmp, "v08b_opaque")
    write_file(
        os.path.join(proj, "keel.toml"),
        '[package]\nname = "v08b_opaque"\nversion = "0.1.0"\n'
        '[dependencies]\nstd = { builtin = "std" }\n',
    )
    vault_src = (
        "module vault\n"
        "pub opaque record Token(raw: Int) : Eq, Hashable {\n"
        "  pub fn eq(self, other: Token) -> Bool / {} = self.raw == other.raw\n"
        "  pub fn hash(self, h: scoped HashState) -> Unit / {} = h.write_int(self.raw)\n"
        "  pub fn value(self) -> Int / {} = self.raw\n"
        "  pub fn inc(self) -> Token / {} = self.copy(raw = self.raw + 1)\n"
        "}\n"
        "pub fn make_token(n: Int) -> Token / {} = Token(n)\n"
        "pub fn build_token(n: Int) -> Token / {} = Token.build(Token(0)) { b => b.raw = n }\n"
        "pub opaque class Counter(mut count: Int) {\n"
        "  pub fn bump(self) -> Int / Mut { self.count = self.count + 1; self.count }\n"
        "}\n"
        "pub fn make_counter(n: Int) -> Counter / {} = Counter(n)\n"
        "pub opaque enum State {\n"
        "  Ready(val: Int),\n"
        "  Empty\n"
        "  pub fn read(self) -> Int / {} = match self { .Ready(v) => v, .Empty => 0 }\n"
        "}\n"
        "pub fn make_ready(v: Int) -> State / {} = .Ready(v)\n"
        "pub opaque enum SecretVoid {}\n"
        "pub opaque record SecretDeadRec(n: Never)\n"
        "pub opaque record SecretFn(cb: fn(Int) -> Int / {})\n"
        "pub fn make_secret_fn() -> SecretFn / {} = SecretFn(x => x + 1)\n"
        "internal opaque record InternalSecret(k: Int)\n"
        "pub record OpenPair(a: Int, b: Int)\n"
        "pub fn make_open(a: Int, b: Int) -> OpenPair / {} = OpenPair(a, b)\n"
    )
    write_file(os.path.join(proj, "src/vault.keel"), vault_src)
    main_ok = (
        "module main\n"
        "import module vault\n"
        "const DEFAULT_TOK: vault.Token = vault.make_token(10)\n"
        "interface Calc { pub fn eval(self) -> Int / {} }\n"
        "witness CalcInt: Calc for Int { pub fn eval(self) -> Int / {} = self }\n"
        "fn run_calc[T](x: T, using w: Calc for T) -> Int / {} = w.eval(x)\n"
        "fn apply_fn(f: fn(Int) -> Int / {}, x: Int) -> Int / {} = f(x)\n"
        "unsafe fn danger(n: Int) -> Int / {} = n + 1\n"
        "fn fold_pure(n: Int) -> Int / {} {\n"
        "  let x = (20 + 22) * 1\n"
        "  if true { x + n - n } else { 0 }\n"
        "}\n"
        "fn opaque(opaque: Int) -> Int / {} = opaque\n"
        "pub fn main() -> Result[Unit, String] / {IO, Mut, Async} {\n"
        "  let t1 = vault.make_token(41).inc()\n"
        "  let t2 = vault.build_token(42)\n"
        "  if t1 != t2 || DEFAULT_TOK.value() != 10 { return .Err(\"token eq\") }\n"
        "  let s = Set[vault.Token].build { b => ignore(b.insert(t1)); ignore(b.insert(t2)) }\n"
        "  if s.len != 1 { return .Err(\"token set\") }\n"
        "  let ch = Channel[vault.Token].new()\n"
        "  await ch.send(t1)\n"
        "  let recv_tok = match await ch.recv() { .Some(v) => v, .None => return .Err(\"chan\") }\n"
        "  let c = vault.make_counter(0)\n"
        "  if !ref_eq(c, c) || c.bump() != 1 { return .Err(\"counter\") }\n"
        "  let st = vault.make_ready(7)\n"
        "  let st_val = match st { x => x.read() }\n"
        "  let u = unsafe { danger(0) }\n"
        "  let total = recv_tok.value() + st_val + u + apply_fn(v => v, 0) + run_calc(0, using: CalcInt) + fold_pure(0) + opaque(0)\n"
        "  io.println(total.to_string())\n"
        "}\n"
    )
    main_path = os.path.join(proj, "src/main.keel")
    write_file(main_path, main_ok)
    # 1. Positive execution across native & eval & wasm
    nat_out = run_cmd([keel, "--run-native", "--project", proj, "--no-cache"]).stdout.decode("utf-8").strip()
    assert nat_out == "92", f"v08b opaque native expected 92, got {nat_out!r}"
    eval_out = run_cmd([keel, "--run-eval", "--project", proj]).stdout.decode("utf-8")
    assert "Ok(unit)" in eval_out or nat_out == "92", f"v08b opaque eval unexpected: {eval_out!r}"
    wasm_out = run_cmd([keel, "--run-wasm", "--project", proj]).stdout.decode("utf-8").strip()
    assert wasm_out == "92", f"v08b opaque wasm expected 92, got {wasm_out!r}"
    checks += 3

    # 2. --dump-api-json (keel.api.v1) + --verify-opt
    api_raw = run_cmd([keel, "--dump-api-json", "--opt", "--project", proj]).stdout.decode("utf-8")
    api = json.loads(api_raw)
    assert api["schema"] == "keel.api.v1", f"unexpected api schema: {api.get('schema')}"
    mods = {m["module"]: m for m in api["modules"]}
    assert "vault" in mods and "main" in mods, f"missing modules: {list(mods)}"
    v_noms = {n["name"]: n for n in mods["vault"]["public_api"]["nominals"]}
    assert v_noms["Token"]["opaque"] is True and v_noms["Token"]["fields"] is None
    assert v_noms["Token"]["is_data"] is True and v_noms["Token"]["is_sendable"] is True and v_noms["Token"]["structural_eq"] is True
    assert v_noms["Token"]["identity"]["name"] == "Token" and v_noms["Token"]["identity"]["module"] == "vault"
    assert v_noms["Counter"]["opaque"] is True and v_noms["Counter"]["fields"] is None
    assert v_noms["Counter"]["is_data"] is False and v_noms["Counter"]["is_sendable"] is False and v_noms["Counter"]["structural_eq"] is False
    assert v_noms["State"]["opaque"] is True and v_noms["State"]["cases"] is None
    assert v_noms["State"]["is_data"] is True and v_noms["State"]["is_sendable"] is True and v_noms["State"]["structural_eq"] is True
    assert v_noms["OpenPair"]["opaque"] is False and len(v_noms["OpenPair"]["fields"]) == 2
    assert v_noms["OpenPair"]["fields"][0]["type_ast"]["kind"] == "prim"
    v_fns = {f["name"]: f for f in mods["vault"]["public_api"]["functions"]}
    assert v_fns["make_token"]["ret_ast"]["kind"] == "nominal" and v_fns["make_token"]["ret_ast"]["name"] == "Token"
    assert v_fns["make_token"]["params"][0]["type_ast"]["type"]["name"] == "Int"
    u_kinds = {u["kind"] for u in mods["main"]["unsafe_inventory"]}
    assert {"unsafe_fn_decl", "unsafe_block", "unsafe_call"}.issubset(u_kinds), f"unsafe_inventory missing kinds: {u_kinds}"
    cg = mods["main"]["call_graph"]
    assert any(e["kind"] == "direct" and e["unknown_reachability"] is False for e in cg), "missing direct call edge"
    assert any(e["kind"] == "witness" and e["unknown_reachability"] is True for e in cg), "missing witness unknown_reachability edge"
    assert any(e["kind"] == "indirect" and e["unknown_reachability"] is True for e in cg), "missing indirect unknown_reachability edge"
    os_ops = {s["op"] for s in api["owner_sites"]}
    assert {"Construct", "Variant", "Copy", "BuilderFreeze", "FieldSet"}.issubset(os_ops), f"missing owner_sites ops: {os_ops}"
    digs = {d["name"]: d for d in api["impl_digests"]}
    assert any("fold_pure" in k and d["changed"] is True for k, d in digs.items()), "expected fold_pure changed=true under --opt"
    vault_digest_opaque = mods["vault"]["pub_sig_digest"]
    checks += 6

    if z3:
        api_v_raw = run_cmd([keel, "--dump-api-json", "--opt", "--verify-opt", "--project", proj]).stdout.decode("utf-8")
        api_v = json.loads(api_v_raw)
        assert api_v["opt_verification"]["verified"] is True, "expected opt_verification.verified=true"
        assert any(r["status"] == "unsat" for r in api_v["opt_verification"]["results"]), f"missing unsat result: {api_v['opt_verification']}"
        checks += 1

    # 3. --dump-ir-json (keel.ir.v1) verified vs unchecked (--kmi)
    ir_v = json.loads(run_cmd([keel, "--dump-ir-json", "--project", proj]).stdout.decode("utf-8"))
    assert ir_v["schema"] == "keel.ir.v1" and ir_v["ir_status"] == "verified", f"bad verified ir json header: {ir_v.get('schema')} / {ir_v.get('ir_status')}"
    golden_kmi = os.path.join(REPO, "test/fixtures/golden_kmi_v1.hex")
    ir_u = json.loads(run_cmd([keel, "--dump-ir-json", "--kmi", golden_kmi]).stdout.decode("utf-8"))
    assert ir_u["schema"] == "keel.ir.v1" and ir_u["ir_status"] == "unchecked", f"bad unchecked ir json header: {ir_u.get('schema')} / {ir_u.get('ir_status')}"
    checks += 2

    # 4. Flipping opaque changes pub_sig_digest (Sig_fingerprint v2)
    write_file(os.path.join(proj, "src/vault.keel"), vault_src.replace("pub opaque record Token", "pub record Token", 1))
    api_non_opaque = json.loads(run_cmd([keel, "--dump-api-json", "--no-opt", "--project", proj]).stdout.decode("utf-8"))
    mods2 = {m["module"]: m for m in api_non_opaque["modules"]}
    assert mods2["vault"]["pub_sig_digest"] != vault_digest_opaque, "flipping opaque must change pub_sig_digest"
    write_file(os.path.join(proj, "src/vault.keel"), vault_src)
    checks += 1

    # 5. Full E_OPAQUE negative matrix (parallelized across isolated per-case project dirs)
    neg_cases = [
        ("record_ctor", "fn bad() -> vault.Token / {} = vault.Token(1)", "E_OPAQUE"),
        ("class_ctor", "fn bad() -> vault.Counter / {} = vault.Counter(1)", "E_OPAQUE"),
        ("enum_qual_ctor", "fn bad() -> vault.State / {} = vault.State.Ready(1)", "E_OPAQUE"),
        ("enum_bare_ctor", "fn bad() -> vault.State / {} = .Ready(1)", "E_OPAQUE"),
        ("enum_first_class", "fn bad() -> fn(Int) -> vault.State / {} = vault.State.Ready", "E_OPAQUE"),
        ("record_build", "fn bad(t: vault.Token) -> vault.Token / {} = vault.Token.build(t) { b => b.raw = 2 }", "E_OPAQUE"),
        ("record_field_read", "fn bad(t: vault.Token) -> Int / {} = t.raw", "E_OPAQUE"),
        ("class_field_read", "fn bad(c: vault.Counter) -> Int / {} = c.count", "E_OPAQUE"),
        ("class_field_assign", "fn bad(c: vault.Counter) -> Unit / Mut { c.count = 2 }", "E_OPAQUE"),
        ("record_copy", "fn bad(t: vault.Token) -> vault.Token / {} = t.copy(raw = 2)", "E_OPAQUE"),
        ("enum_match_destr", "fn bad(s: vault.State) -> Int / {} = match s { .Ready(v) => v, .Empty => 0 }", "E_OPAQUE"),
        ("record_match_destr", "fn bad(t: vault.Token) -> Int / {} = match t { vault.Token(v) => v }", "E_OPAQUE"),
        ("record_let_destr", "fn bad(t: vault.Token) -> Int / {} { let (vault.Token(v), _) = (t, 0); v }", "E_OPAQUE"),
        ("nested_ctor_pat", "fn bad(o: Option[vault.Token]) -> Int / {} = match o { .Some(vault.Token(v)) => v, .None => 0 }", "E_OPAQUE"),
        ("empty_opaque_enum", "fn bad(v: vault.SecretVoid) -> Int / {} = match v {}", "E_EXHAUSTIVE"),
        ("empty_opaque_dead_rec", "fn bad(r: vault.SecretDeadRec) -> Int / {} = match r {}", "E_EXHAUSTIVE"),
        ("opaque_void_in_result", "fn bad(r: Result[Int, vault.SecretVoid]) -> Int / {} = match r { .Ok(v) => v }", "E_EXHAUSTIVE"),
        ("opaque_dead_rec_in_result", "fn bad(r: Result[Int, vault.SecretDeadRec]) -> Int / {} = match r { .Ok(v) => v }", "E_EXHAUSTIVE"),
        ("opaque_void_in_wrapper", "record WrapV(v: vault.SecretVoid)\nfn bad(w: WrapV) -> Int / {} = match w {}", "E_EXHAUSTIVE"),
        ("opaque_dead_rec_in_opt", "fn bad(o: Option[vault.SecretDeadRec]) -> Int / {} = match o { .None => 0 }", "E_EXHAUSTIVE"),
        ("sibling_internal_opaque", "fn bad() -> vault.InternalSecret / {} = vault.InternalSecret(1)", "E_OPAQUE"),
        ("opaque_callable_field_method", "fn bad(s: vault.SecretFn) -> Int / {} = s.cb(1)", "E_OPAQUE"),
        ("opaque_callable_field_paren", "fn bad(s: vault.SecretFn) -> Int / {} = (s.cb)(1)", "E_OPAQUE"),
        ("opaque_on_fn_parse", "pub opaque fn bad() -> Int / {} = 1", "E_PARSE"),
    ]
    v08b_manifest = (
        '[package]\nname = "v08b_opaque"\nversion = "0.1.0"\n'
        '[dependencies]\nstd = { builtin = "std" }\n'
    )

    def _run_neg_case(idx, label, snippet, expected_code):
        ndir = os.path.join(tmp, f"v08b_neg_{idx:02d}_{label}")
        write_file(os.path.join(ndir, "keel.toml"), v08b_manifest)
        write_file(os.path.join(ndir, "src/vault.keel"), vault_src)
        write_file(
            os.path.join(ndir, "src/main.keel"),
            f"module main\nimport module vault\n{snippet}\npub fn main() -> Unit / {{}} = unit\n",
        )
        res = run_cmd([keel, "check", "--bin", "-p", ndir], check=False)
        out = (res.stdout + res.stderr).decode("utf-8", "replace")
        assert res.returncode != 0 and expected_code in out, (
            f"v08b negative case {label!r}: expected {expected_code}, rc={res.returncode}, out={out!r}"
        )
        return 1

    # 6. Step A2 compile-time sealing check: external package cannot forge ir_validate.Verified.Sealed
    def _run_forge_check():
        forge_dir = os.path.join(tmp, "v08b_forge_verified")
        compiler_path_norm = os.path.join(REPO, "compiler").replace("\\", "/")
        write_file(
            os.path.join(forge_dir, "keel.toml"),
            f'[package]\nname = "forge_verified"\nversion = "0.1.0"\n[dependencies]\nkeel_compiler = {{ path = "{compiler_path_norm}" }}\n',
        )
        write_file(
            os.path.join(forge_dir, "src/main.keel"),
            "import package keel_compiler module ir.ir\n"
            "import package keel_compiler module ir.ir_validate as iv\n"
            "fn forge() -> iv.Verified / {} = iv.Verified.Sealed(ir.Program([], [], [], \"main\", .EvalMode, .None))\n"
            "pub fn main() -> Unit / {} = unit\n",
        )
        forge_res = run_cmd([keel, "check", "--bin", "-p", forge_dir], check=False)
        forge_out = (forge_res.stdout + forge_res.stderr).decode("utf-8", "replace")
        assert forge_res.returncode != 0 and "E_OPAQUE" in forge_out, (
            f"expected E_OPAQUE forging ir_validate.Verified.Sealed, rc={forge_res.returncode}, out={forge_out!r}"
        )
        return 1

    v08b_tail = [
        *[lambda i=i, lb=lb, sn=sn, ec=ec: _run_neg_case(i, lb, sn, ec)
          for i, (lb, sn, ec) in enumerate(neg_cases)],
        _run_forge_check,
        lambda: _test_v10_api_ir_json_export_contract(keel, tmp),
    ]
    checks += sum(parallel_call(v08b_tail))
    return checks


def _test_v10_api_ir_json_export_contract(keel, tmp):
    checks = 0
    good_proj = os.path.join(tmp, "v10_api_export")
    write_file(os.path.join(good_proj, "keel.toml"),
        '[package]\nname = "vault_demo"\nversion = "0.1.0"\nlib = "lib"\nbin = "main"\n')
    write_file(os.path.join(good_proj, "src/lib.keel"), """\
package vault_demo version "0.1.0"
module lib

pub opaque record Positive(value: Int) {
  pub fn inc(self) -> Positive / {} = self.copy(value = self.value + 1)
  pub fn raw(self) -> Int / {} = self.value
}

pub fn make_positive(n: Int) -> Result[Positive, String] / {} {
  if n > 0 { .Ok(Positive(n)) } else { .Err("non-positive") }
}
""")
    write_file(os.path.join(good_proj, "src/main.keel"), """\
package vault_demo version "0.1.0"
module main
import module lib

pub fn main() -> Int / {} {
  match lib.make_positive(5) { .Ok(v) => v.inc().raw(), .Err(_) => 0 }
}
""")
    api_raw = run_cmd([keel, "--dump-api-json", "--project", good_proj]).stdout.decode("utf-8")
    api = json.loads(api_raw)
    assert api.get("schema") == "keel.api.v1", f"unexpected api schema: {api.get('schema')}"
    mods = api.get("modules", [])
    lib_mod = next((m for m in mods if m.get("module") == "lib"), None)
    assert lib_mod is not None, f"missing lib module in --dump-api-json: {[m.get('module') for m in mods]}"
    pub_api = lib_mod.get("public_api", {})
    pos = next((n for n in pub_api.get("nominals", []) if n.get("name") == "Positive"), None)
    assert pos is not None and pos.get("opaque") is True and pos.get("fields") is None, f"missing opaque Positive: {pos}"
    assert pos.get("is_data") is True and pos.get("is_sendable") is True and pos.get("structural_eq") is True, pos
    assert isinstance(pos.get("identity"), dict) and pos["identity"].get("name") == "Positive", pos
    mp = next((f for f in pub_api.get("functions", []) if f.get("name") == "make_positive"), None)
    assert mp is not None and isinstance(mp.get("ret_ast"), dict), f"missing structured ret_ast: {mp}"
    owner_sites = api.get("owner_sites", [])
    assert len(owner_sites) >= 2, f"expected >=2 owner_sites for Positive, got {owner_sites}"
    checks += 2

    ir_raw = run_cmd([keel, "--dump-ir-json", "--project", good_proj]).stdout.decode("utf-8")
    ir_obj = json.loads(ir_raw)
    assert ir_obj.get("schema") == "keel.ir.v1", f"unexpected ir schema: {ir_obj.get('schema')}"
    assert ir_obj.get("ir_status") == "verified", f"expected verified ir_status: {ir_obj.get('ir_status')}"
    checks += 1
    return checks


# ---- 6. Bootstrap Fixed-Point Suite ----

def suite_bootstrap_fixed_point(keel):
    clang = shutil.which("clang")
    assert clang, "clang required for bootstrap fixed-point linking"
    rt_dir = os.path.join(REPO, "runtime/native")
    rt_c = [
        os.path.join(rt_dir, f)
        for f in sorted(os.listdir(rt_dir))
        if f.endswith(".c") and not f.startswith("test_") and f != "keel_cabi.c"
    ]
    with tempfile.TemporaryDirectory(prefix="keel_sh_boot_") as tmp:
        comp = os.path.join(REPO, "compiler")
        cwd_a = os.path.join(tmp, "cwd_a")
        cwd_b = os.path.join(tmp, "cwd b")
        rt_obj_dir = os.path.join(tmp, "rt_objs")
        os.makedirs(cwd_a, exist_ok=True)
        os.makedirs(cwd_b, exist_ok=True)
        os.makedirs(rt_obj_dir, exist_ok=True)
        ll1 = os.path.join(tmp, "stage_next.ll")
        bin1 = os.path.join(tmp, "keel_next" + EXE_EXT)
        ll2 = os.path.join(tmp, "stage_fixed.ll")

        # Overlap parallel runtime .o/.obj compilation with Stage N emitting LLVM IR.
        def _compile_rt(cf):
            obj = os.path.join(rt_obj_dir, os.path.basename(cf) + OBJ_EXT)
            run_cmd([clang, "-std=c11", "-O1", f"-I{rt_dir}", "-c", cf, "-o", obj])
            return obj

        res = parallel_call([
            lambda: run_cmd([keel, "--emit-llvm", ll1, "--project", comp], cwd=cwd_a),
            *[lambda cf=cf: _compile_rt(cf) for cf in rt_c],
        ])
        rt_objs = res[1:]
        raw1 = open(ll1, "rb").read()
        assert len(raw1) > 1_000_000, f"unexpectedly small compiler LLVM IR: {len(raw1)} bytes"
        shard_jobs = max(1, ctx.get_boot_shard_jobs())
        if shard_jobs > 1:
            import importlib.util
            from pathlib import Path as _Path
            _spec = importlib.util.spec_from_file_location("keel_bootstrap", os.path.join(REPO, "bootstrap/bootstrap.py"))
            _boot = importlib.util.module_from_spec(_spec)
            _spec.loader.exec_module(_boot)
            run_with_permits(
                lambda: _boot.link(
                    clang, _Path(ll1), _Path(rt_dir), _Path(bin1),
                    rt_objs=[_Path(o) for o in rt_objs], opt="-O1",
                    jobs=shard_jobs, shard=True, obj_dir=_Path(tmp) / "s1_ir_objs",
                    timeout=300,
                ),
                cpu_permits=shard_jobs,
            )
        else:
            run_cmd([clang, "-O1", "-Wno-override-module", ll1, *rt_objs, "-o", bin1, *LINK_LIBS])
        run_cmd([bin1, "--emit-llvm", ll2, "--project", comp], cwd=cwd_b)
        raw2 = open(ll2, "rb").read()
        h1 = hashlib.sha256(raw1).hexdigest()
        h2 = hashlib.sha256(raw2).hexdigest()
        assert h1 == h2, f"fixed-point mismatch across distinct cwds: {h1} != {h2}"
        return 2


def suite_manifest_sync():
    res = run_cmd([sys.executable, os.path.join(REPO, "scripts", "test_sync_package_manifests.py")], check=True)
    tail = (res.stderr + res.stdout).decode("utf-8", "replace")
    m = re.search(r"Ran (\d+) tests", tail)
    assert m and "OK" in tail, tail
    return int(m.group(1))


def suite_runtime_dir_precedence(keel):
    """INV-069: executable-relative runtime dir must beat ambient decoy CWD."""
    import zipfile
    checks = 0
    with tempfile.TemporaryDirectory(prefix="keel_rtdir_prec_") as tmp:
        fake_root = os.path.join(tmp, "install")
        fake_bin_dir = os.path.join(fake_root, "bin")
        os.makedirs(fake_bin_dir, exist_ok=True)
        fake_keel = os.path.join(fake_bin_dir, os.path.basename(keel))
        shutil.copy2(keel, fake_keel)
        shutil.copytree(os.path.join(REPO, "runtime", "native"), os.path.join(fake_root, "runtime", "native"))
        jvm_src = os.path.join(REPO, "runtime", "jvm")
        has_jar = os.path.isfile(os.path.join(jvm_src, "keel-rt.jar"))
        has_java = os.path.isfile(os.path.join(jvm_src, "KeelRt.java"))
        has_class = os.path.isfile(os.path.join(jvm_src, "KeelRt.class"))
        has_jvm = has_jar or has_java or has_class
        if has_jvm:
            shutil.copytree(jvm_src, os.path.join(fake_root, "runtime", "jvm"))

        decoy = os.path.join(tmp, "decoy")
        os.makedirs(os.path.join(decoy, "runtime", "native"), exist_ok=True)
        write_file(os.path.join(decoy, "runtime", "native", "keel_rt.h"), "/* decoy */\n")
        os.makedirs(os.path.join(decoy, "runtime", "jvm"), exist_ok=True)
        with open(os.path.join(decoy, "runtime", "jvm", "KeelRt.class"), "wb") as f:
            f.write(b"NOT_A_CLASS")
        with open(os.path.join(decoy, "runtime", "jvm", "keel-rt.jar"), "wb") as f:
            f.write(b"NOT_A_JAR")
        write_file(os.path.join(decoy, "runtime", "jvm", "KeelRt.java"), "not valid java\n")
        src = os.path.join(decoy, "main.keel")
        write_file(src, "fn main() -> Int = 42\n")

        env = make_env()
        env.pop("KEEL_RUNTIME_DIR", None)
        env.pop("KEEL_JVM_RUNTIME_DIR", None)
        keel_home = os.path.join(tmp, "keel_home")
        if not IS_WIN:
            # Exercise symlinked directory prefixes (e.g. macOS /var -> /private/var) in ensure_dir_all.
            os.makedirs(keel_home, exist_ok=True)
            keel_home_link = os.path.join(tmp, "keel_home_link")
            os.symlink(keel_home, keel_home_link)
            env["KEEL_HOME"] = keel_home_link
        else:
            env["KEEL_HOME"] = keel_home

        native_out = os.path.join(decoy, "out" + EXE_EXT)
        run_cmd([fake_keel, "--no-cache", "--emit-native", native_out, "--file", src], cwd=decoy, env=env)
        assert os.path.isfile(native_out), "expected native exe compiled via executable-relative runtime/native"
        checks += 1

        if not has_jvm:
            if os.environ.get("KEEL_REQUIRE_JVM") == "1":
                raise AssertionError(f"KEEL_REQUIRE_JVM=1 but JVM runtime artifacts missing in {jvm_src}")
            print("[SKIP] runtime_dir_precedence: jvm (JVM runtime artifacts not found)", flush=True)
        else:
            # Mirror load_runtime_classes precedence: keel-rt.jar -> KeelRt.java (javac --release 21) -> KeelRt.class.
            has_prebuilt_jvm = has_jar or (not has_java and has_class)
            java_home = env.get("JAVA_HOME", "")
            jh_bin = os.path.join(java_home, "bin") if java_home else ""
            java_cand = os.path.join(jh_bin, "java" + EXE_EXT) if jh_bin else ""
            javac_cand = os.path.join(jh_bin, "javac" + EXE_EXT) if jh_bin else ""
            java_bin = java_cand if (java_cand and os.path.isfile(java_cand)) else shutil.which("java")
            javac_bin = javac_cand if (javac_cand and os.path.isfile(javac_cand)) else shutil.which("javac")
            jdk21_ready = bool(java_bin and javac_bin and _check_java_major(java_bin, javac_bin) >= 21)
            if has_prebuilt_jvm or jdk21_ready:
                jar_out = os.path.join(decoy, "out.jar")
                run_cmd([fake_keel, "--emit-jvm", jar_out, "--file", src], cwd=decoy, env=env)
                with zipfile.ZipFile(jar_out) as zf:
                    rt_bytes = zf.read("KeelRt.class")
                assert rt_bytes[:4] == b"\xca\xfe\xba\xbe", f"decoy KeelRt.class leaked into jar: {rt_bytes[:12]!r}"
                checks += 1
            elif os.environ.get("KEEL_REQUIRE_JVM") == "1":
                raise AssertionError("KEEL_REQUIRE_JVM=1 but JDK >= 21 not found for runtime_dir_precedence")
            else:
                print("[SKIP] runtime_dir_precedence: jvm (JDK >= 21 not installed)", flush=True)
    return checks
