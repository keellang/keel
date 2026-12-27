#!/usr/bin/env python3
"""End-to-end tests for Post-Core Platform FFI (`extern "C"`)."""

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

IS_WIN = os.name == "nt"
EXE_EXT = ".exe" if IS_WIN else ""
OBJ_EXT = ".obj" if IS_WIN else ".o"
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


C_HELPER_TEMPLATE = r"""
#include <stdint.h>
#include <stddef.h>

static int64_t g_last_val = 0;

void ffi_set_last(int64_t v) {
    g_last_val = v;
}

int64_t ffi_get_last(void) {
    return g_last_val;
}

uint8_t ffi_bool_not(uint8_t b) {
    return b ? 0 : 1;
}

uint8_t ffi_bool_two(void) {
    return 2;
}

int64_t ffi_add_i64(int64_t a, int64_t b) {
    return a + b;
}

double ffi_mul_f64(double a, double b) {
    return a * b;
}

uint32_t ffi_rune_next(uint32_t r) {
    return r + 1;
}

uint32_t ffi_rune_bad(int64_t kind) {
    if (kind == 0) return 0xD800u;
    return 0x110000u;
}

int64_t ffi_str_sum(const char *p, uint64_t len) {
    int64_t acc = (int64_t)len * 1000;
    for (uint64_t i = 0; i < len; ++i) {
        acc += (int64_t)(unsigned char)p[i];
    }
    return acc;
}

int64_t ffi_bytes_sum(const uint8_t *p, uint64_t len) {
    int64_t acc = 0;
    for (uint64_t i = 0; i < len; ++i) {
        acc += (int64_t)p[i] * (int64_t)(i + 1);
    }
    return acc;
}

int64_t ffi_version(void) {
    return %VERSION%;
}
"""


def _run(cmd, cwd=None, env=None, check=True, timeout=180):
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=timeout)
    if check and proc.returncode != 0:
        out = proc.stdout.decode("utf-8", "replace")
        err = proc.stderr.decode("utf-8", "replace")
        raise AssertionError(
            f"command failed ({proc.returncode}): {cmd}\n--- stdout ---\n{out}\n--- stderr ---\n{err}"
        )
    return proc


def _write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def _find_clang():
    c = os.environ.get("KEEL_CLANG") or shutil.which("clang")
    if not c and IS_WIN:
        fb = r"C:\Program Files\LLVM\bin\clang.exe"
        if os.path.isfile(fb):
            c = fb
    assert c, "clang is required for extern FFI tests"
    return c


def _find_archiver(clang):
    cdir = os.path.dirname(os.path.abspath(clang))
    for name in ("llvm-ar.exe", "llvm-ar"):
        cand = os.path.join(cdir, name)
        if os.path.isfile(cand):
            return cand
    return shutil.which("llvm-ar") or shutil.which("ar")


def _archive_name(clang, base):
    proc = _run([clang, "-dumpmachine"])
    triple = proc.stdout.decode("utf-8", "replace").strip().lower()
    if "windows" in triple and "msvc" in triple:
        return f"{base}.lib"
    return f"lib{base}.a"


def _build_helper_archive(clang, ar, c_path, obj_path, archive_path, version):
    _write(c_path, C_HELPER_TEMPLATE.replace("%VERSION%", str(version)))
    _run([clang, "-std=c11", "-O2", "-c", c_path, "-o", obj_path])
    assert ar, "llvm-ar or ar is required for extern FFI archive tests"
    if os.path.exists(archive_path):
        os.remove(archive_path)
    _run([ar, "rcs", archive_path, obj_path])


def _expect_fail(keel, args, expected_sub, env=None, label=""):
    proc = _run([keel, *args], env=env, check=False)
    combined = (proc.stdout + b"\n" + proc.stderr).decode("utf-8", "replace")
    assert proc.returncode != 0, f"expected failure ({label}): {args}\noutput:\n{combined}"
    assert expected_sub in combined, (
        f"expected {expected_sub!r} in failure output ({label}): {args}\noutput:\n{combined}"
    )


def run_extern_ffi_suite(keel, runtime_dir=None):
    keel = os.path.abspath(keel)
    assert os.path.isfile(keel), f"keel binary not found: {keel}"
    rt = os.path.abspath(runtime_dir or os.path.join(REPO, "runtime", "native"))
    clang = _find_clang()
    ar = _find_archiver(clang)
    checks = 0

    with tempfile.TemporaryDirectory(prefix="keel_extern_ffi_") as tmp:
        env = dict(os.environ)
        env["KEEL_JOBS"] = "2"
        env["KEEL_HOME"] = os.path.join(tmp, "keel_home")
        env["KEEL_STD_DIR"] = os.path.join(REPO, "std")
        cache_dir = os.path.join(tmp, "build_cache")
        os.makedirs(env["KEEL_HOME"], exist_ok=True)
        os.makedirs(cache_dir, exist_ok=True)

        # 1. Contextual `extern` keyword remains usable as identifier + syntax dump works.
        ctx_src = os.path.join(tmp, "ctx.keel")
        _write(
            ctx_src,
            'fn main() -> Int / {} {\n'
            '  let extern = 42\n'
            '  extern\n'
            '}\n',
        )
        r = _run([keel, "--file", ctx_src, "--dump-ast"], env=env)
        assert b"extern" in r.stdout
        checks += 1

        decl_src = os.path.join(tmp, "decl_ok.keel")
        _write(
            decl_src,
            'extern "C" fn c_ping(x: Int) -> Int / IO\n'
            'extern "C" {\n'
            '  pub fn c_pong(s: String, b: Bytes) -> Unit / {IO, Mut}\n'
            '}\n'
            'pub fn call_it(x: Int) -> Int / IO = unsafe { c_ping(x) }\n'
            'fn main() -> Unit / IO { ignore(call_it(1)) }\n',
        )
        ast_out = _run([keel, "--file", decl_src, "--dump-ast"], env=env).stdout.decode("utf-8")
        assert "extern" in ast_out.lower()
        ir_out = _run([keel, "--file", decl_src, "--dump-ir"], env=env).stdout.decode("utf-8")
        assert 'extern "C" c_ping' in ir_out and 'extern "C" c_pong' in ir_out
        ir_json = _run([keel, "--file", decl_src, "--dump-ir-json"], env=env).stdout.decode("utf-8")
        assert '"ExternCall"' in ir_json
        checks += 3

        # 2. Audit surface (--dump-api-json) marks pub extern as unsafe and tracks unsafe_inventory.
        api_out = _run([keel, "--file", decl_src, "--dump-api-json"], env=env).stdout.decode("utf-8")
        api = json.loads(api_out)
        api_text = json.dumps(api)
        assert "c_pong" in api_text and "unsafe_fn_decl" in api_text and "unsafe_block" in api_text and "unsafe_call" in api_text, (
            f"missing extern audit entries in --dump-api-json:\n{api_out[:1200]}"
        )
        checks += 1

        # 3. Static rejections.
        neg_cases = [
            ("no_unsafe_call", 'extern "C" fn c_f() -> Int / IO\nfn main() -> Int / IO = c_f()\n', "E_UNSAFE"),
            ("no_unsafe_value", 'extern "C" fn c_f() -> Int / IO\nfn main() -> Unit / IO { let g = c_f; ignore(g) }\n', "E_UNSAFE"),
            ("bad_param_list", 'extern "C" fn c_f(xs: List[Int]) -> Int / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_param_opt", 'extern "C" fn c_f(x: Option[Int]) -> Int / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_param_record", 'record Pt(x: Int, y: Int)\nextern "C" fn c_f(p: Pt) -> Int / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_ret_string", 'extern "C" fn c_f() -> String / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_ret_bytes", 'extern "C" fn c_f() -> Bytes / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_ret_list", 'extern "C" fn c_f() -> List[Int] / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_generic", 'extern "C" fn c_f[T](x: T) -> Int / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_scoped_param", 'extern "C" fn c_f(x: scoped ByteSlice) -> Int / IO\nfn main() -> Unit / IO {}\n', "E_FFI_TYPE"),
            ("bad_eff_omitted", 'extern "C" fn c_f() -> Int\nfn main() -> Unit / IO {}\n', "E_FFI_EFFECT"),
            ("bad_eff_empty", 'extern "C" fn c_f() -> Int / {}\nfn main() -> Unit / IO {}\n', "E_FFI_EFFECT"),
            ("bad_eff_mut_only", 'extern "C" fn c_f() -> Int / Mut\nfn main() -> Unit / IO {}\n', "E_FFI_EFFECT"),
            ("bad_eff_async", 'extern "C" fn c_f() -> Int / {IO, Async}\nfn main() -> Unit / IO {}\n', "E_FFI_EFFECT"),
            ("bad_eff_var", 'extern "C" fn c_f() -> Int / {IO, e}\nfn main() -> Unit / IO {}\n', "E_EFFECT"),
            ("bad_call_in_pure", 'extern "C" fn c_f() -> Int / IO\nfn main() -> Int / {} = unsafe { c_f() }\n', "E_EFFECT"),
            ("bad_call_in_const", 'extern "C" fn c_f() -> Int / IO\nconst X: Int = unsafe { c_f() }\nfn main() -> Int / {} = X\n', "E_"),
            ("bad_abi", 'extern "stdcall" fn c_f() -> Unit / IO\nfn main() -> Unit / IO {}\n', "E_"),
            ("bad_body_eq", 'extern "C" fn c_f() -> Unit / IO = ()\nfn main() -> Unit / IO {}\n', "E_"),
            ("bad_body_block", 'extern "C" fn c_f() -> Unit / IO { () }\nfn main() -> Unit / IO {}\n', "E_"),
            ("bad_block_vis", 'pub extern "C" { fn c_f() -> Unit / IO }\nfn main() -> Unit / IO {}\n', "E_"),
            ("bad_sym_main", 'extern "C" fn main() -> Int / IO\n', "E_FFI_SYMBOL"),
            ("bad_sym_keel", 'extern "C" fn keel_rt_panic() -> Unit / IO\nfn main() -> Unit / IO {}\n', "E_FFI_SYMBOL"),
            ("bad_sym_dunder_keel", 'extern "C" fn __keel_x() -> Unit / IO\nfn main() -> Unit / IO {}\n', "E_FFI_SYMBOL"),
            ("bad_sym_llvm", 'extern "C" fn llvm_trap() -> Unit / IO\nfn main() -> Unit / IO {}\n', "E_FFI_SYMBOL"),
        ]
        for label, code, err_code in neg_cases:
            p = os.path.join(tmp, f"neg_{label}.keel")
            _write(p, code)
            _expect_fail(keel, ["--file", p, "--dump-ir"], err_code, env=env, label=label)
            checks += 1

        # 4. Non-native backend diagnostics (clear E_UNSUPPORTED, never crash).
        _expect_fail(keel, ["--file", decl_src], "E_UNSUPPORTED", env=env, label="eval")
        _expect_fail(keel, ["--file", decl_src, "--dump-wat"], "E_UNSUPPORTED", env=env, label="dump_wat")
        _expect_fail(keel, ["--file", decl_src, "--emit-wasm", os.path.join(tmp, "x.wasm")], "E_UNSUPPORTED", env=env, label="emit_wasm")
        _expect_fail(keel, ["--file", decl_src, "--run-wasm"], "E_UNSUPPORTED", env=env, label="run_wasm")
        _expect_fail(keel, ["--file", decl_src, "--emit-jvm", os.path.join(tmp, "x.jar")], "E_UNSUPPORTED", env=env, label="emit_jvm")
        _expect_fail(keel, ["--file", decl_src, "--emit-clr", os.path.join(tmp, "x.dll")], "E_UNSUPPORTED", env=env, label="emit_clr")
        checks += 6

        # 5. CLI link flag validation.
        _expect_fail(keel, ["--file", decl_src, "--emit-wasm", os.path.join(tmp, "x.wasm"), "--link-lib", "m"], "--link-lib/--link-search", env=env, label="link_on_wasm")
        _expect_fail(keel, ["--file", decl_src, "--emit-native", os.path.join(tmp, "x" + EXE_EXT), "--runtime-dir", rt, "--link-lib", "-bad"], "cannot start with '-'", env=env, label="link_dash")
        _expect_fail(keel, ["--file", decl_src, "--emit-native", os.path.join(tmp, "x" + EXE_EXT), "--runtime-dir", rt, "--link-search", ""], "non-empty", env=env, label="link_empty")
        checks += 3

        # 6. Build C helper library (object + archive).
        lib_dir = os.path.join(tmp, "clib")
        os.makedirs(lib_dir, exist_ok=True)
        c_path = os.path.join(lib_dir, "ffi_helper.c")
        obj_path = os.path.join(lib_dir, "ffi_helper" + OBJ_EXT)
        arc_name = _archive_name(clang, "ffihelper")
        arc_path = os.path.join(lib_dir, arc_name)
        _build_helper_archive(clang, ar, c_path, obj_path, arc_path, version=1)

        # 7. Live single-file native E2E covering all FFI-safe types, slicing, Rune panic recover.
        live_src = os.path.join(tmp, "live_ffi.keel")
        _write(
            live_src,
            'extern "C" {\n'
            '  fn ffi_set_last(v: Int) -> Unit / IO\n'
            '  fn ffi_get_last() -> Int / IO\n'
            '  fn ffi_bool_not(b: Bool) -> Bool / IO\n'
            '  fn ffi_bool_two() -> Bool / IO\n'
            '  fn ffi_add_i64(a: Int, b: Int) -> Int / IO\n'
            '  fn ffi_mul_f64(a: Float, b: Float) -> Float / IO\n'
            '  fn ffi_rune_next(r: Rune) -> Rune / IO\n'
            '  fn ffi_rune_bad(kind: Int) -> Rune / IO\n'
            '  fn ffi_str_sum(s: String) -> Int / IO\n'
            '  fn ffi_bytes_sum(b: Bytes) -> Int / IO\n'
            '  fn ffi_version() -> Int / IO\n'
            '}\n'
            'fn main() -> Unit / IO {\n'
            '  unsafe {\n'
            '    ffi_set_last(-1234567890123)\n'
            '    let last = ffi_get_last()\n'
            '    let bn0 = ffi_bool_not(false)\n'
            '    let bn1 = ffi_bool_not(true)\n'
            '    let b2 = ffi_bool_two()\n'
            '    let sum = ffi_add_i64(-1000000000000, 1000000000042)\n'
            '    let prod = ffi_mul_f64(2.5, 4.5)\n'
            '    let rn = ffi_rune_next(\'A\')\n'
            '    let s_empty = ffi_str_sum("")\n'
            '    let s_utf8 = ffi_str_sum("é")\n'
            '    let b_empty = ffi_bytes_sum(b"")\n'
            '    let full = b"xyzABCD"\n'
            '    let sliced = full[3..<7]\n'
            '    let b_slice = ffi_bytes_sum(sliced)\n'
            '    let ver = ffi_version()\n'
            '    let bad0 = match recover { ffi_rune_bad(0) } { .Err(_) => "panic0", .Ok(_) => "ok0" }\n'
            '    let bad1 = match recover { ffi_rune_bad(1) } { .Err(_) => "panic1", .Ok(_) => "ok1" }\n'
            '    ignore(io.println("last=${last}|bn=${bn0},${bn1}|b2=${b2}|sum=${sum}|prod=${prod}|rn=${rn}|se=${s_empty}|su=${s_utf8}|be=${b_empty}|bs=${b_slice}|ver=${ver}|${bad0}|${bad1}"))\n'
            '  }\n'
            '}\n',
        )
        expected_v1 = "last=-1234567890123|bn=true,false|b2=true|sum=42|prod=11.25|rn=B|se=0|su=2364|be=0|bs=670|ver=1|panic0|panic1"
        live_exe = os.path.join(tmp, "live_ffi" + EXE_EXT)
        _run([
            keel, "--file", live_src, "--emit-native", live_exe,
            "--runtime-dir", rt, "--build-cache", cache_dir,
            "--link-search", lib_dir, "--link-lib", "ffihelper",
        ], env=env)
        out = _run([live_exe], env=env).stdout.decode("utf-8").strip()
        assert out == expected_v1, f"live archive E2E mismatch:\n got: {out!r}\nwant: {expected_v1!r}"
        checks += 1

        # Also test direct object path (--link-lib path/to/ffi_helper.o).
        live_obj_exe = os.path.join(tmp, "live_ffi_obj" + EXE_EXT)
        _run([
            keel, "--file", live_src, "--emit-native", live_obj_exe,
            "--runtime-dir", rt, "--no-cache",
            "--link-lib", obj_path,
        ], env=env)
        out_obj = _run([live_obj_exe], env=env).stdout.decode("utf-8").strip()
        assert out_obj == expected_v1, f"live direct obj E2E mismatch:\n got: {out_obj!r}\nwant: {expected_v1!r}"
        checks += 1

        # Also test --run-native.
        out_run = _run([
            keel, "--file", live_src, "--run-native",
            "--runtime-dir", rt, "--build-cache", cache_dir,
            "--link-search", lib_dir, "--link-lib", "ffihelper",
        ], env=env).stdout.decode("utf-8").strip()
        assert out_run.splitlines()[0] == expected_v1, f"live --run-native mismatch: {out_run!r}"
        checks += 1

        # 8. Multi-module project with keel.toml [native], cross-module pub extern "C", keel test, cache invalidation, --emit-shared skip.
        proj = os.path.join(tmp, "ffi_proj")
        p_native = os.path.join(proj, "native")
        p_src = os.path.join(proj, "src")
        os.makedirs(p_native, exist_ok=True)
        os.makedirs(p_src, exist_ok=True)
        p_c = os.path.join(p_native, "ffi_helper.c")
        p_o = os.path.join(p_native, "ffi_helper" + OBJ_EXT)
        p_a = os.path.join(p_native, arc_name)
        _build_helper_archive(clang, ar, p_c, p_o, p_a, version=1)
        _write(
            os.path.join(proj, "keel.toml"),
            '[package]\nname = "ffi_proj"\nversion = "0.1.0"\nentry = "main"\nlib = "lib"\nsrc_dir = "src"\n\n'
            '[dependencies]\nstd = { builtin = "std" }\n\n'
            '[native]\nlib_dirs = ["native"]\nlibs = ["ffihelper"]\n',
        )
        _write(
            os.path.join(p_src, "ffi.keel"),
            'package ffi_proj version "0.1.0"\nmodule ffi\n'
            'extern "C" {\n'
            '  pub fn ffi_add_i64(a: Int, b: Int) -> Int / IO\n'
            '  pub fn ffi_version() -> Int / IO\n'
            '}\n',
        )
        _write(
            os.path.join(p_src, "lib.keel"),
            'package ffi_proj version "0.1.0"\nmodule lib\n'
            'pub import module ffi\n'
            'pub fn add_two(a: Int, b: Int) -> Int / {} = a + b\n',
        )
        _write(
            os.path.join(p_src, "main.keel"),
            'package ffi_proj version "0.1.0"\nmodule main\n'
            'import module ffi\n'
            'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
            '  unsafe {\n'
            '    let s = ffi.ffi_add_i64(19, 23)\n'
            '    let v = ffi.ffi_version()\n'
            '    io.println("proj=${s}:${v}")\n'
            '  }\n'
            '}\n',
        )
        _write(
            os.path.join(p_src, "ffi_test.keel"),
            'package ffi_proj version "0.1.0"\nmodule ffi_test\n'
            'import module ffi\n'
            'pub fn test_extern_add() -> Unit / IO {\n'
            '  unsafe {\n'
            '    if ffi.ffi_add_i64(20, 22) != 42 { panic("bad add") }\n'
            '  }\n'
            '}\n',
        )
        proj_exe = os.path.join(tmp, "ffi_proj_bin" + EXE_EXT)
        _run([keel, "build", "--project", proj, "--build-cache", cache_dir, "-o", proj_exe], env=env)
        p_out1 = _run([proj_exe], env=env).stdout.decode("utf-8").strip()
        assert p_out1 == "proj=42:1", f"project v1 mismatch: {p_out1!r}"
        checks += 1

        # Rebuild libffihelper.a with version=2 -> cache MUST invalidate!
        _build_helper_archive(clang, ar, p_c, p_o, p_a, version=2)
        _run([keel, "build", "--project", proj, "--build-cache", cache_dir, "-o", proj_exe], env=env)
        p_out2 = _run([proj_exe], env=env).stdout.decode("utf-8").strip()
        assert p_out2 == "proj=42:2", f"project cache invalidation failed: {p_out2!r}"
        checks += 1

        # Project --no-cache build places unit objects before user archives (GNU ld left-to-right link order).
        proj_nc_exe = os.path.join(tmp, "ffi_proj_nocache" + EXE_EXT)
        _run([keel, "build", "--project", proj, "--no-cache", "-o", proj_nc_exe], env=env)
        p_out_nc = _run([proj_nc_exe], env=env).stdout.decode("utf-8").strip()
        assert p_out_nc == "proj=42:2", f"project --no-cache build mismatch: {p_out_nc!r}"
        checks += 1

        # Target-specific linker selection cache invalidation:
        # - On Linux/macOS: adding libffihelper.{so,dylib} beside unchanged libffihelper.a
        #   must invalidate the cache because `-lffihelper` prefers the shared library.
        # - On Windows MSVC: updating ffihelper.lib beside an unchanged decoy libffihelper.a
        #   must invalidate the cache because `-lffihelper` selects ffihelper.lib.
        triple = _run([clang, "-dumpmachine"]).stdout.decode("utf-8", "replace").strip().lower()
        if not IS_WIN:
            sh_ext = ".dylib" if sys.platform == "darwin" else ".so"
            sh_path = os.path.join(p_native, f"libffihelper{sh_ext}")
            sh_c = os.path.join(tmp, "ffi_helper_sh.c")
            _write(sh_c, C_HELPER_TEMPLATE.replace("%VERSION%", "3"))
            sh_flags = ["-dynamiclib", f"-Wl,-install_name,{sh_path}"] if sys.platform == "darwin" else ["-shared"]
            _run([clang, "-std=c11", "-O2", "-fPIC", *sh_flags, sh_c, "-o", sh_path])
            _run([keel, "build", "--project", proj, "--build-cache", cache_dir, "-o", proj_exe], env=env)
            ld_env = dict(env)
            if sys.platform != "darwin":
                prev_ld = ld_env.get("LD_LIBRARY_PATH", "")
                ld_env["LD_LIBRARY_PATH"] = f"{p_native}:{prev_ld}" if prev_ld else p_native
            p_out3 = _run([proj_exe], env=ld_env).stdout.decode("utf-8").strip()
            os.remove(sh_path)
            assert p_out3 == "proj=42:3", f"adding shared lib beside unchanged archive did not invalidate cache: {p_out3!r}"
            checks += 1
        elif "msvc" in triple:
            decoy_a = os.path.join(p_native, "libffihelper.a")
            shutil.copy2(p_a, decoy_a)
            _run([keel, "build", "--project", proj, "--build-cache", cache_dir, "-o", proj_exe], env=env)
            _build_helper_archive(clang, ar, p_c, p_o, p_a, version=3)
            _run([keel, "build", "--project", proj, "--build-cache", cache_dir, "-o", proj_exe], env=env)
            p_out3 = _run([proj_exe], env=env).stdout.decode("utf-8").strip()
            os.remove(decoy_a)
            assert p_out3 == "proj=42:3", f"decoy libffihelper.a masked ffihelper.lib update on MSVC: {p_out3!r}"
            checks += 1

        # keel test picks up [native] automatically.
        t_out = _run([keel, "test", "--project", proj, "--build-cache", cache_dir], env=env).stdout.decode("utf-8")
        assert "1 passed; 0 failed" in t_out, f"keel test failed:\n{t_out}"
        checks += 1

        # --emit-header / --emit-shared skips pub extern "C" cleanly.
        hdr_out = os.path.join(tmp, "ffi_proj.h")
        _run([keel, "--project", proj, "--emit-header", hdr_out, "--c-prefix", "ffip"], env=env)
        hdr_txt = open(hdr_out, "r", encoding="utf-8").read()
        assert "ffip_add_two" in hdr_txt and "ffi_add_i64" not in hdr_txt, f"unexpected header:\n{hdr_txt}"
        checks += 1

        # --emit-static includes supplied .o/.obj via --link-lib and rejects unsupported link flags.
        st_src = os.path.join(tmp, "static_ffi.keel")
        _write(
            st_src,
            'extern "C" fn ffi_add_i64(a: Int, b: Int) -> Int / IO\n'
            'pub fn call_ext_add(a: Int, b: Int) -> Int / IO = unsafe { ffi_add_i64(a, b) }\n',
        )
        st_a = os.path.join(tmp, "libstffi" + (".lib" if ("windows" in triple and "msvc" in triple) else ".a"))
        st_h = os.path.join(tmp, "stffi.h")
        _expect_fail(
            keel,
            ["--file", st_src, "--emit-static", st_a, "--runtime-dir", rt, "--link-lib", "ffihelper"],
            "--emit-static only supports object files",
            env=env,
            label="static_reject_libname",
        )
        _expect_fail(
            keel,
            ["--file", st_src, "--emit-static", st_a, "--runtime-dir", rt, "--link-search", lib_dir],
            "--link-search is not supported with --emit-static",
            env=env,
            label="static_reject_linksearch",
        )
        checks += 2

        _run([
            keel, "--file", st_src, "--emit-static", st_a, "--emit-header", st_h,
            "--c-prefix", "stffi", "--runtime-dir", rt, "--link-lib", obj_path,
        ], env=env)
        host_c = os.path.join(tmp, "stffi_host.c")
        _write(
            host_c,
            '#include <stdio.h>\n#include "stffi.h"\n'
            'int main(void) {\n'
            '  stffi_instance *inst = NULL;\n'
            '  KeelCabiBytes err = { NULL, 0 };\n'
            '  if (stffi_create(&inst, &err) != KEEL_CABI_OK) return 1;\n'
            '  int64_t r = 0;\n'
            '  int32_t rc = stffi_call_ext_add(inst, 17, 25, &r);\n'
            '  stffi_destroy(inst);\n'
            '  if (rc != KEEL_CABI_OK) return 2;\n'
            '  printf("%lld\\n", (long long)r);\n'
            '  return r == 42 ? 0 : 3;\n'
            '}\n',
        )
        host_bin = os.path.join(tmp, "stffi_host" + EXE_EXT)
        sys_libs = ["-lws2_32"] if IS_WIN else ["-lm", "-lpthread"]
        _run([clang, "-std=c11", "-DSTFFI_STATIC", f"-I{tmp}", host_c, st_a, "-o", host_bin, *sys_libs], env=env)
        st_out = _run([host_bin], env=env).stdout.decode("utf-8").strip()
        assert st_out == "42", f"--emit-static with --link-lib helper.o failed: {st_out!r}"
        checks += 1

        # 9. Ambient LIBRARY_PATH / LIB cache invalidation (without explicit lib_dirs / --link-search),
        #    using a relative directory name with verbatim leading/trailing spaces so whitespace trimming would miss.
        amb_rel = "  amb_lib" if IS_WIN else "amb_lib "
        amb_dir = os.path.join(tmp, amb_rel)
        os.makedirs(amb_dir, exist_ok=True)
        amb_c = os.path.join(amb_dir, "ffi_amb.c")
        amb_o = os.path.join(amb_dir, "ffi_amb" + OBJ_EXT)
        amb_a = os.path.join(amb_dir, _archive_name(clang, "ffiamb"))
        _build_helper_archive(clang, ar, amb_c, amb_o, amb_a, version=10)
        amb_proj = os.path.join(tmp, "amb_proj")
        os.makedirs(os.path.join(amb_proj, "src"), exist_ok=True)
        _write(
            os.path.join(amb_proj, "keel.toml"),
            '[package]\nname = "amb_proj"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n'
            '[dependencies]\nstd = { builtin = "std" }\n\n'
            '[native]\nlibs = ["ffiamb"]\n',
        )
        _write(
            os.path.join(amb_proj, "src", "main.keel"),
            'package amb_proj version "0.1.0"\nmodule main\n'
            'extern "C" fn ffi_version() -> Int / IO\n'
            'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
            '  unsafe { io.println("amb=${ffi_version()}") }\n'
            '}\n',
        )
        amb_stats = os.path.join(tmp, "amb_stats.json")
        amb_env = dict(env)
        amb_env["KEEL_BUILD_STATS_FILE"] = amb_stats
        amb_env.setdefault("KEEL_RUNTIME_DIR", os.path.join(REPO, "runtime", "native"))
        amb_env.setdefault("KEEL_STD_DIR", os.path.join(REPO, "std"))
        if "windows" in triple and "msvc" in triple:
            prev_lib = amb_env.get("LIB", "")
            if prev_lib:
                amb_env["LIB"] = f"{amb_rel};{prev_lib}"
            else:
                probe_c = os.path.join(tmp, "sdk_probe.c")
                _write(probe_c, "int main(void){return 0;}\n")
                pr = _run([clang, "-###", probe_c], env=env, check=False)
                pr_err = pr.stderr.decode("utf-8", "replace")
                sdk_lps = [m.group(1).replace("\\\\", "\\") for m in re.finditer(r'"-libpath:([^"]+)"', pr_err)]
                amb_env["LIB"] = ";".join([amb_rel, *sdk_lps])
        else:
            sep = ";" if IS_WIN else ":"
            prev_lp = amb_env.get("LIBRARY_PATH", "")
            amb_env["LIBRARY_PATH"] = f"{amb_rel}{sep}{prev_lp}" if prev_lp else amb_rel
        amb_exe = os.path.join(tmp, "amb_proj_bin" + EXE_EXT)
        _run([keel, "build", "--project", amb_proj, "--build-cache", cache_dir, "-o", amb_exe], cwd=tmp, env=amb_env)
        amb_out1 = _run([amb_exe], env=amb_env).stdout.decode("utf-8").strip()
        assert amb_out1 == "amb=10", f"ambient v10 mismatch: {amb_out1!r}"
        # Repeat unchanged build MUST hit binary cache (proving verbatim whitespace segment resolved to amb_a).
        _run([keel, "build", "--project", amb_proj, "--build-cache", cache_dir, "-o", amb_exe], cwd=tmp, env=amb_env)
        st_warm = json.loads(open(amb_stats, "r", encoding="utf-8").read())
        assert st_warm["bin_hit"] is True, f"expected bin_hit=True on verbatim whitespace LIBRARY_PATH/LIB, got {st_warm}"
        # Rebuild archive in-place inside unchanged LIBRARY_PATH/LIB directory -> cache MUST invalidate.
        _build_helper_archive(clang, ar, amb_c, amb_o, amb_a, version=20)
        _run([keel, "build", "--project", amb_proj, "--build-cache", cache_dir, "-o", amb_exe], cwd=tmp, env=amb_env)
        st_inval = json.loads(open(amb_stats, "r", encoding="utf-8").read())
        assert st_inval["bin_hit"] is False, f"expected bin_hit=False after archive update, got {st_inval}"
        amb_out2 = _run([amb_exe], env=amb_env).stdout.decode("utf-8").strip()
        assert amb_out2 == "amb=20", f"ambient LIBRARY_PATH/LIB cache invalidation failed: {amb_out2!r}"
        checks += 3

        # 10. GNU thin archive (!<thin>\n): rebuilding referenced .o without changing archive bytes MUST NOT serve stale binary.
        thin_dir = os.path.join(tmp, "thin_lib")
        os.makedirs(thin_dir, exist_ok=True)
        thin_c = os.path.join(thin_dir, "ffi_thin.c")
        thin_o = os.path.join(thin_dir, "ffi_thin" + OBJ_EXT)
        thin_a = os.path.join(thin_dir, _archive_name(clang, "ffithin"))
        _write(thin_c, C_HELPER_TEMPLATE.replace("%VERSION%", "101"))
        _run([clang, "-std=c11", "-O2", "-c", thin_c, "-o", thin_o])
        ar_thin = _run([ar, "rcsT", thin_a, thin_o], check=False)
        if ar_thin.returncode == 0 and os.path.isfile(thin_a) and open(thin_a, "rb").read(8) == b"!<thin>\n":
            probe_m = os.path.join(thin_dir, "thin_probe.c")
            probe_exe = os.path.join(thin_dir, "thin_probe" + EXE_EXT)
            _write(probe_m, "long long ffi_version(void); int main(void){return (int)ffi_version();}\n")
            ld_thin = _run([clang, probe_m, thin_a, "-o", probe_exe], check=False)
            if ld_thin.returncode == 0:
                thin_proj = os.path.join(tmp, "thin_proj")
                os.makedirs(os.path.join(thin_proj, "src"), exist_ok=True)
                thin_dir_toml = thin_dir.replace("\\", "/")
                _write(
                    os.path.join(thin_proj, "keel.toml"),
                    '[package]\nname = "thin_proj"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n'
                    '[dependencies]\nstd = { builtin = "std" }\n\n'
                    f'[native]\nlib_dirs = ["{thin_dir_toml}"]\nlibs = ["ffithin"]\n',
                )
                _write(
                    os.path.join(thin_proj, "src", "main.keel"),
                    'package thin_proj version "0.1.0"\nmodule main\n'
                    'extern "C" fn ffi_version() -> Int / IO\n'
                    'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
                    '  unsafe { io.println("thin=${ffi_version()}") }\n'
                    '}\n',
                )
                thin_exe = os.path.join(tmp, "thin_proj_bin" + EXE_EXT)
                _run([keel, "build", "--project", thin_proj, "--build-cache", cache_dir, "-o", thin_exe], env=env)
                thin_out1 = _run([thin_exe], env=env).stdout.decode("utf-8").strip()
                assert thin_out1 == "thin=101", f"thin archive v101 mismatch: {thin_out1!r}"
                thin_bytes_before = open(thin_a, "rb").read()
                # Recompile ONLY thin_o in-place without touching thin_a at all!
                _write(thin_c, C_HELPER_TEMPLATE.replace("%VERSION%", "202"))
                _run([clang, "-std=c11", "-O2", "-c", thin_c, "-o", thin_o])
                assert open(thin_a, "rb").read() == thin_bytes_before
                _run([keel, "build", "--project", thin_proj, "--build-cache", cache_dir, "-o", thin_exe], env=env)
                thin_out2 = _run([thin_exe], env=env).stdout.decode("utf-8").strip()
                assert thin_out2 == "thin=202", f"thin archive member update served stale binary: {thin_out2!r}"
                checks += 2

        # 11. Suffix-independent binary magic check:
        #     - Direct binary object (.o/.obj) hits cache when unchanged and invalidates when recompiled.
        #     - Direct `/path/to/libffiscript.so.1` GNU ld linker script (`INPUT(...)`, non-.so/.a suffix)
        #       is detected by non-binary magic and never serves a stale cached binary when target .a updates.
        obj_proj = os.path.join(tmp, "obj_magic_proj")
        os.makedirs(os.path.join(obj_proj, "src"), exist_ok=True)
        _write(
            os.path.join(obj_proj, "keel.toml"),
            '[package]\nname = "obj_magic_proj"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n'
            '[dependencies]\nstd = { builtin = "std" }\n',
        )
        _write(
            os.path.join(obj_proj, "src", "main.keel"),
            'package obj_magic_proj version "0.1.0"\nmodule main\n'
            'extern "C" fn ffi_version() -> Int / IO\n'
            'pub fn main(args: List[String]) -> Result[Unit, String] / IO {\n'
            '  unsafe { io.println("obj=${ffi_version()}") }\n'
            '}\n',
        )
        om_c = os.path.join(tmp, "ffi_om.c")
        om_o = os.path.join(tmp, "ffi_om" + OBJ_EXT)
        _write(om_c, C_HELPER_TEMPLATE.replace("%VERSION%", "301"))
        _run([clang, "-std=c11", "-O2", "-c", om_c, "-o", om_o])
        om_stats = os.path.join(tmp, "om_stats.json")
        om_env = dict(env, KEEL_BUILD_STATS_FILE=om_stats)
        om_exe = os.path.join(tmp, "om_bin" + EXE_EXT)
        _run([keel, "build", "--project", obj_proj, "--build-cache", cache_dir, "--link-lib", om_o, "-o", om_exe], env=om_env)
        assert _run([om_exe], env=env).stdout.decode("utf-8").strip() == "obj=301"
        _run([keel, "build", "--project", obj_proj, "--build-cache", cache_dir, "--link-lib", om_o, "-o", om_exe], env=om_env)
        assert json.loads(open(om_stats, "r", encoding="utf-8").read())["bin_hit"] is True
        checks += 2

        lds_dir = os.path.join(tmp, "lds_lib")
        os.makedirs(lds_dir, exist_ok=True)
        lds_c = os.path.join(lds_dir, "ffi_lds.c")
        lds_o = os.path.join(lds_dir, "ffi_lds" + OBJ_EXT)
        lds_a = os.path.join(lds_dir, _archive_name(clang, "ffilds_impl"))
        _build_helper_archive(clang, ar, lds_c, lds_o, lds_a, version=301)
        lds_so1 = os.path.join(lds_dir, "libffiscript.so.1")
        lds_a_posix = lds_a.replace("\\", "/")
        _write(lds_so1, f'INPUT("{lds_a_posix}")\n')
        lds_probe_c = os.path.join(lds_dir, "lds_probe.c")
        lds_probe_exe = os.path.join(lds_dir, "lds_probe" + EXE_EXT)
        _write(lds_probe_c, "long long ffi_version(void); int main(void){return (int)ffi_version();}\n")
        if _run([clang, lds_probe_c, lds_so1, "-o", lds_probe_exe], check=False).returncode == 0:
            lds_exe = os.path.join(tmp, "lds_bin" + EXE_EXT)
            _run([keel, "build", "--project", obj_proj, "--build-cache", cache_dir, "--link-lib", lds_so1, "-o", lds_exe], env=om_env)
            assert _run([lds_exe], env=env).stdout.decode("utf-8").strip() == "obj=301"
            lds_script_before = open(lds_so1, "rb").read()
            _build_helper_archive(clang, ar, lds_c, lds_o, lds_a, version=402)
            assert open(lds_so1, "rb").read() == lds_script_before
            _run([keel, "build", "--project", obj_proj, "--build-cache", cache_dir, "--link-lib", lds_so1, "-o", lds_exe], env=om_env)
            assert json.loads(open(om_stats, "r", encoding="utf-8").read())["bin_hit"] is False
            assert _run([lds_exe], env=env).stdout.decode("utf-8").strip() == "obj=402"
            checks += 2

        # Conflicting extern signatures across modules rejected by ir_validate.
        bad_proj = os.path.join(tmp, "bad_conflict_proj")
        os.makedirs(os.path.join(bad_proj, "src"), exist_ok=True)
        _write(os.path.join(bad_proj, "keel.toml"), '[package]\nname = "badc"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n[dependencies]\nstd = { builtin = "std" }\n')
        _write(os.path.join(bad_proj, "src", "a.keel"), 'package badc version "0.1.0"\nmodule a\npub extern "C" fn same_sym(x: Int) -> Int / IO\n')
        _write(os.path.join(bad_proj, "src", "b.keel"), 'package badc version "0.1.0"\nmodule b\npub extern "C" fn same_sym(x: Float) -> Int / IO\n')
        _write(os.path.join(bad_proj, "src", "main.keel"), 'package badc version "0.1.0"\nmodule main\nimport module a\nimport module b\npub fn main(args: List[String]) -> Result[Unit, String] / IO { unsafe { ignore(a.same_sym(1)); ignore(b.same_sym(1.0)); .Ok(()) } }\n')
        _expect_fail(keel, ["--project", bad_proj, "--dump-ir"], "same_sym", env=env, label="conflict_sig")
        checks += 1

        # Invalid [native] manifest cases.
        bad_manifests = [
            ("unknown_key", '[native]\nfoo = ["a"]\n'),
            ("not_array", '[native]\nlibs = "a"\n'),
            ("empty_item", '[native]\nlibs = [""]\n'),
            ("dash_item", '[native]\nlibs = ["-bad"]\n'),
            ("dup_item", '[native]\nlibs = ["a", "a"]\n'),
        ]
        for label, extra in bad_manifests:
            mp = os.path.join(tmp, f"bad_m_{label}")
            os.makedirs(os.path.join(mp, "src"), exist_ok=True)
            _write(os.path.join(mp, "keel.toml"), '[package]\nname = "bm"\nversion = "0.1.0"\nentry = "main"\nsrc_dir = "src"\n\n' + extra)
            _write(os.path.join(mp, "src", "main.keel"), 'package bm version "0.1.0"\nmodule main\npub fn main(args: List[String]) -> Unit / IO {}\n')
            _expect_fail(keel, ["check", "--project", mp], "E_MANIFEST", env=env, label=f"manifest_{label}")
            checks += 1

    return checks


def main():
    ap = argparse.ArgumentParser(description="Run extern \"C\" FFI E2E tests")
    ap.add_argument("--keel", required=True, help="Path to self-hosted keel binary")
    ap.add_argument("--runtime-dir", default=None, help="Path to runtime/native")
    args = ap.parse_args()
    n = run_extern_ffi_suite(args.keel, args.runtime_dir)
    print(f"test_extern_ffi: {n} checks passed")


if __name__ == "__main__":
    main()
