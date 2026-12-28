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
from .backends import _check_java_major, _find_clr_toolchain
from .ctx import (
    _ABSDIFF_OK_SRC,
    _ABSDIFF_SPAN_BASE,
    _ABSDIFF_SPAN_CASES,
    _ABSDIFF_WANT_OK,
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

# ---- 4. 4-Way In-Repo Differential Parity (Ir_eval, Wasm_vm, Node V8, Native LLVM; Playground WASI lives in keellang/keel-playground) ----

def suite_five_way_parity(keel):
    checks = 0
    node = shutil.which("node")
    assert node, "node required for 5-way WASM parity"
    fixtures = [
        ("test/fixtures/e2e_v03.keel", "44", ["sent", "cleanup", "invalid packet", "done"]),
        ("test/fixtures/dogfood_v03.keel", "28", None),
    ]
    with tempfile.TemporaryDirectory(prefix="keel_sh_5way_") as tmp:
        node_script = (
            'import fs from "node:fs"; '
            'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
            'const r = await runKeelWasm(fs.readFileSync(process.argv[1])); '
            'console.log(JSON.stringify(r));'
        )
        def _check_fixture(rel_path, expected_val, expected_trace):
            fpath = os.path.join(REPO, rel_path)
            wasm_path = os.path.join(tmp, os.path.basename(rel_path) + ".wasm")

            def _run_v8():
                run_cmd([keel, "--emit-wasm", wasm_path, "--file", fpath])
                return json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wasm_path]).stdout.decode("utf-8"))

            ev_out, vm_out, nat_out, v8_json = parallel_call([
                lambda: run_cmd([keel, "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-wasm", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([keel, "--run-native", "--file", fpath]).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                _run_v8,
            ])
            assert ev_out == vm_out, f"eval vs wasm_vm mismatch on {rel_path}:\n{ev_out}\n---\n{vm_out}"
            assert nat_out == ev_out, f"native vs eval mismatch on {rel_path}:\n{nat_out}\n---\n{ev_out}"
            assert v8_json["status"] == "ok" and v8_json["value"] == expected_val, f"V8 mismatch on {rel_path}: {v8_json}"
            if expected_trace is not None:
                assert v8_json["trace"] == expected_trace, f"V8 trace mismatch on {rel_path}: {v8_json}"
            return 4

        def _check_abi_v9():
            v3_src = os.path.join(tmp, "abi_v3_ctrl.keel")
            v3_wasm = os.path.join(tmp, "abi_v3_ctrl.wasm")
            v9_wasm = os.path.join(tmp, "abi_v9_bad.wasm")
            write_file(v3_src, "fn main() -> Int = 42\n")
            run_cmd([keel, "--emit-wasm", v3_wasm, "--file", v3_src])
            raw_wasm = open(v3_wasm, "rb").read()
            assert b'"version":3' in raw_wasm, 'expected "version":3 in compiled WASM metadata'
            patched_v9 = raw_wasm.replace(b'"version":3', b'"version":9', 1)
            with open(v9_wasm, "wb") as f:
                f.write(patched_v9)
            js_v9 = run_cmd([node, os.path.join(REPO, "runtime/keel_wasm_host.mjs"), v9_wasm], check=False)
            js_v9_err = js_v9.stderr.decode("utf-8", "replace") + js_v9.stdout.decode("utf-8", "replace")
            assert js_v9.returncode != 0 and "unsupported Keel WASM ABI version" in js_v9_err, (
                f"Node JS host failed to reject WASM ABI v9: rc={js_v9.returncode}, out={js_v9_err!r}"
            )
            return 1

        def _check_fast_guard():
            fast_src = os.path.join(tmp, "fast_guard.keel")
            fast_bin = os.path.join(tmp, "fast_guard" + EXE_EXT)
            write_file(
                fast_src,
                "fn leaf(x: Int) -> Int / {} = x + 1\n"
                "fn main() -> Unit / IO {\n"
                "  let v = match recover { leaf(41) } { .Ok(v) => v, .Err(_) => -1 }\n"
                "  ignore(io.println(v.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", fast_bin, "--opt", "--no-cache", "--file", fast_src])
            fg_norm_cwd = os.path.join(tmp, "fg_norm")
            fg_d1_cwd = os.path.join(tmp, "fg_depth1")
            fg_prof_cwd = os.path.join(tmp, "fg_prof")
            for d in (fg_norm_cwd, fg_d1_cwd, fg_prof_cwd):
                os.makedirs(d, exist_ok=True)
            prof_path = os.path.join(fg_prof_cwd, "fast_guard_prof.json")
            out_norm, out_depth1, _ = parallel_call([
                lambda: run_cmd([fast_bin], cwd=fg_norm_cwd).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([fast_bin], cwd=fg_d1_cwd, env=make_env({"KEEL_RT_MAX_CALL_DEPTH": "1"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([fast_bin], cwd=fg_prof_cwd, env=make_env({"KEEL_RT_PROFILE": prof_path, "KEEL_RT_PROFILE_FORMAT": "summary"})),
            ])
            assert out_norm == "42", f"fast_guard normal expected '42', got {out_norm!r}"
            assert out_depth1 == "-1", f"fast_guard depth=1 expected '-1', got {out_depth1!r}"
            prof_json = json.loads(open(prof_path, "r", encoding="utf-8").read())
            assert any("leaf" in fn_rec.get("name", "") and fn_rec.get("calls", 0) >= 1 for fn_rec in prof_json.get("functions", [])), (
                f"KEEL_RT_PROFILE missed fastcc leaf function: {prof_json.get('functions')}"
            )
            return 3

        def _check_stdin_cap():
            stdin_src = os.path.join(tmp, "stdin_line_cap.keel")
            stdin_wasm = os.path.join(tmp, "stdin_line_cap.wasm")
            write_file(
                stdin_src,
                'fn main() -> Int / IO = match io.read_stdin_line() { .Err("io error") => 1, _ => 0 }\n',
            )
            run_cmd([keel, "--emit-wasm", stdin_wasm, "--file", stdin_src])
            cap_script = (
                'import fs from "node:fs"; '
                'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
                'const big = new Uint8Array(16 * 1024 * 1024 + 64); big.fill(65); '
                'const r = await runKeelWasm(fs.readFileSync(process.argv[1]), { stdin: big }); '
                'console.log(JSON.stringify(r));'
            )
            cap_json = json.loads(run_cmd([node, "--input-type=module", "-e", cap_script, stdin_wasm]).stdout.decode("utf-8"))
            assert cap_json["status"] == "ok" and cap_json["value"] == "1", f"JS host read_stdin_line cap failed: {cap_json}"
            return 1

        def _check_wasm_wave3_v8():
            w3_src = os.path.join(tmp, "wasm_wave3_v8.keel")
            w3_wasm = os.path.join(tmp, "wasm_wave3_v8.wasm")
            write_file(
                w3_src,
                "record Pair(a: Float, b: Int)\n"
                "fn rotr64(x: Int, k: Int) -> Int = (x >>> k) | (x << (64 - k))\n"
                "fn push_two(ml: MutList[Int], a: Int, b: Int) -> Unit / Mut { ml.push(a); ml.push(b) }\n"
                "fn pop_one(ml: MutList[Int]) -> (Int, Int) / Mut { let x = match ml.pop() { .Some(v) => v, .None => -1 }; (x, ml.len) }\n"
                "fn heap_flow(n: Int) -> Int / Mut {\n"
                "  let ml = MutList[Int].new()\n"
                "  push_two(ml, n, rotr64(n, 17))\n"
                "  let (a, l1) = pop_one(ml)\n"
                "  let (b, l2) = pop_one(ml)\n"
                "  let (c, l3) = pop_one(ml)\n"
                "  (a ^ b) + l1 * 100 + l2 * 10 + c + l3\n"
                "}\n"
                "enum Tree { Leaf(v: Int), Node(l: Tree, r: Tree) }\n"
                "fn deep_tree(d: Int) -> Int / {} {\n"
                "  if d <= 0 { return 1 }\n"
                "  if d == 150 { panic(\"boom150\") }\n"
                "  1 + deep_tree(d - 1)\n"
                "}\n"
                "fn deep_sum(d: Int) -> Int / {} = if d <= 0 { 0 } else { 1 + deep_sum(d - 1) }\n"
                "fn main() -> (Int, Int, String, Bool, Int, Int, String) / Mut {\n"
                "  let hf = heap_flow(0x123456789abcdef0)\n"
                "  let ds = deep_sum(340)\n"
                "  let rec_msg = match recover { deep_tree(320) } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let nan = 0.0 / 0.0\n"
                "  let p = Pair(nan, 1)\n"
                "  let nan_ok = !(p == p)\n"
                "  let mm = MutMap[String, Int].new()\n"
                "  ignore(mm.insert(\"k1\", 10))\n"
                "  ignore(mm.insert(\"k2\", 20))\n"
                "  let snap = mm.snapshot()\n"
                "  ignore(mm.insert(\"k1\", 99))\n"
                "  ignore(mm.remove(\"k2\"))\n"
                "  let outer = MutSet[Map[String, Int]].new()\n"
                "  ignore(outer.insert(snap))\n"
                "  let has_snap = if outer.contains(snap) { 1 } else { 0 }\n"
                "  let s_val = match snap.get(\"k1\") { .Some(v) => v, .None => -1 }\n"
                "  let utf = Bytes.build { b => b.push_string(\"hi\"); b.push_string(\"雪🚀\") }\n"
                "  let dec = match utf.to_string() { .Ok(s) => \"${s}:${s.runes().len}\", .Err(e) => e }\n"
                "  (hf, ds, rec_msg, nan_ok, s_val + has_snap, mm.len, dec)\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", w3_wasm, "--file", w3_src])
            ev_out = run_cmd([keel, "--file", w3_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            v8_json = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, w3_wasm]).stdout.decode("utf-8"))
            assert v8_json["status"] == "ok" and f"value: {v8_json['value']}\ntrace: []" == ev_out, (
                f"Wave 3 V8 mismatch: {v8_json} vs {ev_out}"
            )
            d5_script = (
                'import fs from "node:fs"; '
                'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
                'const r = await runKeelWasm(fs.readFileSync(process.argv[1]), { maxCallDepth: 5 }); '
                'console.log(JSON.stringify(r));'
            )
            d5_json = json.loads(run_cmd([node, "--input-type=module", "-e", d5_script, w3_wasm]).stdout.decode("utf-8"))
            assert d5_json["status"] == "panic" and "stack overflow" in d5_json["failure"]["primary"], (
                f"expected maxCallDepth=5 stack overflow even with fastExec: {d5_json}"
            )
            # Regression: OP_CALL_DIRECT_FAST deopt into runSyncVM must push frames iteratively (no JS RangeError).
            deep_src = os.path.join(tmp, "wasm_wave3_deep_fast.keel")
            deep_wasm = os.path.join(tmp, "wasm_wave3_deep_fast.wasm")
            write_file(
                deep_src,
                "fn deep_sum(d: Int) -> Int / {} = if d <= 0 { 0 } else { 1 + deep_sum(d - 1) }\n"
                "fn main() -> (Int, String) / {} {\n"
                "  let s = deep_sum(2000)\n"
                "  let ov = match recover { deep_sum(5000) } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  (s, ov)\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", deep_wasm, "--file", deep_src])
            deep_json = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, deep_wasm]).stdout.decode("utf-8"))
            assert deep_json["status"] == "ok" and deep_json["value"] == '(2000, "stack overflow")', (
                f"deep fastExec recursion mismatch: {deep_json}"
            )
            return 3

        def _check_native_wave3_guards():
            nw3_src = os.path.join(tmp, "native_wave3_guard.keel")
            nw3_bin = os.path.join(tmp, "native_wave3_guard" + EXE_EXT)
            write_file(
                nw3_src,
                "enum Tree { Leaf(v: Int), Node(l: Tree, r: Tree, tag: Int) }\n"
                "fn make_tree(d: Int, seed: Int) -> Tree / {} =\n"
                "  if d <= 0 { .Leaf(seed & 255) }\n"
                "  else { .Node(make_tree(d - 1, seed + 1), make_tree(d - 1, seed + 2), d) }\n"
                "fn sum_tree(t: Tree) -> Int / {} = match t {\n"
                "  .Leaf(v) => v,\n"
                "  .Node(l, r, tag) => sum_tree(l) + sum_tree(r) + tag\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  let res = match recover {\n"
                "    let t = make_tree(3, 10)\n"
                "    let xs = [t, .Leaf(5)]\n"
                "    let g0 = match xs.get(0) { .Some(tr) => sum_tree(tr), .None => -1 }\n"
                "    let g2 = match xs.get(2) { .Some(_) => -99, .None => 7 }\n"
                "    let rlen = \"hello_雪🚀_world_123456789\".runes().len\n"
                "    g0 + g2 + rlen\n"
                "  } { .Ok(v) => v, .Err(_) => -1 }\n"
                "  ignore(io.println(res.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", nw3_bin, "--opt", "--no-cache", "--file", nw3_src])
            c_norm = os.path.join(tmp, "nw3_norm")
            c_d2 = os.path.join(tmp, "nw3_d2")
            c_prof = os.path.join(tmp, "nw3_prof")
            c_gcs = os.path.join(tmp, "nw3_gcs")
            for d in (c_norm, c_d2, c_prof, c_gcs):
                os.makedirs(d, exist_ok=True)
            prof_p = os.path.join(c_prof, "nw3_prof.json")
            out_n, out_d2, _, out_gcs = parallel_call([
                lambda: run_cmd([nw3_bin], cwd=c_norm).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([nw3_bin], cwd=c_d2, env=make_env({"KEEL_RT_MAX_CALL_DEPTH": "2"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
                lambda: run_cmd([nw3_bin], cwd=c_prof, env=make_env({"KEEL_RT_PROFILE": prof_p, "KEEL_RT_PROFILE_FORMAT": "summary"})),
                lambda: run_cmd([nw3_bin], cwd=c_gcs, env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").replace("\r\n", "\n").strip(),
            ])
            assert out_n == "158", f"native_wave3_guard normal expected '158', got {out_n!r}"
            assert out_d2 == "-1", f"native_wave3_guard depth=2 expected '-1', got {out_d2!r}"
            assert out_gcs == "158", f"native_wave3_guard KEEL_GC_STRESS=1 expected '158', got {out_gcs!r}"
            p_json = json.loads(open(prof_p, "r", encoding="utf-8").read())
            assert any("make_tree" in fn_rec.get("name", "") and fn_rec.get("calls", 0) >= 15 for fn_rec in p_json.get("functions", [])), (
                f"KEEL_RT_PROFILE missed direct sync unbox make_tree calls: {p_json.get('functions')}"
            )
            return 4

        def _check_wasm_sync_jit():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            jit_src = os.path.join(tmp, "wasm_sync_jit_edge.keel")
            jit_wasm = os.path.join(tmp, "wasm_sync_jit_edge.wasm")
            write_file(
                jit_src,
                "fn neg_sub(x: Int) -> Int / {} { let y = x - (-1); y - (-5) }\n"
                "fn boom(n: Int) -> Int / {} = if n <= 0 { panic(\"jb\") } else { 1 + boom(n - 1) }\n"
                "fn deep_rec(n: Int) -> Int / {} = if n <= 0 { 0 } else { 1 + deep_rec(n - 1) }\n"
                "fn make_add(k: Int) -> fn(Int) -> Int / {} = { x => x + k }\n"
                "fn call_ind(f: fn(Int) -> Int / {}, x: Int) -> Int / {} = f(x)\n"
                "fn main() -> Int / Mut {\n"
                "  let add5 = make_add(5)\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < 64 {\n"
                "    s = s + neg_sub(i) + call_ind(add5, i)\n"
                "    s = s + match recover { boom(4) } { .Ok(v) => v, .Err(_) => 7 }\n"
                "    i = i + 1\n"
                "  }\n"
                "  let d = deep_rec(180)\n"
                "  let db = match recover { boom(150) } { .Ok(v) => v, .Err(_) => 321 }\n"
                "  s + d + db\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", jit_wasm, "--opt", "--no-cache", "--file", jit_src])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit = json.loads(run_cmd([node, host, jit_wasm]).stdout.decode("utf-8"))
            r_no = json.loads(run_cmd([node, host, jit_wasm], env=make_env({"KEEL_WASM_NO_JIT": "1"})).stdout.decode("utf-8"))
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"WASM JIT status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"WASM JIT vs NO_JIT value mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_wasm_async_jit():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            asrc = os.path.join(tmp, "wasm_async_jit_edge.keel")
            awasm = os.path.join(tmp, "wasm_async_jit_edge.wasm")
            write_file(
                asrc,
                "import package std\n"
                "fn mix(x: Int) -> Int / {} { let mut z = x.wrapping_add(-7046029254386353131); z = (z ^ (z >>> 30)).wrapping_mul(-4658895280553007687); z ^ (z >>> 31) }\n"
                "fn worker(ch: Channel[Int], mu: Mutex[Int], done: Atomic[Int], id: Int, n: Int) -> Int / {Async, Mut} {\n"
                "  let mut i = 0\n"
                "  let mut acc = 0\n"
                "  while i < n {\n"
                "    let v = mix(id * 1000 + i)\n"
                "    await ch.send(v)\n"
                "    if (i & 7) == 0 { mu.with_lock { g => g.set(g.get().wrapping_add(1)) } }\n"
                "    acc = acc ^ (i * 3 + 1)\n"
                "    i = i + 1\n"
                "  }\n"
                "  if done.fetch_add(1) + 1 == 2 { ch.close() }\n"
                "  acc\n"
                "}\n"
                "fn main() -> Int / {Async, Mut} {\n"
                "  let mut total = 0\n"
                "  let mut r = 0\n"
                "  while r < 4 {\n"
                "    let ch = Channel[Int].new()\n"
                "    let mu = Mutex[Int].new(0)\n"
                "    let done = Atomic[Int].new(0)\n"
                "    let p0 = await async.spawn { await worker(ch, mu, done, 0, 24) }\n"
                "    let p1 = await async.spawn { await worker(ch, mu, done, 1, 24) }\n"
                "    let mut rx = 0\n"
                "    let mut open = true\n"
                "    while open {\n"
                "      match await ch.recv() {\n"
                "        .Some(v) => { rx = rx ^ v },\n"
                "        .None => { open = false }\n"
                "      }\n"
                "    }\n"
                "    let a0 = match await p0.join() { .Ok(v) => v, .Err(f) => panic(f.primary) }\n"
                "    let a1 = match await p1.join() { .Ok(v) => v, .Err(f) => panic(f.primary) }\n"
                "    let mc = mu.with_lock { g => g.get() }\n"
                "    let cv = match recover { await async.scope { _ => let _x = await async.spawn { defer { ignore(done.fetch_add(10)) }; let g = Channel[Int].new(); ignore(await g.recv()) }; panic(\"cx\") } } { .Ok(_) => 0, .Err(_) => done.load() }\n"
                "    let eq_ok = if a0 == a1 { 1 } else { 2 }\n"
                "    total = total ^ rx ^ a0 ^ a1 ^ mc ^ cv ^ eq_ok\n"
                "    r = r + 1\n"
                "  }\n"
                "  total\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", awasm, "--opt", "--no-cache", "--file", asrc])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit_p = run_cmd([node, host, awasm], env=make_env({"KEEL_WASM_ASYNC_JIT_TRACE": "1"}))
            r_no_p = run_cmd([node, host, awasm], env=make_env({"KEEL_WASM_NO_JIT": "1", "KEEL_WASM_ASYNC_JIT_TRACE": "1"}))
            r_jit = json.loads(r_jit_p.stdout.decode("utf-8"))
            r_no = json.loads(r_no_p.stdout.decode("utf-8"))
            jit_err = r_jit_p.stderr.decode("utf-8", errors="replace")
            no_err = r_no_p.stderr.decode("utf-8", errors="replace")
            jit_hits = [ln.split("=", 1)[1] for ln in jit_err.splitlines() if ln.startswith("KEEL_ASYNC_JIT_HITS=")]
            no_hits = [ln.split("=", 1)[1] for ln in no_err.splitlines() if ln.startswith("KEEL_ASYNC_JIT_HITS=")]
            assert jit_hits and any("worker" in h for h in json.loads(jit_hits[-1])), f"expected worker to enter async JIT, got {jit_hits}"
            assert no_hits and json.loads(no_hits[-1]) == [], f"expected zero async JIT hits with NO_JIT=1, got {no_hits}"
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"WASM Async JIT status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"WASM Async JIT vs NO_JIT mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_wasm_chan_quantum():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            csrc = os.path.join(tmp, "wasm_chan_quantum.keel")
            cwasm = os.path.join(tmp, "wasm_chan_quantum.wasm")
            write_file(
                csrc,
                "import package std\n"
                "fn sender(ch: Channel[Int], tr: Channel[Int], id: Int, n: Int) -> Unit / {Async, Mut} {\n"
                "  let mut i = 0\n"
                "  while i < n {\n"
                "    await ch.send(id * 1000 + i)\n"
                "    await tr.send(id)\n"
                "    i = i + 1\n"
                "  }\n"
                "}\n"
                "fn main() -> Int / {Async, Mut} {\n"
                "  let ch = Channel[Int].new()\n"
                "  let tr = Channel[Int].new()\n"
                "  let t1 = await async.spawn { await sender(ch, tr, 1, 40) }\n"
                "  let t2 = await async.spawn { await sender(ch, tr, 2, 40) }\n"
                "  ignore(await t1.join())\n"
                "  ignore(await t2.join())\n"
                "  ch.close()\n"
                "  tr.close()\n"
                "  let mut switches = 0\n"
                "  let mut prev = 0\n"
                "  while true {\n"
                "    match await tr.recv() {\n"
                "      .Some(id) => { if prev != 0 && id != prev { switches = switches + 1 }; prev = id },\n"
                "      .None => break\n"
                "    }\n"
                "  }\n"
                "  if switches < 6 { panic(\"fairness starvation\") }\n"
                "  let mut got = 0\n"
                "  let mut sum = 0\n"
                "  while true {\n"
                "    match await ch.recv() { .Some(v) => { got = got + 1; sum = sum + v }, .None => break }\n"
                "  }\n"
                "  if got != 80 { panic(\"lost messages\") }\n"
                "  let q = Channel[Int].new()\n"
                "  let mut k = 0\n"
                "  while k < 200 { await q.send(k); k = k + 1 }\n"
                "  let steps = Atomic[Int].new(0)\n"
                "  let defers = Atomic[Int].new(0)\n"
                "  let _ = recover {\n"
                "    await async.scope { _ =>\n"
                "      let ct = await async.spawn {\n"
                "        defer { ignore(defers.fetch_add(1)) }\n"
                "        let mut j = 0\n"
                "        while j < 200 {\n"
                "          match await q.recv() { .Some(_) => ignore(steps.fetch_add(1)), .None => break }\n"
                "          j = j + 1\n"
                "        }\n"
                "      }\n"
                "      let yc = Channel[Int].new()\n"
                "      await yc.send(1)\n"
                "      ignore(await yc.recv())\n"
                "      ct.cancel()\n"
                "      ignore(await ct.join())\n"
                "      0\n"
                "    }\n"
                "  }\n"
                "  if defers.load() != 1 || steps.load() > 16 { panic(\"cancel bound violated\") }\n"
                "  (sum & 65535) ^ (switches * 1000) ^ (steps.load() * 17) ^ defers.load()\n"
                "}\n",
            )
            run_cmd([keel, "--emit-wasm", cwasm, "--opt", "--no-cache", "--file", csrc])
            host = os.path.join(REPO, "runtime/keel_wasm_host.mjs")
            r_jit = json.loads(run_cmd([node, host, cwasm]).stdout.decode("utf-8"))
            r_no = json.loads(run_cmd([node, host, cwasm], env=make_env({"KEEL_WASM_NO_JIT": "1"})).stdout.decode("utf-8"))
            assert r_jit["status"] == "ok" and r_no["status"] == "ok", f"chan quantum status mismatch: {r_jit} vs {r_no}"
            assert r_jit["value"] == r_no["value"], f"chan quantum JIT vs NO_JIT mismatch: {r_jit} vs {r_no}"
            return 2

        def _check_worker_nursery_growth():
            wg_src = os.path.join(tmp, "worker_nursery_grow.keel")
            wg_bin = os.path.join(tmp, "worker_nursery_grow" + EXE_EXT)
            write_file(
                wg_src,
                "fn work(seed: Int) -> Int / {} {\n"
                "  let bs = Bytes.build { out =>\n"
                "    let mut i = 0\n"
                "    while i < 300000 { out.push_byte((seed + i) & 255); i = i + 1 }\n"
                "  }\n"
                "  let xs = List[List[Int]].build { lb =>\n"
                "    let mut i = 0\n"
                "    while i < 1500 {\n"
                "      lb.push([seed + i, bs.byte_at(i)])\n"
                "      i = i + 1\n"
                "    }\n"
                "  }\n"
                "  xs.len + bs.byte_at(299999)\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  let seeds = [1, 2, 3, 4, 5, 6, 7, 8]\n"
                "  let a = par.map(seeds, x => work(x))\n"
                "  let b = par.map(seeds, x => work(x + 10))\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < a.len {\n"
                "    s = s + match a.get(i) { .Some(v) => v, .None => 0 }\n"
                "    s = s + match b.get(i) { .Some(v) => v, .None => 0 }\n"
                "    i = i + 1\n"
                "  }\n"
                "  ignore(io.println(s.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", wg_bin, "--opt", "--no-cache", "--file", wg_src])
            c1 = os.path.join(tmp, "wg_shadow")
            c2 = os.path.join(tmp, "wg_small")
            os.makedirs(c1, exist_ok=True)
            os.makedirs(c2, exist_ok=True)
            o1, o2 = parallel_call([
                lambda: run_cmd([wg_bin], cwd=c1, env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([wg_bin], cwd=c2, env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_NURSERY_BYTES": "131072"})).stdout.decode("utf-8").strip(),
            ])
            assert o1 == o2 and o1 != "", f"worker nursery growth mismatch: {o1!r} vs {o2!r}"
            return 2

        def _check_par_skew_and_probe():
            ps_src = os.path.join(tmp, "par_skew_probe.keel")
            ps_bin = os.path.join(tmp, "par_skew_probe" + EXE_EXT)
            write_file(
                ps_src,
                "fn burn(seed: Int, iters: Int) -> Int / {} {\n"
                "  let mut z = seed.wrapping_add(-7046029254386353131)\n"
                "  let mut i = 0\n"
                "  while i < iters {\n"
                "    z = (z ^ (z >>> 30)).wrapping_mul(-4658895280553007687)\n"
                "    z = (z ^ (z >>> 27)).wrapping_mul(-7723592293110705685)\n"
                "    z = z ^ (z >>> 31)\n"
                "    i = i + 1\n"
                "  }\n"
                "  z\n"
                "}\n"
                "fn sum_list(xs: List[Int]) -> Int / {} {\n"
                "  let mut s = 0\n"
                "  let mut i = 0\n"
                "  while i < xs.len {\n"
                "    s = s.wrapping_add(xs[i])\n"
                "    i = i + 1\n"
                "  }\n"
                "  s\n"
                "}\n"
                "fn main() -> Unit / IO {\n"
                "  // 1. Front/middle/back skew + adaptive chunking\n"
                "  let idxs = List[Int].build { b => let mut i = 0; while i < 256 { b.push(i); i = i + 1 } }\n"
                "  let front = par.map(idxs, i => burn(i, if i < 4 { 4096 } else { 16 }))\n"
                "  let mid = par.map(idxs, i => burn(i, if i >= 126 && i < 130 { 4096 } else { 16 }))\n"
                "  let back = par.map(idxs, i => burn(i, if i >= 252 { 4096 } else { 16 }))\n"
                "  let mut ref_f = 0\n"
                "  let mut ref_m = 0\n"
                "  let mut ref_b = 0\n"
                "  let mut i = 0\n"
                "  while i < 256 {\n"
                "    ref_f = ref_f.wrapping_add(burn(i, if i < 4 { 4096 } else { 16 }))\n"
                "    ref_m = ref_m.wrapping_add(burn(i, if i >= 126 && i < 130 { 4096 } else { 16 }))\n"
                "    ref_b = ref_b.wrapping_add(burn(i, if i >= 252 { 4096 } else { 16 }))\n"
                "    i = i + 1\n"
                "  }\n"
                "  assert_eq_int(sum_list(front), ref_f, \"front\")\n"
                "  assert_eq_int(sum_list(mid), ref_m, \"mid\")\n"
                "  assert_eq_int(sum_list(back), ref_b, \"back\")\n"
                "  // 2. Small-n (16) heavy nested par.map + heap string return + mutex read in pure /{}\n"
                "  let outer = List[Int].build { b => let mut k = 0; while k < 16 { b.push(k); k = k + 1 } }\n"
                "  let inner = List[Int].build { b => let mut k = 0; while k < 64 { b.push(k); k = k + 1 } }\n"
                "  let mtx = Mutex[Int].new(7)\n"
                "  let nested = par.map(outer, g => {\n"
                "    let bias = mtx.with_lock { m => m.get() }\n"
                "    let part = par.map(inner, x => burn(g * 1000 + x, 512))\n"
                "    let acc = match par.reduce(part, (a, b) => a.wrapping_add(b)) { .Some(v) => v, .None => 0 }\n"
                "    \"g=${g}:${acc.wrapping_add(bias)}\"\n"
                "  })\n"
                "  let cheap = par.map(outer, g => \"c=${g + mtx.with_lock { m => m.get() }}\")\n"
                "  assert_eq_str(cheap[0], \"c=7\", \"c0\")\n"
                "  assert_eq_str(cheap[15], \"c=22\", \"c15\")\n"
                "  // Verify cheap item 0 + nested heavy item 1 stays guarded and exact\n"
                "  let asym = par.map(outer, g => {\n"
                "    if g == 1 {\n"
                "      let part = par.map(inner, x => burn(x, 64))\n"
                "      match par.reduce(part, (a, b) => a.wrapping_add(b)) { .Some(v) => v, .None => 0 }\n"
                "    } else { g }\n"
                "  })\n"
                "  assert_eq_int(asym[0], 0, \"asym0\")\n"
                "  assert_eq_int(asym[15], 15, \"asym15\")\n"
                "  let mut ref_g1 = 0\n"
                "  let mut x1 = 0\n"
                "  while x1 < 64 { ref_g1 = ref_g1.wrapping_add(burn(x1, 64)); x1 = x1 + 1 }\n"
                "  assert_eq_int(asym[1], ref_g1, \"asym1\")\n"
                "  // Verify nested[0] and nested[15] against direct sequential sum\n"
                "  let mut ref_n0 = 0\n"
                "  let mut ref_n15 = 0\n"
                "  let mut j = 0\n"
                "  while j < 64 {\n"
                "    ref_n0 = ref_n0.wrapping_add(burn(j, 512))\n"
                "    ref_n15 = ref_n15.wrapping_add(burn(15000 + j, 512))\n"
                "    j = j + 1\n"
                "  }\n"
                "  assert_eq_str(nested[0], \"g=0:${ref_n0.wrapping_add(7)}\", \"n0\")\n"
                "  assert_eq_str(nested[15], \"g=15:${ref_n15.wrapping_add(7)}\", \"n15\")\n"
                "  // 3. Deterministic earliest panic on small-n probe (item 0 and items 3/9) and skewed big-n\n"
                "  let p0 = match recover { par.map(outer, g => { if g == 0 || g == 5 { panic(\"s-p-\".concat(g.to_string())) }; burn(g, 16384) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p3 = match recover { par.map(outer, g => { if g == 3 || g == 9 { panic(\"s-p-\".concat(g.to_string())) }; burn(g, 16384) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p_cheap = match recover { par.map(outer, g => { if g == 4 || g == 11 { panic(\"c-p-\".concat(g.to_string())) }; g + 1 }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  let p_skew = match recover { par.map(idxs, k => { if k == 2 || k == 199 { panic(\"b-p-\".concat(k.to_string())) }; burn(k, if k == 1 { 8192 } else { 16 }) }).len } { .Err(f) => f.primary, .Ok(_) => \"ok\" }\n"
                "  assert_eq_str(p0, \"s-p-0\", \"p0\")\n"
                "  assert_eq_str(p3, \"s-p-3\", \"p3\")\n"
                "  assert_eq_str(p_cheap, \"c-p-4\", \"p_cheap\")\n"
                "  assert_eq_str(p_skew, \"b-p-2\", \"p_skew\")\n"
                "  ignore(io.println(\"${nested[15]}|${sum_list(front)}\"))\n"
                "}\n"
                "fn assert_eq_int(a: Int, b: Int, tag: String) -> Unit / {} { if a != b { panic(\"int-mismatch-\".concat(tag)) } }\n"
                "fn assert_eq_str(a: String, b: String, tag: String) -> Unit / {} { if a != b { panic(\"str-mismatch-\".concat(tag)) } }\n",
            )
            run_cmd([keel, "--emit-native", ps_bin, "--opt", "--no-cache", "--file", ps_src])
            o_def, o_thr, o_stress = parallel_call([
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_GC_SHADOW_CHECK": "1", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_PAR_THRESHOLD": "100", "KEEL_GC_STRESS": "0"})).stdout.decode("utf-8").strip(),
                lambda: run_cmd([ps_bin], env=make_env({"KEEL_GC_STRESS": "1"})).stdout.decode("utf-8").strip(),
            ])
            assert o_def == o_thr == o_stress and o_def.startswith("g=15:"), f"par skew/probe mismatch: {o_def!r} / {o_thr!r} / {o_stress!r}"
            return 3

        def _check_loopguard_v2():
            lg_src = os.path.join(tmp, "loopguard_v2.keel")
            lg_bin = os.path.join(tmp, "loopguard_v2" + EXE_EXT)
            write_file(
                lg_src,
                "fn merge_sum(n: Int) -> Int / Mut {\n"
                "  let a = MutList[Int].new()\n"
                "  let b = MutList[Int].new()\n"
                "  let mut i = 0\n"
                "  while i < n { a.push((i * 37 + 11) & 255); b.push(0); i = i + 1 }\n"
                "  let mut w = 1\n"
                "  while w < n {\n"
                "    let mut left = 0\n"
                "    while left < n {\n"
                "      let mid = if left + w < n { left + w } else { n }\n"
                "      let right = if left + w * 2 < n { left + w * 2 } else { n }\n"
                "      let mut p = left\n"
                "      let mut q = mid\n"
                "      let mut dst = left\n"
                "      while p < mid && q < right {\n"
                "        if a[p] <= a[q] { b.set(dst, a[p]); p = p + 1 }\n"
                "        else { b.set(dst, a[q]); q = q + 1 }\n"
                "        dst = dst + 1\n"
                "      }\n"
                "      while p < mid { b.set(dst, a[p]); p = p + 1; dst = dst + 1 }\n"
                "      while q < right { b.set(dst, a[q]); q = q + 1; dst = dst + 1 }\n"
                "      let mut c = left\n"
                "      while c < right { a.set(c, b[c]); c = c + 1 }\n"
                "      left = left + w * 2\n"
                "    }\n"
                "    w = w * 2\n"
                "  }\n"
                "  let mut s = 0\n"
                "  let mut k = 0\n"
                "  while k < n { if k > 0 && a[k - 1] > a[k] { panic(\"unsorted\") }; s = s + a[k] * (k + 1); k = k + 1 }\n"
                "  s\n"
                "}\n"
                "fn header_oob_trap() -> Int / Mut {\n"
                "  let a = MutList[Int].new()\n"
                "  a.push(10); a.push(20)\n"
                "  let mut i = 0\n"
                "  let mut acc = 0\n"
                "  while i < 2 && a[i] >= 0 { acc = acc + a[i]; i = i + 1 }\n"
                "  acc\n"
                "}\n"
                "fn main() -> Unit / {IO, Mut} {\n"
                "  let r = merge_sum(0) + merge_sum(1) + merge_sum(2) + merge_sum(17) + header_oob_trap()\n"
                "  ignore(io.println(r.to_string()))\n"
                "}\n",
            )
            run_cmd([keel, "--emit-native", lg_bin, "--opt", "--no-cache", "--file", lg_src])
            o_nat = run_cmd([lg_bin]).stdout.decode("utf-8").strip()
            ll_txt = run_cmd([keel, "--dump-llvm", "--opt", "--no-cache", "--file", lg_src]).stdout.decode("utf-8")
            assert "lg.hoist." in ll_txt and "hoisted=1" in ll_txt and "add nsw i64" in ll_txt, "LoopGuard v2 did not hoist merge loop"
            o_eval = run_cmd([keel, "--emit-native", lg_bin + ".noopt", "--no-opt", "--no-cache", "--file", lg_src])
            o_ref = run_cmd([lg_bin + ".noopt"]).stdout.decode("utf-8").strip()
            assert o_nat == o_ref and o_nat != "", f"LoopGuard v2 parity mismatch: {o_nat!r} vs {o_ref!r}"
            return 2

        def _check_wasm_mutlist_slab():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            test_script = os.path.join(REPO, "runtime/test_wasm_mutlist_slab.mjs")
            run_cmd([node, test_script, "--keel", keel])
            return 2

        def _check_wasm_async_pipeline():
            if not node:
                if os.environ.get("KEEL_REQUIRE_NODE") == "1":
                    raise AssertionError("node required when KEEL_REQUIRE_NODE=1")
                return 0
            test_script = os.path.join(REPO, "runtime/test_wasm_async_pipeline.mjs")
            run_cmd([node, test_script, "--keel", keel])
            return 2

        def _check_absdiff_diamond():
            adir = os.path.join(tmp, "absdiff_diamond")
            os.makedirs(adir, exist_ok=True)
            ok_src = os.path.join(adir, "ok.keel")
            ok_wasm = os.path.join(adir, "ok.wasm")
            write_file(ok_src, _ABSDIFF_OK_SRC)
            ev_o = run_cmd([keel, "--opt", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            vm_o = run_cmd([keel, "--opt", "--run-wasm", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            nat_o = run_cmd([keel, "--opt", "--run-native", "--file", ok_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            run_cmd([keel, "--opt", "--emit-wasm", ok_wasm, "--file", ok_src])
            v8_o = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, ok_wasm]).stdout.decode("utf-8"))
            v8_str = f"value: {v8_o['value']}\ntrace: []"
            assert ev_o == _ABSDIFF_WANT_OK and vm_o == _ABSDIFF_WANT_OK and nat_o == _ABSDIFF_WANT_OK and v8_str == _ABSDIFF_WANT_OK, (
                f"CheckedAbsDiffDiamond parity mismatch:\n  ev={ev_o!r}\n  vm={vm_o!r}\n  nat={nat_o!r}\n  v8={v8_str!r}"
            )
            je = make_env({"KEEL_RT_JSON": "1"})
            for cname, call_expr, want_line in _ABSDIFF_SPAN_CASES:
                sp = os.path.join(adir, f"{cname}.keel")
                wp = os.path.join(adir, f"{cname}.wasm")
                write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                run_cmd([keel, "--opt", "--emit-wasm", wp, "--file", sp])
                v8_p = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wp]).stdout.decode("utf-8"))
                assert (
                    v8_p.get("status") == "panic"
                    and "integer overflow" in v8_p.get("failure", {}).get("primary", "")
                    and v8_p.get("failure", {}).get("at", {}).get("line") == want_line
                ), f"WASM V8 CheckedAbsDiffDiamond span mismatch on {cname}: {v8_p}"
                ev_p = run_cmd([keel, "--opt", "--file", sp], check=False)
                ev_msg = (ev_p.stderr + ev_p.stdout).decode("utf-8", "replace")
                assert ev_p.returncode != 0 and "integer overflow" in ev_msg, (
                    f"eval CheckedAbsDiffDiamond trap mismatch on {cname}: rc={ev_p.returncode} msg={ev_msg!r}"
                )
                vm_p = run_cmd([keel, "--opt", "--run-wasm", "--file", sp], check=False)
                vm_msg = (vm_p.stderr + vm_p.stdout).decode("utf-8", "replace")
                assert vm_p.returncode != 0 and "integer overflow" in vm_msg, (
                    f"wasm_vm CheckedAbsDiffDiamond trap mismatch on {cname}: rc={vm_p.returncode} msg={vm_msg!r}"
                )
                nat_p = run_cmd([keel, "--opt", "--run-native", "--file", sp], env=je, check=False)
                nat_msg = (nat_p.stderr + nat_p.stdout).decode("utf-8", "replace")
                assert "integer overflow" in nat_msg and f".keel:{want_line}:" in nat_msg, (
                    f"native CheckedAbsDiffDiamond span mismatch on {cname}: rc={nat_p.returncode} msg={nat_msg!r}"
                )
            return 5

        def _check_async_pool():
            ap_src = os.path.join(tmp, "async_pool_parity.keel")
            ap_wasm = os.path.join(tmp, "async_pool_parity.wasm")
            write_file(
                ap_src,
                "fn main() -> Int / {Async, Mut, IO} {\n"
                "  let acc = Atomic[Int].new(0)\n"
                "  let mtx = Mutex[Int].new(0)\n"
                "  let ch = Channel[Int].new()\n"
                "  let outer = await async.pool(4, _ => {\n"
                "    let t1 = await async.spawn(() => {\n"
                "      ignore(acc.fetch_add(10))\n"
                "      mtx.with_lock(g => g.set(g.get() + 10))\n"
                "      await ch.send(10)\n"
                "    })\n"
                "    let inner = await async.pool(2, () => {\n"
                "      let t2 = await async.spawn(() => {\n"
                "        await net.sleep_ms(10)\n"
                "        ignore(acc.fetch_add(20))\n"
                "        mtx.with_lock(g => g.set(g.get() + 20))\n"
                "        await ch.send(20)\n"
                "      })\n"
                "      ignore(await t2.join())\n"
                "      20\n"
                "    })\n"
                "    ignore(await t1.join())\n"
                "    inner + 10\n"
                "  })\n"
                "  let a = match await ch.recv() { .Some(v) => v, .None => 0 }\n"
                "  let b = match await ch.recv() { .Some(v) => v, .None => 0 }\n"
                "  let ran = Atomic[Int].new(0)\n"
                "  let m0 = match recover { ignore(await async.pool(0, _ => { ignore(ran.fetch_add(1)); 1 })); 1 } { .Err(e) => e.primary, .Ok(_) => \"\" }\n"
                "  let bad_ok = if m0 == \"async.pool requires threads >= 1\" && ran.load() == 0 { 1 } else { 0 }\n"
                "  outer + a + b + mtx.with_lock(g => g.get()) + acc.load() + bad_ok\n"
                "}\n",
            )
            ev_o = run_cmd([keel, "--file", ap_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            vm_o = run_cmd([keel, "--run-wasm", "--file", ap_src]).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            nat_o = run_cmd([keel, "--run-native", "--file", ap_src], env=make_env({"KEEL_ASYNC_THREADS": "4"})).stdout.decode("utf-8").replace("\r\n", "\n").strip()
            run_cmd([keel, "--emit-wasm", ap_wasm, "--file", ap_src])
            v8_o = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, ap_wasm]).stdout.decode("utf-8"))
            want = "value: 121\ntrace: []"
            v8_str = f"value: {v8_o['value']}\ntrace: []"
            assert ev_o == want and vm_o == want and nat_o == want and v8_str == want, (
                f"async.pool parity mismatch: ev={ev_o!r} vm={vm_o!r} nat={nat_o!r} v8={v8_str!r}"
            )
            return 4

        tasks = [
            *[lambda r=r, ev=ev, et=et: _check_fixture(r, ev, et) for r, ev, et in fixtures],
            _check_abi_v9,
            _check_fast_guard,
            _check_stdin_cap,
            _check_wasm_wave3_v8,
            _check_wasm_sync_jit,
            _check_wasm_async_jit,
            _check_wasm_chan_quantum,
            _check_wasm_mutlist_slab,
            _check_wasm_async_pipeline,
            _check_native_wave3_guards,
            _check_worker_nursery_growth,
            _check_par_skew_and_probe,
            _check_loopguard_v2,
            _check_absdiff_diamond,
            _check_async_pool,
        ]
        checks += sum(parallel_call(tasks))
    return checks


# ---- 9. Retained Differential Corpus Replay (tests/differential/corpus.json) ----

def suite_differential_corpus(keel, jobs=1):
    corpus_script = os.path.join(REPO, "tests/differential/export_corpus.py")
    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    assert os.path.isfile(corpus_script) and os.path.isfile(corpus_json), (
        "missing tests/differential/export_corpus.py or corpus.json"
    )
    res = run_cmd(
        [sys.executable, corpus_script, "--verify", "--keel", keel, "--corpus", corpus_json, "--jobs", str(jobs)],
        timeout=600,
    )
    out = res.stdout.decode("utf-8", "replace").strip()
    assert out, "export_corpus.py --verify produced empty stdout"
    payload = json.loads(out.splitlines()[-1])
    assert isinstance(payload, dict), f"unexpected differential corpus JSON: {payload!r}"
    failed = payload.get("failed")
    failures = payload.get("failures")
    assert type(failed) is int and failed == 0 and failures == {}, f"differential corpus failures: {payload}"
    total = payload.get("total")
    passed = payload.get("passed")
    assert type(total) is int and type(passed) is int and total >= 32 and passed == total, (
        f"incomplete differential corpus replay: {payload}"
    )
    return passed


def suite_four_backend_opt_differential(keel):
    """Compare {eval, native, wasm_vm, node_v8, jvm, clr} x {--no-opt, --opt} across canonical corpus."""
    checks = 0
    node = shutil.which("node")
    assert node, "node required for four_backend_opt_differential"
    java = shutil.which("java")
    javac = shutil.which("javac")
    jvm_ready = bool(java and javac and _check_java_major(java, javac) >= 21)
    if os.environ.get("KEEL_REQUIRE_JVM") == "1" and not jvm_ready:
        raise AssertionError("KEEL_REQUIRE_JVM=1 but JDK >= 21 not found for four_backend_opt_differential")
    dotnet, ilasm, csc = _find_clr_toolchain()
    clr_ready = bool(dotnet and ilasm and csc)
    req_clr = os.environ.get("KEEL_REQUIRE_CLR", "").strip() == "1"
    if req_clr and not clr_ready:
        raise AssertionError(
            f"KEEL_REQUIRE_CLR=1 but CLR toolchain incomplete: dotnet={dotnet} ilasm={ilasm} csc={csc}"
        )
    clr_env = make_env({"KEEL_CLR_RUNTIME_DIR": os.path.join(REPO, "runtime", "clr")})
    if dotnet:
        clr_env["KEEL_DOTNET"] = dotnet
    if ilasm:
        clr_env["KEEL_ILASM"] = ilasm
    if csc:
        clr_env["KEEL_CSC"] = csc

    if not jvm_ready:
        print("[SKIP] four_backend_opt_differential: jvm (JDK >= 21 not installed)", flush=True)
    if not clr_ready:
        print("[SKIP] four_backend_opt_differential: clr (dotnet/ilasm/csc incomplete)", flush=True)

    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    positives = json.loads(open(corpus_json, "r", encoding="utf-8").read())["canonical_eval"]
    assert len(positives) == 12, f"unexpected corpus size: {len(positives)}"
    node_script = (
        'import fs from "node:fs"; '
        'import { runKeelWasm } from "./runtime/keel_wasm_host.mjs"; '
        'const r = await runKeelWasm(fs.readFileSync(process.argv[1])); '
        'console.log(JSON.stringify(r));'
    )

    with tempfile.TemporaryDirectory(prefix="keel_sh_diff_opt_") as tmp:
        def _run_case(case):
            name = case["name"]
            want = case["stdout"].replace("\r\n", "\n")
            cdir = os.path.join(tmp, name)
            os.makedirs(cdir, exist_ok=True)
            src_path = os.path.join(cdir, f"{name}.keel")
            write_file(src_path, case["source"])
            local_checks = 0
            for opt_flag in ("--no-opt", "--opt"):
                tag = "noopt" if opt_flag == "--no-opt" else "opt"
                odir = os.path.join(cdir, tag)
                os.makedirs(odir, exist_ok=True)
                wasm_path = os.path.join(odir, f"{name}.wasm")

                def _run_stdout(label, args, env=None):
                    rdir = os.path.join(odir, label)
                    os.makedirs(rdir, exist_ok=True)
                    res = run_cmd(args, cwd=rdir, env=env)
                    got = res.stdout.decode("utf-8").replace("\r\n", "\n")
                    assert got == want, f"{name} [{opt_flag}] {label} mismatch:\nwant:\n{want}\ngot:\n{got}"
                    return 1

                def _run_v8():
                    rdir = os.path.join(odir, "node_v8")
                    os.makedirs(rdir, exist_ok=True)
                    run_cmd([keel, opt_flag, "--no-cache", "--emit-wasm", wasm_path, "--file", src_path], cwd=rdir)
                    v8 = json.loads(run_cmd([node, "--input-type=module", "-e", node_script, wasm_path]).stdout.decode("utf-8"))
                    assert v8["status"] == "ok", f"{name} [{opt_flag}] node_v8 failed: {v8}"
                    trace_str = ", ".join(json.dumps(t, ensure_ascii=False) for t in v8["trace"])
                    got = f"value: {v8['value']}\ntrace: [{trace_str}]\n"
                    assert got == want, f"{name} [{opt_flag}] node_v8 mismatch:\nwant:\n{want}\ngot:\n{got}"
                    return 1

                sub = [
                    lambda: _run_stdout("eval", [keel, opt_flag, "--no-cache", "--file", src_path]),
                    lambda: _run_stdout("native", [keel, opt_flag, "--no-cache", "--run-native", "--file", src_path]),
                    lambda: _run_stdout("wasm_vm", [keel, opt_flag, "--no-cache", "--run-wasm", "--file", src_path]),
                    _run_v8,
                ]
                if jvm_ready:
                    sub.append(lambda: _run_stdout("jvm", [keel, opt_flag, "--no-cache", "--run-jvm", "--file", src_path]))
                if clr_ready:
                    sub.append(lambda: _run_stdout("clr", [keel, opt_flag, "--no-cache", "--run-clr", "--file", src_path], env=clr_env))
                local_checks += sum(parallel_call(sub))
            return local_checks

        checks += sum(parallel_call([lambda c=c: _run_case(c) for c in positives]))
    return checks
