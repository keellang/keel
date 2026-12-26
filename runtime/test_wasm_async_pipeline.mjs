// Regression tests for WASM async pipeline optimizations in runtime/keel_wasm_host.mjs:
//   1. Plain Panic class (no V8 Error stack capture) + exported KeelPanicError extends Error
//   2. Synchronous Atomic_op (new, load, store, fetch_add, compare_exchange) across all VM tiers
//   3. _buildAsyncVmFn recover/defer guard unwinding, suppressed panic chaining, inline ops,
//      and monomorphic scalar WASM leaf bridges callFastJ1J / callFastJ2J
//   4. First-call _asyncJit compilation & direct generator launch in spawnTask / execAsyncScope
//
// Usage:
//   node runtime/test_wasm_async_pipeline.mjs
//   node runtime/test_wasm_async_pipeline.mjs --keel <path-to-keel-binary>

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { KeelPanicError, runKeelWasm } from "./keel_wasm_host.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const HOST_PATH = path.join(__dirname, "keel_wasm_host.mjs");

// Load internal classes without expanding keel_wasm_host.mjs's public ESM exports.
async function loadHostInternals() {
  const wasmHostUrl = pathToFileURL(path.join(__dirname, "wasm_host")).href;
  const src = fs
    .readFileSync(HOST_PATH, "utf8")
    .replaceAll('from "./wasm_host/', `from "${wasmHostUrl}/`);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-async-pipe-"));
  const modPath = path.join(tmpDir, "host_internal.mjs");
  const wrapped =
    src +
    "\nexport { Runtime as __TestRuntime, Panic as __TestPanic, noSpan as __testNoSpan, FAST_DEOPT_SENTINEL as __TEST_DEOPT };\n";
  fs.writeFileSync(modPath, wrapped, "utf8");
  try {
    return await import(pathToFileURL(modPath).href);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function uleb(n) {
  const out = [];
  do {
    let b = n & 0x7f;
    n >>>= 7;
    if (n !== 0) b |= 0x80;
    out.push(b);
  } while (n !== 0);
  return out;
}

function sleb(n) {
  const out = [];
  let more = true;
  while (more) {
    let b = n & 0x7f;
    n >>= 7;
    if ((n === 0 && (b & 0x40) === 0) || (n === -1 && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
  return out;
}

function sleb64(n) {
  const out = [];
  let v = BigInt(n);
  while (true) {
    let b = Number(v & 0x7fn);
    v >>= 7n;
    if ((v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)) {
      out.push(b);
      break;
    }
    out.push(b | 0x80);
  }
  return out;
}

function sec(id, body) {
  return [id, ...uleb(body.length), ...body];
}

function strBytes(s) {
  const b = Buffer.from(s, "utf8");
  return [...uleb(b.length), ...b];
}

// Real compiled WASM kernels for callFastJ1J / callFastJ2J including mid-call memory.grow & deopt.
async function buildScalarLeafWasmInstance() {
  const I32 = 0x7f;
  const I64 = 0x7e;
  // Type 0: (i64, i32, i32, i32) -> i64
  // Type 1: (i64, i64, i32, i32, i32) -> i64
  const typeSec = sec(1, [
    2,
    0x60, 4, I64, I32, I32, I32, 1, I64,
    0x60, 5, I64, I64, I32, I32, I32, 1, I64,
  ]);
  const funcSec = sec(3, [5, 0, 0, 0, 1, 1]);
  const memSec = sec(5, [1, 0x00, 2]);
  const expSec = sec(7, [
    6,
    ...strBytes("memory"), 0x02, 0,
    ...strBytes("j1j_add42"), 0x00, 0,
    ...strBytes("j1j_grow"), 0x00, 1,
    ...strBytes("j1j_grow_deopt"), 0x00, 2,
    ...strBytes("j2j_mix"), 0x00, 3,
    ...strBytes("j2j_grow_deopt"), 0x00, 4,
  ]);
  // j1j_add42(x, depth, arenaPtr, arenaEnd): stores x at arenaPtr (verifying valid writable arena), returns x + 42
  const fn0 = [
    0,
    0x20, 2, 0x20, 0, 0x37, 3, 0, // i64.store(arenaPtr, x)
    0x20, 2, 0x29, 3, 0, // i64.load(arenaPtr)
    0x42, ...sleb64(42n), 0x7c, // + 42
    0x0b,
  ];
  // j1j_grow(x, ...): memory.grow(2); drop; return x * 3
  const fn1 = [
    0,
    0x41, ...sleb(2), 0x40, 0x00, 0x1a,
    0x20, 0, 0x42, ...sleb64(3n), 0x7e,
    0x0b,
  ];
  // j1j_grow_deopt(x, ...): memory.grow(2); drop; i32[7] = 1; return 999
  const fn2 = [
    0,
    0x41, ...sleb(2), 0x40, 0x00, 0x1a,
    0x41, ...sleb(28), 0x41, ...sleb(1), 0x36, 2, 0,
    0x42, ...sleb64(999n),
    0x0b,
  ];
  // j2j_mix(a, b, ...): return (a - b) * 7
  const fn3 = [
    0,
    0x20, 0, 0x20, 1, 0x7d,
    0x42, ...sleb64(7n), 0x7e,
    0x0b,
  ];
  // j2j_grow_deopt(a, b, ...): memory.grow(1); drop; i32[7] = 1; return 0
  const fn4 = [
    0,
    0x41, ...sleb(1), 0x40, 0x00, 0x1a,
    0x41, ...sleb(28), 0x41, ...sleb(1), 0x36, 2, 0,
    0x42, 0,
    0x0b,
  ];
  const codeSec = sec(10, [
    5,
    ...uleb(fn0.length), ...fn0,
    ...uleb(fn1.length), ...fn1,
    ...uleb(fn2.length), ...fn2,
    ...uleb(fn3.length), ...fn3,
    ...uleb(fn4.length), ...fn4,
  ]);
  const bytes = Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec, ...funcSec, ...memSec, ...expSec, ...codeSec,
  ]);
  const { instance } = await WebAssembly.instantiate(bytes);
  return instance.exports;
}

function makeScalarRuntime(RuntimeClass, mem) {
  const rt = new RuntimeClass({});
  rt.memory = mem ?? new WebAssembly.Memory({ initial: 2 });
  rt.fastBase = (rt.memory.buffer.byteLength + 7) & ~7;
  rt.fastInitBase = rt.fastBase;
  rt.fastEnd = rt.memory.buffer.byteLength;
  // Intentionally leave rt.fastReady = false initially to exercise cold-start ensureFastMem!
  return rt;
}

function makeJ1JFe(fn) {
  return {
    fn,
    tableIdx: 0,
    params: [{ k: 0 }],
    ret: "J",
    retEnum: null,
    mutates: false,
    wasmArity: 4,
    isFastC1YJ: false,
    c1Owner: null,
    isFastJ1J: true,
    isFastJ2J: false,
    argBuf: [0, 0, 0, 0],
    wbItems: [], wbPtr: [], wbIsF64: [], wbAllF64: [],
    wbClasses: [], wbClassPtrs: [], wbClassCodes: [],
    wbSbs: [], wbSbPtrs: [], wbSbInitUsed: [],
    wbMls: [], wbMlPtrs: [], wbMlIsF64: [],
  };
}

function makeJ2JFe(fn) {
  return {
    fn,
    tableIdx: 0,
    params: [{ k: 0 }, { k: 0 }],
    ret: "J",
    retEnum: null,
    mutates: false,
    wasmArity: 5,
    isFastC1YJ: false,
    c1Owner: null,
    isFastJ1J: false,
    isFastJ2J: true,
    argBuf: [0, 0, 0, 0, 0],
    wbItems: [], wbPtr: [], wbIsF64: [], wbAllF64: [],
    wbClasses: [], wbClassPtrs: [], wbClassCodes: [],
    wbSbs: [], wbSbPtrs: [], wbSbInitUsed: [],
    wbMls: [], wbMlPtrs: [], wbMlIsF64: [],
  };
}

async function runUnitTests() {
  const {
    __TestRuntime: Runtime,
    __TestPanic: Panic,
    __testNoSpan: noSpan,
    __TEST_DEOPT: DEOPT,
  } = await loadHostInternals();

  // 1. Internal Panic is a plain object (no Error inheritance or stack capture);
  //    public KeelPanicError extends Error with full stack, name, code, and suppressed list.
  {
    const p = new Panic("cancelled", noSpan, [["cleanup_err", noSpan]]);
    assert.equal(p instanceof Panic, true);
    assert.equal(p instanceof Error, false, "internal Panic must not extend Error");
    assert.equal(p.stack, undefined, "internal Panic must not capture V8 stack");
    assert.equal(p.k, "failure");
    assert.equal(p.message, "cancelled");
    assert.equal(p.at, noSpan);
    assert.deepEqual(p.suppressed, [["cleanup_err", noSpan]]);

    const ke = new KeelPanicError("esm_boom", noSpan, [["sup_a", noSpan]], "E_PANIC");
    assert.equal(ke instanceof Error, true);
    assert.equal(ke instanceof KeelPanicError, true);
    assert.equal(ke.name, "KeelPanicError");
    assert.equal(ke.code, "E_PANIC");
    assert.equal(ke.message, "esm_boom");
    assert.equal(ke.at, noSpan);
    assert.deepEqual(ke.suppressed, [["sup_a", noSpan]]);
    assert.equal(typeof ke.stack, "string");
    assert.ok(ke.stack.length > 0 && ke.stack.includes("KeelPanicError"));
  }

  // 2. callFastJ1J / callFastJ2J cold start, type guard, fastActive re-entrancy, and mid-call memory.grow.
  {
    const wasmExp = await buildScalarLeafWasmInstance();
    const rt = makeScalarRuntime(Runtime, wasmExp.memory);
    assert.equal(rt.fastReady, false);

    const feAdd42 = makeJ1JFe(wasmExp.j1j_add42);
    const feGrow1 = makeJ1JFe(wasmExp.j1j_grow);
    const feGrowDeopt1 = makeJ1JFe(wasmExp.j1j_grow_deopt);
    const feMix2 = makeJ2JFe(wasmExp.j2j_mix);
    const feGrowDeopt2 = makeJ2JFe(wasmExp.j2j_grow_deopt);

    // Cold first call initializes fastReady & views automatically.
    assert.equal(rt.callFastJ1J(feAdd42, 100n, 1), 142n);
    assert.equal(rt.fastReady, true);
    assert.equal(rt.fastBuf, rt.memory.buffer);
    assert.equal(rt.tryCallFast(feAdd42, [58n], 1), 100n);

    // Cold first call on a fresh Runtime via callFastJ2J directly.
    const rt2 = makeScalarRuntime(Runtime);
    assert.equal(rt2.fastReady, false);
    assert.equal(rt2.callFastJ2J(makeJ2JFe((a, b) => a + b), 19n, 23n, 1), 42n);
    assert.equal(rt2.fastReady, true);

    // Type checks reject non-BigInt cleanly.
    assert.equal(rt.callFastJ1J(feAdd42, 10, 1), DEOPT);
    assert.equal(rt.callFastJ2J(feMix2, 10n, 3, 1), DEOPT);
    assert.equal(rt.callFastJ2J(feMix2, "10", 3n, 1), DEOPT);
    assert.equal(rt.callFastJ2J(feMix2, 10n, 3n, 1), 49n);
    assert.equal(rt.tryCallFast(feMix2, [20n, 5n], 1), 105n);

    // Re-entrancy guard (this.fastActive): direct & nested re-entrant calls deopt cleanly.
    let nestedJ1Res = null;
    let nestedJ2Res = null;
    let nestedTryRes = null;
    const feReentrant = makeJ1JFe((x) => {
      assert.equal(rt.fastActive, true);
      nestedJ1Res = rt.callFastJ1J(feAdd42, x, 2);
      nestedJ2Res = rt.callFastJ2J(feMix2, x, 1n, 2);
      nestedTryRes = rt.tryCallFast(feAdd42, [x], 2);
      return x + 1n;
    });
    assert.equal(rt.callFastJ1J(feReentrant, 50n, 1), 51n);
    assert.equal(rt.fastActive, false);
    assert.equal(nestedJ1Res, DEOPT, "nested callFastJ1J must respect fastActive");
    assert.equal(nestedJ2Res, DEOPT, "nested callFastJ2J must respect fastActive");
    assert.equal(nestedTryRes, DEOPT, "nested tryCallFast must respect fastActive");

    // Mid-call WebAssembly memory.grow in callFastJ1J (success + deopt).
    const bufBeforeGrow = rt.fastBuf;
    assert.equal(rt.callFastJ1J(feGrow1, 21n, 1), 63n);
    assert.notEqual(rt.memory.buffer, bufBeforeGrow);
    assert.equal(rt.fastBuf, rt.memory.buffer, "callFastJ1J must refreshFastViews after memory.grow");
    assert.equal(rt.fastEnd, rt.memory.buffer.byteLength);

    const bufBeforeDeopt1 = rt.fastBuf;
    assert.equal(rt.callFastJ1J(feGrowDeopt1, 21n, 1), DEOPT);
    assert.notEqual(rt.memory.buffer, bufBeforeDeopt1);
    assert.equal(rt.fastBuf, rt.memory.buffer);
    assert.equal(rt.fastI32[7], 0, "callFastJ1J must clear deopt flag on refreshed buffer");

    // Mid-call WebAssembly memory.grow + deopt in callFastJ2J.
    const bufBeforeDeopt2 = rt.fastBuf;
    assert.equal(rt.callFastJ2J(feGrowDeopt2, 9n, 4n, 1), DEOPT);
    assert.notEqual(rt.memory.buffer, bufBeforeDeopt2);
    assert.equal(rt.fastBuf, rt.memory.buffer);
    assert.equal(rt.fastI32[7], 0, "callFastJ2J must clear deopt flag on refreshed buffer");
    assert.equal(rt.callFastJ2J(feMix2, 9n, 4n, 1), 35n);
  }

  console.log("[PASS] runtime/test_wasm_async_pipeline.mjs: white-box unit test groups passed");
}

async function runE2eKeelTest(keelBin) {
  const { __TestRuntime: TestRuntime } = await loadHostInternals();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-async-pipe-e2e-"));
  try {
    // 1. Full async pipeline, LIFO defer, suppressed panic chaining (normal + cancel),
    //    multi-recover PC re-entry, Atomic ops, unary/eq ops, and (J)->J / (J,J)->J leaf bridges.
    const srcPath = path.join(tmpDir, "async_pipeline_e2e.keel");
    const wasmPath = path.join(tmpDir, "async_pipeline_e2e.wasm");
    const keelSrc = `
import package std

fn leaf_j1j(x: Int) -> Int / {} {
  let mut z = x.wrapping_add(-7046029254386353131)
  z = (z ^ (z >>> 30)).wrapping_mul(-4658895280553007687)
  z ^ (z >>> 31)
}

fn leaf_j2j(a: Int, b: Int) -> Int / {} {
  a.wrapping_mul(31).wrapping_add(b ^ 0x5bd1e995)
}

fn atomic_sync_ops(seed: Int) -> (Int, Int, Int, Bool, String) / Mut {
  let ai = Atomic[Int].new(seed)
  let v0 = ai.load()
  ai.store(v0 + 5)
  let old_add = ai.fetch_add(7)
  let cas_hit = match ai.compare_exchange(seed + 12, 100) {
    .Ok(prev) => prev,
    .Err(cur) => -cur
  }
  let cas_miss = match ai.compare_exchange(999, 200) {
    .Ok(prev) => -prev,
    .Err(cur) => cur
  }
  let ab = Atomic[Bool].new(false)
  let b_ok1 = match ab.compare_exchange(false, true) { .Ok(p) => !p, .Err(_) => false }
  let b_ok2 = match ab.compare_exchange(false, false) { .Ok(_) => false, .Err(cur) => cur }
  ab.store(false)
  let b_final = b_ok1 && b_ok2 && !ab.load()

  let max_at = Atomic[Int].new(9223372036854775807)
  let ovf_msg = match recover { max_at.fetch_add(1) } {
    .Err(f) => f.primary,
    .Ok(_) => "no_ovf"
  }
  (old_add, cas_hit, cas_miss + ai.load(), b_final, ovf_msg)
}

fn lifo_defer_orders() -> String / {Async, Mut} {
  let log = MutList[String].new()
  let ch = Channel[String].new()
  await ch.send("before_close")
  await async.scope { _ =>
    defer { log.push("outer_1") }
    defer {
      ch.close()
      log.push("outer_2_chan_close")
    }
    let mut i = 0
    while i < 4 {
      let tag = i
      defer { log.push("loop_\${tag}") }
      if (tag & 1) == 0 {
        defer { log.push("even_\${tag}") }
        log.push("body_even_\${tag}")
      } else {
        log.push("body_odd_\${tag}")
      }
      i = i + 1
    }
    if true {
      defer { log.push("inner_a") }
      defer { log.push("inner_b") }
      log.push("inner_body")
    }
  }
  let msg1 = match await ch.recv() { .Some(s) => s, .None => "none1" }
  let msg2 = match await ch.recv() { .Some(s) => s, .None => "closed_ok" }
  log.push("\${msg1}:\${msg2}")
  log.snapshot().join(",")
}

fn suppressed_panic_and_recover() -> String / {Async, Mut} {
  let trace_log = MutList[String].new()
  defer { trace_log.push("fn_exit_defer") }

  // 1st recover in function: normal panic + nested panicking defers + clean defer
  let r1 = match recover {
    defer { panic("d1_last") }
    defer { trace_log.push("d2_clean") }
    defer {
      defer { panic("d3_nested_sup") }
      panic("d3_first")
    }
    panic("primary_1")
  } {
    .Ok(_) => "ok1",
    .Err(f) => "\${f.primary}:[\${f.suppressed.join("|")}]"
  }

  // 2nd recover in SAME function (tests multiple recoverSlots & PC re-entry):
  // normal block completion where Defer_run itself panics and chains into outer defer panic!
  let r2 = match recover {
    defer { panic("norm_outer_sup") }
    defer { panic("norm_primary") }
    42
  } {
    .Ok(v) => "ok2_\${v}",
    .Err(f) => "\${f.primary}:[\${f.suppressed.join("|")}]"
  }

  // 3rd recover in loop: async.scope cancel unwind where one cancelled child's defer panics
  let clean_cancels = Atomic[Int].new(0)
  let mut w = 0
  let mut r3 = ""
  while w < 3 {
    let wave = w
    let gate = Channel[Int].new()
    let cur = match recover {
      await async.scope { _ =>
        let _t0 = await async.spawn {
          defer { ignore(clean_cancels.fetch_add(1)) }
          ignore(await gate.recv())
        }
        let _t1 = await async.spawn {
          defer { panic("cancel_sup_outer") }
          defer { panic("cancel_sup_inner") }
          ignore(await gate.recv())
        }
        let _t2 = await async.spawn {
          defer { ignore(clean_cancels.fetch_add(10)) }
          ignore(await gate.recv())
        }
        panic("scope_boom_\${wave}")
      }
    } {
      .Ok(_) => "ok3",
      .Err(f) => "\${f.primary}:[\${f.suppressed.join("|")}]"
    }
    r3 = cur
    w = w + 1
  }

  // Explicit task.cancel() + task.join() with panicking defer during cancellation
  let c_gate = Channel[Int].new()
  let c_ready = Channel[Int].new()
  let joined_cancel = await async.scope { _ =>
    let ct = await async.spawn {
      defer { panic("explicit_cancel_defer") }
      await c_ready.send(1)
      ignore(await c_gate.recv())
      0
    }
    ignore(await c_ready.recv())
    ct.cancel()
    match await ct.join() {
      .Ok(v) => "joined_ok_\${v}",
      .Err(f) => "\${f.primary}:[\${f.suppressed.join("|")}]"
    }
  }

  "\${r1};\${r2};\${r3};cc=\${clean_cancels.load()};jc=\${joined_cancel};log=\${trace_log.snapshot().join(",")}"
}

fn async_ops_and_pipeline() -> (Int, String) / {Async, Mut} {
  // Exercise OP_UNARY (!, ~, - on Int/Float, -I64_MIN overflow) & OP_BIN_EQ/NE in async JIT
  let ch = Channel[Int].new()
  let credits = Channel[Int].new()
  let mut c = 0
  while c < 8 { await credits.send(1); c = c + 1 }

  let done = Atomic[Int].new(0)
  let acc_cas = Atomic[Int].new(0)
  let p0 = await async.spawn {
    let mut i = 0
    while i < 32 {
      ignore(await credits.recv())
      let v = leaf_j2j(leaf_j1j(i), -i)
      await ch.send(v)
      i = i + 1
    }
    if done.fetch_add(1) + 1 == 2 { ch.close() }
  }
  let p1 = await async.spawn {
    let mut i = 32
    while i < 64 {
      ignore(await credits.recv())
      let v = leaf_j2j(leaf_j1j(i), ~i)
      await ch.send(v)
      i = i + 1
    }
    if done.fetch_add(1) + 1 == 2 { ch.close() }
  }

  let mut sum = 0
  let mut cnt = 0
  let mut running = true
  while running {
    match await ch.recv() {
      .Some(v) => {
        sum = sum.wrapping_add(v)
        cnt = cnt + 1
        // CAS loop on Atomic[Int]
        let mut cas_done = false
        while !cas_done {
          let cur = acc_cas.load()
          match acc_cas.compare_exchange(cur, cur.wrapping_add(v & 255)) {
            .Ok(_) => { cas_done = true },
            .Err(_) => unit
          }
        }
        await credits.send(1)
      },
      .None => { running = false }
    }
  }
  ignore(await p0.join())
  ignore(await p1.join())
  credits.close()

  let f_neg = -(1.5)
  let f_zero = -(0.0)
  let nan = 0.0 / 0.0
  let opt_some: Option[Int] = .Some(7)
  let opt_some2: Option[Int] = .Some(7)
  let opt_none: Option[Int] = .None
  let eq_checks =
    (cnt == 64) && (cnt != 63) &&
    (f_neg == -1.5) && (f_zero == 0.0) &&
    !(nan == nan) && (nan != nan) &&
    ("abc" == "abc") && ("abc" != "def") &&
    (opt_some == opt_some2) && (opt_some != opt_none)
  let min_i64 = -9223372036854775807 - 1
  let neg_ovf = match recover {
    ignore(await credits.recv())
    -min_i64
  } {
    .Err(f) => f.primary,
    .Ok(_) => "no_neg_ovf"
  }
  let tag = if eq_checks { "eq_ok|\${neg_ovf}|\${acc_cas.load()}" } else { "eq_bad" }
  (sum, tag)
}

fn main() -> (Int, Int, Int, Bool, String, String, String, Int, String) / {Async, Mut} {
  let (a1, a2, a3, ab, a_ovf) = atomic_sync_ops(10)
  let lifo = await lifo_defer_orders()
  let sup = await suppressed_panic_and_recover()
  let (psum, ptag) = await async_ops_and_pipeline()
  (a1, a2, a3, ab, a_ovf, lifo, sup, psum, ptag)
}
`;
    fs.writeFileSync(srcPath, keelSrc, "utf8");
    execFileSync(keelBin, ["--emit-wasm", wasmPath, "--opt", "--no-cache", "--file", srcPath], {
      stdio: "pipe",
    });

    const evalOut = execFileSync(keelBin, ["--file", srcPath], { encoding: "utf8" })
      .replace(/\r\n/g, "\n")
      .trim();
    const fastJson = JSON.parse(
      execFileSync(process.execPath, [HOST_PATH, wasmPath], { encoding: "utf8" })
    );
    const noJitJson = JSON.parse(
      execFileSync(process.execPath, [HOST_PATH, wasmPath], {
        encoding: "utf8",
        env: { ...process.env, KEEL_WASM_NO_JIT: "1" },
      })
    );
    assert.equal(fastJson.status, "ok", `WASM fast failed: ${JSON.stringify(fastJson)}`);
    assert.equal(noJitJson.status, "ok", `WASM NO_JIT failed: ${JSON.stringify(noJitJson)}`);
    assert.equal(fastJson.value, noJitJson.value, "WASM fast vs NO_JIT mismatch");
    assert.equal(`value: ${fastJson.value}\ntrace: []`, evalOut, "WASM vs Keel eval mismatch");

    // White-box inspect Runtime state after executing the compiled module in-process:
    //   - atomic_sync_ops has canSuspend === false
    //   - leaf_j1j / leaf_j2j have fastExec.isFastJ1J / isFastJ2J === true
    //   - lifo_defer_orders, suppressed_panic_and_recover, async_ops_and_pipeline compiled to _asyncJit on call #1!
    const wasmBytes = new Uint8Array(fs.readFileSync(wasmPath));
    const rt = new TestRuntime({ allowNet: false });
    await rt.load(wasmBytes);
    await rt.runAsync("main", []);
    await rt.closeResources();

    const findFn = (suffix) => {
      for (const [name, fn] of rt.functions.entries()) {
        if (name === suffix || name.endsWith("." + suffix)) return fn;
      }
      return null;
    };
    const fnAtomicSync = findFn("atomic_sync_ops");
    assert.ok(fnAtomicSync, "missing atomic_sync_ops in WASM metadata");
    assert.equal(fnAtomicSync.canSuspend, false, "Atomic_op must not mark atomic_sync_ops as canSuspend");

    const fnJ1J = findFn("leaf_j1j");
    const fnJ2J = findFn("leaf_j2j");
    assert.ok(fnJ1J?.fastExec?.isFastJ1J === true, "expected leaf_j1j to have fastExec.isFastJ1J === true");
    assert.ok(fnJ2J?.fastExec?.isFastJ2J === true, "expected leaf_j2j to have fastExec.isFastJ2J === true");

    for (const asyncName of ["lifo_defer_orders", "suppressed_panic_and_recover", "async_ops_and_pipeline"]) {
      const afn = findFn(asyncName);
      assert.ok(afn, `missing ${asyncName}`);
      assert.equal(
        typeof afn._asyncJit,
        "function",
        `expected ${asyncName} (with defer/recover/spawn/scope) to compile to _asyncJit`
      );
      assert.equal(afn._asyncJitCalls, 1, `expected ${asyncName} to compile _asyncJit on 1st call`);
    }

    // 2. KeelPanicError ESM API (instanceof Error, non-empty .stack, .code, .suppressed)
    //    + runKeelWasm unhandled panic JSON parity across JIT and KEEL_WASM_NO_JIT=1.
    const esmSrcPath = path.join(tmpDir, "esm_panic_lib.keel");
    const esmOutDir = path.join(tmpDir, "esm_out");
    const esmModPath = path.join(esmOutDir, "esm_panic_lib.mjs");
    fs.mkdirSync(esmOutDir, { recursive: true });
    fs.writeFileSync(
      esmSrcPath,
      `
pub fn atomic_cas_sum(seed: Int) -> Int / Mut {
  let a = Atomic[Int].new(seed)
  let r1 = match a.compare_exchange(seed, seed + 10) { .Ok(old) => old, .Err(_) => -1 }
  let r2 = a.fetch_add(5)
  r1 + r2 + a.load()
}

pub fn panic_with_suppressed(msg: String) -> Int / {} {
  defer { panic("esm_sup_first_pushed") }
  defer { panic("esm_sup_second_pushed") }
  panic(msg)
}
`,
      "utf8"
    );
    execFileSync(keelBin, ["--emit-wasm-esm", esmModPath, "--opt", "--no-cache", "--file", esmSrcPath], {
      cwd: path.resolve(__dirname, ".."),
      stdio: "pipe",
    });
    // Overlay current keel_wasm_host.mjs + wasm_host/*.mjs next to emitted ESM wrapper so `./keel_wasm_host.mjs` resolves to our host.
    fs.copyFileSync(HOST_PATH, path.join(esmOutDir, "keel_wasm_host.mjs"));
    fs.cpSync(path.join(__dirname, "wasm_host"), path.join(esmOutDir, "wasm_host"), {
      recursive: true,
      force: true,
    });
    const esmMod = await import(pathToFileURL(esmModPath).href);
    const inst = await esmMod.instantiate();
    try {
      assert.equal(inst.atomic_cas_sum(7n), 7n + 17n + 22n);
      let caught = null;
      try {
        inst.panic_with_suppressed("esm_primary_boom");
      } catch (e) {
        caught = e;
      }
      assert.ok(caught !== null, "expected panic_with_suppressed to throw");
      assert.equal(caught instanceof Error, true, "KeelPanicError must be instanceof Error");
      assert.equal(caught instanceof esmMod.KeelPanicError, true, "must be instanceof exported KeelPanicError");
      assert.equal(caught.name, "KeelPanicError");
      assert.equal(caught.code, "E_PANIC");
      assert.equal(caught.message, "esm_primary_boom");
      assert.equal(typeof caught.stack, "string");
      assert.ok(caught.stack.length > 0 && caught.stack.includes("KeelPanicError"));
      assert.equal(caught.suppressed.length, 2);
      assert.equal(caught.suppressed[0][0], "esm_sup_second_pushed");
      assert.equal(caught.suppressed[1][0], "esm_sup_first_pushed");
      assert.ok(typeof caught.at?.line === "number" && caught.at.line > 0);
    } finally {
      inst.dispose();
    }

    // Unhandled async panic with suppressed defers via runKeelWasm: JIT vs KEEL_WASM_NO_JIT=1 JSON parity.
    const panicBinSrc = path.join(tmpDir, "unhandled_async_panic.keel");
    const panicBinWasm = path.join(tmpDir, "unhandled_async_panic.wasm");
    fs.writeFileSync(
      panicBinSrc,
      `
import package std
fn main() -> Int / {Async, Mut} {
  let ch = Channel[Int].new()
  await ch.send(1)
  ignore(await ch.recv())
  defer { panic("top_sup_1") }
  defer { panic("top_sup_2") }
  panic("top_primary")
}
`,
      "utf8"
    );
    execFileSync(keelBin, ["--emit-wasm", panicBinWasm, "--opt", "--no-cache", "--file", panicBinSrc], {
      stdio: "pipe",
    });
    const pFast = JSON.parse(
      execFileSync(process.execPath, [HOST_PATH, panicBinWasm], { encoding: "utf8" })
    );
    const pNoJit = JSON.parse(
      execFileSync(process.execPath, [HOST_PATH, panicBinWasm], {
        encoding: "utf8",
        env: { ...process.env, KEEL_WASM_NO_JIT: "1" },
      })
    );
    assert.equal(pFast.status, "panic");
    assert.deepEqual(pFast, pNoJit, "runKeelWasm unhandled panic JSON must match between JIT and NO_JIT");
    assert.equal(pFast.failure.primary, "top_primary");
    assert.deepEqual(
      pFast.failure.suppressed.map(([m]) => m),
      ["top_sup_2", "top_sup_1"]
    );
    // Also verify direct ESM import of runKeelWasm returns identical JSON object.
    const pDirect = await runKeelWasm(new Uint8Array(fs.readFileSync(panicBinWasm)));
    assert.deepEqual(pDirect, pFast);

    console.log("[PASS] runtime/test_wasm_async_pipeline.mjs: E2E compiled Keel & ESM parity passed");
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await runUnitTests();
const keelFlagIdx = process.argv.indexOf("--keel");
if (keelFlagIdx >= 0) {
  const keelBin = process.argv[keelFlagIdx + 1];
  assert.ok(keelBin, "--keel requires a path");
  await runE2eKeelTest(keelBin);
}
