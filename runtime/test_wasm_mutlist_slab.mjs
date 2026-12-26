// Regression tests for persistent MutList[Int|Float] linear-memory slab caching
// in runtime/keel_wasm_host.mjs.
//
// Usage:
//   node runtime/test_wasm_mutlist_slab.mjs
//   node runtime/test_wasm_mutlist_slab.mjs --keel <path-to-keel-binary>

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const HOST_PATH = path.join(__dirname, "keel_wasm_host.mjs");

// Load Runtime/newCollection/FAST_DEOPT_SENTINEL without expanding keel_wasm_host.mjs's public ESM exports.
async function loadHostInternals() {
  const wasmHostUrl = pathToFileURL(path.join(__dirname, "wasm_host")).href;
  const src = fs
    .readFileSync(HOST_PATH, "utf8")
    .replaceAll('from "./wasm_host/', `from "${wasmHostUrl}/`);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-ml-slab-"));
  const modPath = path.join(tmpDir, "host_internal.mjs");
  const wrapped =
    src +
    "\nexport { Runtime as __TestRuntime, newCollection as __testNewCollection, FAST_DEOPT_SENTINEL as __TEST_DEOPT };\n";
  fs.writeFileSync(modPath, wrapped, "utf8");
  try {
    return await import(pathToFileURL(modPath).href);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

// Minimal WebAssembly binary encoder for real compiled memory.grow + descriptor fast kernels.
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

// Builds a WASM module with 1 exported memory (min 2 pages) and two fast functions:
//   grow_mutate(dPtr: i32, depth: i32, arenaPtr: i32, arenaEnd: i32) -> i64
//     grows memory by 2 pages, sets slab[0] = 424242n, marks dirty=1, returns slab[0] + slab[1].
//   grow_mutate_deopt(dPtr: i32, depth: i32, arenaPtr: i32, arenaEnd: i32) -> i64
//     grows memory by 2 pages, sets slab[0] = 777777n, marks dirty=1, sets i32[7] = 1 (deopt), returns 0n.
async function buildMemoryGrowWasmInstance() {
  const I32 = 0x7f;
  const I64 = 0x7e;
  // Type 0: (i32, i32, i32, i32) -> i64
  const typeSec = sec(1, [1, 0x60, 4, I32, I32, I32, I32, 1, I64]);
  const funcSec = sec(3, [2, 0, 0]);
  const memSec = sec(5, [1, 0x00, 2]);
  const expSec = sec(7, [
    3,
    ...strBytes("memory"), 0x02, 0,
    ...strBytes("grow_mutate"), 0x00, 0,
    ...strBytes("grow_mutate_deopt"), 0x00, 1,
  ]);
  const fn0Body = [
    1, 1, I32, // 1 local: local 4 = ptr
    0x41, ...sleb(2), 0x40, 0x00, 0x1a, // memory.grow(2); drop
    0x20, 0, 0x28, 2, 0, 0x21, 4, // local.set 4 = i32.load offset=0 (dPtr)
    0x20, 4, 0x42, ...sleb64(424242n), 0x37, 3, 0, // i64.store offset=0 (ptr, 424242)
    0x20, 0, 0x41, ...sleb(1), 0x36, 2, 12, // i32.store offset=12 (dPtr, 1) dirty=1
    0x20, 4, 0x29, 3, 0, // i64.load offset=0 (ptr)
    0x20, 4, 0x29, 3, 8, // i64.load offset=8 (ptr)
    0x7c, // i64.add
    0x0b,
  ];
  const fn1Body = [
    1, 1, I32,
    0x41, ...sleb(2), 0x40, 0x00, 0x1a, // memory.grow(2); drop
    0x20, 0, 0x28, 2, 0, 0x21, 4, // ptr = i32.load(dPtr)
    0x20, 4, 0x42, ...sleb64(777777n), 0x37, 3, 0, // slab[0] = 777777
    0x20, 0, 0x41, ...sleb(1), 0x36, 2, 12, // dirty = 1
    0x41, ...sleb(28), 0x41, ...sleb(1), 0x36, 2, 0, // i32[7] = 1 (deopt)
    0x42, 0, // return 0n
    0x0b,
  ];
  const codeSec = sec(10, [
    2,
    ...uleb(fn0Body.length), ...fn0Body,
    ...uleb(fn1Body.length), ...fn1Body,
  ]);
  const bytes = Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec, ...funcSec, ...memSec, ...expSec, ...codeSec,
  ]);
  const { instance } = await WebAssembly.instantiate(bytes);
  return instance.exports;
}

function makeRuntime(RuntimeClass, mem) {
  const rt = new RuntimeClass({});
  rt.memory = mem ?? new WebAssembly.Memory({ initial: 2 });
  rt.fastBase = (rt.memory.buffer.byteLength + 7) & ~7;
  rt.fastInitBase = rt.fastBase;
  rt.fastEnd = rt.memory.buffer.byteLength;
  rt.refreshFastViews();
  return rt;
}

function makeFe(params, ret, fn) {
  const wasmArity = params.length + 3;
  return {
    fn,
    tableIdx: 0,
    params,
    ret,
    retEnum: null,
    mutates: true,
    wasmArity,
    isFastC1YJ: false,
    c1Owner: null,
    argBuf: new Array(wasmArity).fill(0),
    wbItems: [], wbPtr: [], wbIsF64: [], wbAllF64: [],
    wbClasses: [], wbClassPtrs: [], wbClassCodes: [],
    wbSbs: [], wbSbPtrs: [], wbSbInitUsed: [],
    wbMls: [], wbMlPtrs: [], wbMlIsF64: [],
  };
}

function makeIntMutList(newCollection, len, base = 10n) {
  const ml = newCollection("Mut_list");
  for (let i = 0; i < len; i++) ml.value.items.push(base + BigInt(i));
  ml.version = len;
  return ml;
}

function makeFloatMutList(newCollection, vals) {
  const ml = newCollection("Mut_list");
  for (const v of vals) ml.value.items.push(v);
  ml.version = vals.length;
  return ml;
}

async function runUnitTests() {
  const { __TestRuntime: Runtime, __testNewCollection: newCollection, __TEST_DEOPT: DEOPT } =
    await loadHostInternals();

  // 1. Cache hit skips O(N) typeof + copy-in for both MLI and MLF.
  {
    const rt = makeRuntime(Runtime);
    const sumI64 = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      const len = i32[(dPtr >> 2) + 1] >>> 0;
      let s = 0n;
      for (let i = 0; i < len; i++) s += i64[(ptr >> 3) + i];
      return s;
    });
    const ml = makeIntMutList(newCollection, 32, 10n);
    const expected = (32n * (10n + 41n)) / 2n;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), expected);
    const ptr0 = ml._wPtr;
    const cap0 = ml._wCap;
    const baseAfterMiss = rt.fastBase;
    assert.ok(ptr0 >= rt.fastInitBase, "expected persistent slab allocation");
    assert.ok(cap0 >= 32, "expected cap >= len");
    assert.equal(ml._wRt, rt);
    assert.equal(ml._wLen, 32);
    assert.equal(ml._wVer, ml.version);
    assert.equal(ml._wTracked, rt);
    assert.equal(rt.cachedMutLists.length, 1);

    // Wrap items in a Proxy that throws on any element read to prove cache hit never scans items[j].
    const rawItems = ml.value.items;
    ml.value.items = new Proxy(rawItems, {
      get(target, prop, recv) {
        if (typeof prop === "string" && /^\d+$/.test(prop)) {
          throw new Error(`unexpected element read items[${prop}] on cache hit`);
        }
        return Reflect.get(target, prop, recv);
      },
    });
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), expected);
    assert.equal(ml._wPtr, ptr0);
    assert.equal(rt.fastBase, baseAfterMiss);
    ml.value.items = rawItems;

    // Float MutList cache hit + special IEEE-754 values (-0.0, NaN, Infinity, -Infinity).
    const checkF64 = makeFe([{ k: 14, isF64: true }], "D", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const f64 = new Float64Array(rt.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      const off = ptr >> 3;
      assert.ok(Object.is(f64[off], -0.0));
      assert.ok(Number.isNaN(f64[off + 1]));
      assert.equal(f64[off + 2], Infinity);
      assert.equal(f64[off + 3], -Infinity);
      return f64[off + 4] + f64[off + 5];
    });
    const fvals = [-0.0, NaN, Infinity, -Infinity, 1.5, 2.25];
    while (fvals.length < 24) fvals.push(fvals.length * 0.5);
    const fml = makeFloatMutList(newCollection, fvals);
    assert.equal(rt.tryCallFast(checkF64, [fml], 1), 3.75);
    const fPtr = fml._wPtr;
    assert.ok(fPtr > 0 && fml._wIsF64 === true);
    const rawF = fml.value.items;
    fml.value.items = new Proxy(rawF, {
      get(target, prop, recv) {
        if (typeof prop === "string" && /^\d+$/.test(prop)) {
          throw new Error(`unexpected float read items[${prop}] on cache hit`);
        }
        return Reflect.get(target, prop, recv);
      },
    });
    assert.equal(rt.tryCallFast(checkF64, [fml], 1), 3.75);
    assert.equal(fml._wPtr, fPtr);
    fml.value.items = rawF;
  }

  // 2. JS mutation between calls + shrink-then-regrow (reuses slab in-place when <= cap, reallocs > cap).
  {
    const rt = makeRuntime(Runtime);
    const sumI64 = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      const len = i32[(dPtr >> 2) + 1] >>> 0;
      let s = 0n;
      for (let i = 0; i < len; i++) s += i64[(ptr >> 3) + i];
      return s;
    });
    const ml = makeIntMutList(newCollection, 32, 1n);
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), 528n);
    const ptr0 = ml._wPtr;
    const cap0 = ml._wCap;
    const base0 = rt.fastBase;

    // JS set
    ml.value.items[0] = 1001n;
    ++ml.version;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), 1528n);
    assert.equal(ml._wPtr, ptr0, "JS set must reuse slab in-place");
    assert.equal(rt.fastBase, base0);

    // Shrink below 16 -> reuse slab in-place
    ml.value.items.length = 10;
    ++ml.version;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), 1001n + 54n);
    assert.equal(ml._wPtr, ptr0, "shrink below 16 must reuse existing slab");
    assert.equal(ml._wLen, 10);
    assert.equal(rt.fastBase, base0);

    // Shrink to 0 -> reuse slab in-place with len=0
    ml.value.items.length = 0;
    ++ml.version;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), 0n);
    assert.equal(ml._wPtr, ptr0);
    assert.equal(ml._wLen, 0);
    assert.equal(rt.fastBase, base0);

    // Regrow within cap -> still reuses slab in-place
    for (let i = 0; i < 24; i++) ml.value.items.push(BigInt(i + 1));
    ++ml.version;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), 300n);
    assert.equal(ml._wPtr, ptr0, "regrow within cap must reuse slab in-place");
    assert.equal(ml._wLen, 24);
    assert.equal(rt.fastBase, base0);

    // Regrow beyond cap -> allocates new slab
    const bigLen = cap0 + 25;
    for (let i = 24; i < bigLen; i++) ml.value.items.push(BigInt(i + 1));
    ++ml.version;
    const expectedBig = (BigInt(bigLen) * BigInt(bigLen + 1)) / 2n;
    assert.equal(rt.tryCallFast(sumI64, [ml], 1), expectedBig);
    assert.notEqual(ml._wPtr, ptr0, "regrow beyond cap must allocate new slab");
    assert.ok(ml._wCap >= bigLen);
    assert.equal(ml._wLen, bigLen);
    assert.equal(rt.cachedMutLists.length, 1, "WeakRef must not be duplicated on same Runtime");
  }

  // 3. WASM set / pop / push within cap (keeps slab) & push beyond cap (invalidates slab).
  {
    const rt = makeRuntime(Runtime);
    const ml = makeIntMutList(newCollection, 20, 100n);
    const mutateInPlace = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      let len = i32[(dPtr >> 2) + 1] >>> 0;
      const cap = i32[(dPtr >> 2) + 2] >>> 0;
      assert.ok(cap > len, "expected headroom for within-cap push");
      // set(0, 999n), pop(), push(777n), push(888n) within cap
      i64[ptr >> 3] = 999n;
      len -= 1;
      i64[(ptr >> 3) + len] = 777n;
      len += 1;
      i64[(ptr >> 3) + len] = 888n;
      len += 1;
      i32[(dPtr >> 2) + 1] = len;
      i32[(dPtr >> 2) + 3] = 1; // dirty
      return BigInt(len);
    });
    const verBefore = ml.version;
    assert.equal(rt.tryCallFast(mutateInPlace, [ml], 1), 21n);
    assert.equal(ml.version, verBefore + 1, "dirty writeback must bump version");
    assert.equal(ml.value.items.length, 21);
    assert.equal(ml.value.items[0], 999n);
    assert.equal(ml.value.items[19], 777n);
    assert.equal(ml.value.items[20], 888n);
    const keptPtr = ml._wPtr;
    const keptCap = ml._wCap;
    assert.ok(keptPtr > 0 && ml._wLen === 21 && ml._wVer === ml.version);

    // Push beyond cap: WASM relocates payload into transient arenaPtr.
    const growBeyondCap = makeFe([{ k: 13, isF64: false }], "J", (dPtr, _depth, arenaPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      const oldPtr = i32[dPtr >> 2] >>> 0;
      const oldLen = i32[(dPtr >> 2) + 1] >>> 0;
      const oldCap = i32[(dPtr >> 2) + 2] >>> 0;
      const newCap = oldCap * 2;
      const newPtr = arenaPtr >>> 0;
      for (let i = 0; i < oldLen; i++) i64[(newPtr >> 3) + i] = i64[(oldPtr >> 3) + i];
      const extra = oldCap - oldLen + 3;
      for (let i = 0; i < extra; i++) i64[(newPtr >> 3) + oldLen + i] = BigInt(5000 + i);
      const newLen = oldLen + extra;
      i32[dPtr >> 2] = newPtr;
      i32[(dPtr >> 2) + 1] = newLen;
      i32[(dPtr >> 2) + 2] = newCap;
      i32[(dPtr >> 2) + 3] = 1;
      return BigInt(newLen);
    });
    const newLen = Number(rt.tryCallFast(growBeyondCap, [ml], 1));
    assert.equal(ml.value.items.length, newLen);
    assert.equal(ml.value.items[0], 999n);
    assert.equal(ml.value.items[newLen - 1], BigInt(5000 + (keptCap - 21 + 2)));
    assert.equal(ml._wPtr, 0, "out-of-slab grow must invalidate _wPtr");
    assert.equal(ml._wLen, 0);
    assert.equal(ml._wCap, 0);
  }

  // 4. Mid-function deopt after in-place set: must invalidate slab & null wb* refs.
  {
    const rt = makeRuntime(Runtime);
    const ml = makeIntMutList(newCollection, 32, 70n);
    const read0 = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      return i64[(i32[dPtr >> 2] >>> 0) >> 3];
    });
    assert.equal(rt.tryCallFast(read0, [ml], 1), 70n);
    assert.ok(ml._wPtr > 0);
    const verBefore = ml.version;

    const setThenDeopt = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      const i64 = new BigInt64Array(rt.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      i64[ptr >> 3] = 999999n; // corrupts slab in-place!
      i32[(dPtr >> 2) + 3] = 1;
      i32[7] = 1; // deopt!
      return 0n;
    });
    assert.equal(rt.tryCallFast(setThenDeopt, [ml], 1), DEOPT);
    assert.equal(rt.fastI32[7], 0);
    assert.equal(ml.value.items[0], 70n);
    assert.equal(ml.version, verBefore);
    assert.equal(ml._wPtr, 0, "deopt must invalidate _wPtr");
    assert.equal(ml._wLen, 0);
    assert.equal(ml._wCap, 0);
    assert.equal(setThenDeopt.wbMls[0], null, "deopt must null wbMls");
    // Next call must recopy from JS items and observe 70n, not 999999n.
    assert.equal(rt.tryCallFast(read0, [ml], 1), 70n);
  }

  // 5. Aliased (xs, xs) shares ONE 16-byte descriptor and registers ONCE in wbMls, including with growth.
  {
    const rt = makeRuntime(Runtime);
    const ml = makeIntMutList(newCollection, 20, 1n);
    const aliasGrow = makeFe(
      [{ k: 13, isF64: false }, { k: 13, isF64: false }],
      "J",
      (dPtr0, dPtr1, _depth, arenaPtr) => {
        assert.equal(dPtr0, dPtr1, "aliased (xs, xs) must share ONE descriptor");
        const i32 = new Int32Array(rt.memory.buffer);
        const i64 = new BigInt64Array(rt.memory.buffer);
        const oldPtr = i32[dPtr0 >> 2] >>> 0;
        const oldLen = i32[(dPtr0 >> 2) + 1] >>> 0;
        const newCap = 128;
        const newPtr = arenaPtr >>> 0;
        for (let i = 0; i < oldLen; i++) i64[(newPtr >> 3) + i] = i64[(oldPtr >> 3) + i];
        i64[(newPtr >> 3) + oldLen] = 1234n;
        i32[dPtr0 >> 2] = newPtr;
        i32[(dPtr0 >> 2) + 1] = oldLen + 1;
        i32[(dPtr0 >> 2) + 2] = newCap;
        i32[(dPtr0 >> 2) + 3] = 1;
        // Write through alias dPtr1 to verify it sees the grown buffer.
        const p1 = i32[dPtr1 >> 2] >>> 0;
        i64[p1 >> 3] = 8888n;
        return i64[(p1 >> 3) + oldLen];
      }
    );
    const ver0 = ml.version;
    assert.equal(rt.tryCallFast(aliasGrow, [ml, ml], 1), 1234n);
    assert.equal(ml.version, ver0 + 1, "aliased (xs, xs) must writeback and bump version ONCE");
    assert.equal(ml.value.items.length, 21);
    assert.equal(ml.value.items[0], 8888n);
    assert.equal(ml.value.items[20], 1234n);
    assert.equal(ml._wPtr, 0);

    // Mismatched alias types (MLI, MLF) on empty MutList must deopt cleanly with nulled wbMls.
    const emptyMl = newCollection("Mut_list");
    const mismatchFe = makeFe([{ k: 13, isF64: false }, { k: 14, isF64: true }], "J", () => 0n);
    assert.equal(rt.tryCallFast(mismatchFe, [emptyMl, emptyMl], 1), DEOPT);
    assert.equal(mismatchFe.wbMls[0], null);

    // >4 MutList params triggers mlDescMap spill path; verify aliasing on params 4 & 5.
    const list6 = Array.from({ length: 5 }, (_, k) => makeIntMutList(newCollection, 16, BigInt(k * 100)));
    const sixFe = makeFe(
      Array.from({ length: 6 }, () => ({ k: 13, isF64: false })),
      "J",
      (d0, d1, d2, d3, d4, d5) => {
        assert.notEqual(d0, d1);
        assert.equal(d4, d5, "6th param aliasing 5th must share descriptor via mlDescMap");
        return 1n;
      }
    );
    assert.equal(rt.tryCallFast(sixFe, [...list6, list6[4]], 1), 1n);
  }

  // 6. Two Runtime instances sharing a MutList + compactFastArena() isolation.
  {
    const rtA = makeRuntime(Runtime);
    const rtB = makeRuntime(Runtime);
    const makeSum = (rt) =>
      makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
        const i32 = new Int32Array(rt.memory.buffer);
        const i64 = new BigInt64Array(rt.memory.buffer);
        const ptr = i32[dPtr >> 2] >>> 0;
        const len = i32[(dPtr >> 2) + 1] >>> 0;
        let s = 0n;
        for (let i = 0; i < len; i++) s += i64[(ptr >> 3) + i];
        return s;
      });
    const sumA = makeSum(rtA);
    const sumB = makeSum(rtB);
    const ml = makeIntMutList(newCollection, 32, 5n);
    const expected = (32n * (5n + 36n)) / 2n;

    assert.equal(rtA.tryCallFast(sumA, [ml], 1), expected);
    assert.equal(ml._wRt, rtA);
    assert.equal(ml._wTracked, rtA);

    assert.equal(rtB.tryCallFast(sumB, [ml], 1), expected);
    assert.equal(ml._wRt, rtB);
    assert.equal(ml._wTracked, rtB);
    const ptrB = ml._wPtr;
    const capB = ml._wCap;
    const lenB = ml._wLen;
    const verB = ml._wVer;
    assert.ok(ptrB > 0);

    // Compacting rtA MUST NOT touch rtB's live slab cache on ml!
    rtA.compactFastArena();
    assert.equal(ml._wRt, rtB, "rtA compaction must not clear rtB's _wRt");
    assert.equal(ml._wPtr, ptrB, "rtA compaction must not wipe rtB's _wPtr");
    assert.equal(ml._wCap, capB);
    assert.equal(ml._wLen, lenB);
    assert.equal(ml._wVer, verB);
    assert.equal(ml._wTracked, rtB);

    // Prove rtB still gets a zero-copy cache hit on ml!
    const rawItems = ml.value.items;
    ml.value.items = new Proxy(rawItems, {
      get(target, prop, recv) {
        if (typeof prop === "string" && /^\d+$/.test(prop)) {
          throw new Error("rtB cache should still be live after rtA compaction");
        }
        return Reflect.get(target, prop, recv);
      },
    });
    assert.equal(rtB.tryCallFast(sumB, [ml], 1), expected);
    ml.value.items = rawItems;

    // Now compacting rtB clears ml's cache cleanly.
    rtB.compactFastArena();
    assert.equal(ml._wRt, null);
    assert.equal(ml._wPtr, 0);
    assert.equal(ml._wCap, 0);
    assert.equal(ml._wLen, 0);
    assert.equal(ml._wTracked, null);

    // Re-caching on rtB works and re-registers WeakRef.
    assert.equal(rtB.tryCallFast(sumB, [ml], 1), expected);
    assert.equal(ml._wRt, rtB);
    assert.equal(ml._wTracked, rtB);
    assert.equal(rtB.cachedMutLists.length, 1);
  }

  // 7. Real mid-call WebAssembly memory.grow: refreshFastViews() before fastI32[7] & writeback/deopt.
  {
    const wasmExp = await buildMemoryGrowWasmInstance();
    const rt = makeRuntime(Runtime, wasmExp.memory);
    const ml = makeIntMutList(newCollection, 32, 100n);
    const feGrowMut = makeFe([{ k: 13, isF64: false }], "J", wasmExp.grow_mutate);
    const feGrowDeopt = makeFe([{ k: 13, isF64: false }], "J", wasmExp.grow_mutate_deopt);

    // Call 1: allocates slab, grows memory mid-call, mutates slab[0]=424242n, writes back cleanly.
    const buf0 = rt.fastBuf;
    const res = rt.tryCallFast(feGrowMut, [ml], 1);
    assert.equal(res, 424242n + 101n);
    assert.notEqual(rt.memory.buffer, buf0, "expected real WebAssembly memory.grow");
    assert.equal(rt.fastBuf, rt.memory.buffer, "fastBuf must be refreshed after mid-call memory.grow");
    assert.equal(rt.fastEnd, rt.memory.buffer.byteLength);
    assert.equal(ml.value.items[0], 424242n);
    assert.ok(ml._wPtr > 0 && ml._wVer === ml.version);

    // Call 2: mid-call memory.grow + in-place mutation + deopt (i32[7] = 1).
    const buf1 = rt.fastBuf;
    assert.equal(rt.tryCallFast(feGrowDeopt, [ml], 1), DEOPT);
    assert.notEqual(rt.memory.buffer, buf1);
    assert.equal(rt.fastBuf, rt.memory.buffer);
    assert.equal(rt.fastI32[7], 0, "deopt flag must be cleared on refreshed buffer");
    assert.equal(ml.value.items[0], 424242n, "deopt must not writeback 777777n");
    assert.equal(ml._wPtr, 0, "deopt after memory.grow must invalidate slab");
    assert.equal(ml._wLen, 0);
    assert.equal(ml._wCap, 0);
  }

  // 8. Validation failure mid-copy (fresh alloc + in-place reuse) & 160 MiB persistent ceiling.
  {
    const rt = makeRuntime(Runtime);
    const readLen = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rt.memory.buffer);
      return BigInt(i32[(dPtr >> 2) + 1] >>> 0);
    });
    // Fresh alloc failure must NOT advance fastBase or publish _wPtr.
    const bad = makeIntMutList(newCollection, 32, 1n);
    bad.value.items[20] = "not_a_bigint";
    rt.ensureFastMem(65536);
    const baseBefore = rt.fastBase;
    assert.equal(rt.tryCallFast(readLen, [bad], 1), DEOPT);
    assert.equal(rt.fastBase, baseBefore, "failed fresh alloc must not advance fastBase");
    assert.equal(bad._wPtr ?? 0, 0);

    // Fix & cache, then corrupt & trigger in-place reuse failure: _wVer must become -1.
    bad.value.items[20] = 21n;
    assert.equal(rt.tryCallFast(readLen, [bad], 1), 32n);
    assert.ok(bad._wPtr > 0);
    bad.value.items[20] = "corrupt";
    ++bad.version;
    assert.equal(rt.tryCallFast(readLen, [bad], 1), DEOPT);
    assert.equal(bad._wVer, -1, "failed in-place reuse must leave _wVer invalidated");
    bad.value.items[20] = 21n;
    assert.equal(rt.tryCallFast(readLen, [bad], 1), 32n);
    assert.equal(bad._wVer, bad.version);

    // 160 MiB ceiling: falls back to transient packing cleanly without caching.
    const rtLim = makeRuntime(Runtime);
    assert.ok(rtLim.ensureFastMem(160 * 1024 * 1024 + 65536));
    rtLim.fastBase = 160 * 1024 * 1024 - 128;
    const mlLim = makeIntMutList(newCollection, 32, 1n);
    const limBaseBefore = rtLim.fastBase;
    const sumLim = makeFe([{ k: 13, isF64: false }], "J", (dPtr) => {
      const i32 = new Int32Array(rtLim.memory.buffer);
      const i64 = new BigInt64Array(rtLim.memory.buffer);
      const ptr = i32[dPtr >> 2] >>> 0;
      const len = i32[(dPtr >> 2) + 1] >>> 0;
      let s = 0n;
      for (let i = 0; i < len; i++) s += i64[(ptr >> 3) + i];
      return s;
    });
    assert.equal(rtLim.tryCallFast(sumLim, [mlLim], 1), 528n);
    assert.equal(rtLim.fastBase, limBaseBefore);
    assert.equal(mlLim._wPtr ?? 0, 0);
  }

  console.log("[PASS] runtime/test_wasm_mutlist_slab.mjs: 8 white-box unit test groups passed");
}

function runE2eKeelTest(keelBin) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-ml-slab-e2e-"));
  try {
    const srcPath = path.join(tmpDir, "mutlist_slab_e2e.keel");
    const wasmPath = path.join(tmpDir, "mutlist_slab_e2e.wasm");
    const keelSrc = `
fn sum_i(xs: MutList[Int]) -> Int / Mut {
  let mut i = 0
  let mut s = 0
  while i < xs.len {
    s = s.wrapping_add(xs[i].wrapping_mul(i + 1))
    i = i + 1
  }
  s
}

fn sum_f(xs: MutList[Float]) -> Float / Mut {
  let mut i = 0
  let mut s = 0.0
  while i < xs.len {
    s = s + xs[i]
    i = i + 1
  }
  s
}

fn wasm_set_pop_push(xs: MutList[Int], extra_pushes: Int) -> Int / Mut {
  xs.set(0, xs[0] + 100)
  let popped = match xs.pop() { .Some(v) => v, .None => -1 }
  xs.push(popped + 7)
  let mut k = 0
  while k < extra_pushes {
    xs.push(1000 + k)
    k = k + 1
  }
  xs.len
}

fn wasm_set_f(xs: MutList[Float], v: Float) -> Int / Mut {
  xs.set(1, v)
  xs.push(v * 2.0)
  xs.len
}

fn deopt_after_set(xs: MutList[Int], idx: Int) -> Int / Mut {
  xs.set(0, 777777)
  xs[idx]
}

fn alias_grow(a: MutList[Int], b: MutList[Int], count: Int) -> Int / Mut {
  let mut k = 0
  while k < count {
    a.push(500 + k)
    k = k + 1
  }
  b.set(0, b[0] + b.len)
  b[b.len - 1] + a[0]
}

fn touch_one(xs: MutList[Int]) -> Unit / Mut {
  xs.set(0, xs[0] + 1)
}

fn main() -> (Int, Int, Int, Int, Int, Int, Int, String) / Mut {
  // 1. Cache hit + JS mutation between calls
  let xs = MutList[Int].new()
  let mut i = 0
  while i < 32 { xs.push(i + 1); i = i + 1 }
  let r1 = sum_i(xs) + sum_i(xs)
  xs.set(3, 999)
  let r2 = sum_i(xs)

  // 2. Shrink below 16 -> WASM call -> regrow within cap -> regrow beyond cap
  let mut p = 0
  while p < 22 { ignore(xs.pop()); p = p + 1 }
  let r_shrunk = sum_i(xs)
  while xs.len < 28 { xs.push(xs.len * 3) }
  let r_regrow_in = sum_i(xs)
  while xs.len < 80 { xs.push(xs.len * 5) }
  let r_regrow_out = sum_i(xs)

  // 3. WASM set/pop/push within cap and beyond cap
  let len_in = wasm_set_pop_push(xs, 2)
  let r_after_in = sum_i(xs) + len_in
  let len_out = wasm_set_pop_push(xs, 120)
  let r_after_out = sum_i(xs) + len_out

  // 4. Mid-function deopt after in-place set (caught by recover), then verify subsequent reads
  let d_msg = match recover { deopt_after_set(xs, 99999) } {
    .Err(f) => f.primary,
    .Ok(_) => "unexpected"
  }
  let r_after_deopt = xs[0] + sum_i(xs)

  // 5. Aliased (xs, xs) with growth beyond cap
  let r_alias = alias_grow(xs, xs, 150) + sum_i(xs)

  // 6. MutList[Float] caching, in-place mutation, and writeback
  let fs = MutList[Float].new()
  let mut fi = 0
  while fi < 24 { fs.push(fi.to_float() * 0.5); fi = fi + 1 }
  let f1 = sum_f(fs) + sum_f(fs)
  let flen = wasm_set_f(fs, 12.5)
  let f2 = sum_f(fs)
  let r_float = (f1 + f2).to_int() + flen

  // 7. Trigger memory.grow between calls via a large MutList, then re-read cached xs
  let big = MutList[Int].new()
  let mut bi = 0
  while bi < 300000 { big.push(bi & 255); bi = bi + 1 }
  let r_big = sum_i(big) ^ sum_i(xs)

  // 8. Snapshot isolation across WASM dirty writebacks + subsequent WASM mutations
  let snap_before = xs.snapshot()
  touch_one(xs)
  let snap_ok = if snap_before[0] + 1 == xs[0] { "snap_ok" } else { "snap_bad" }

  (r1 + r2, r_shrunk + r_regrow_in + r_regrow_out, r_after_in + r_after_out, r_after_deopt, r_alias, r_float, r_big, "\${d_msg}|\${snap_ok}")
}
`;
    fs.writeFileSync(srcPath, keelSrc, "utf8");
    execFileSync(keelBin, ["--emit-wasm", wasmPath, "--opt", "--no-cache", "--file", srcPath], {
      stdio: "pipe",
    });
    const wasmRaw = fs.readFileSync(wasmPath);
    assert.ok(
      wasmRaw.includes(Buffer.from('"MLI"')) && wasmRaw.includes(Buffer.from('"MLF"')),
      "expected compiled WASM metadata to include MLI and MLF fastExec kernels"
    );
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
    assert.ok(
      fastJson.value.includes("index out of bounds|snap_ok"),
      `unexpected tags in e2e output: ${fastJson.value}`
    );
    console.log("[PASS] runtime/test_wasm_mutlist_slab.mjs: E2E compiled Keel parity passed");
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await runUnitTests();
const keelFlagIdx = process.argv.indexOf("--keel");
if (keelFlagIdx >= 0) {
  const keelBin = process.argv[keelFlagIdx + 1];
  assert.ok(keelBin, "--keel requires a path");
  runE2eKeelTest(keelBin);
}
