// Track A (Wave 9) regression tests:
// - Sync JIT defer normal exit, LIFO order, panic unwinding, suppressed panic chaining
// - Suspending defer stays in async VM path
// - ASCII/UTF-8 string hashing & bytes<->string round-trip + invalid UTF-8 rejection
// - Unshared / shared table CoW overlay correctness (get/contains/insert/remove/entries)
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "..");
const hostPath = path.join(here, "keel_wasm_host.mjs");

function parseArg(flag, fallback) {
  const idx = process.argv.indexOf(flag);
  return idx >= 0 && idx + 1 < process.argv.length ? process.argv[idx + 1] : fallback;
}

const keelBin = parseArg("--keel", path.join(repoRoot, "target", "bootstrap", "keel.exe"));
assert.ok(fs.existsSync(keelBin), `missing keel compiler: ${keelBin}`);

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-w9-a-"));
try {
  const srcPath = path.join(tmpDir, "w9_a_test.keel");
  const src = `
fn sync_defer_lifo(log: MutList[Int]) -> Int / Mut {
  defer { log.push(1) }
  defer { log.push(2) }
  defer { log.push(3) }
  log.push(0)
  42
}

fn sync_defer_panic(log: MutList[Int], boom_primary: Bool, boom_defer: Bool) -> Int / Mut {
  defer {
    log.push(10)
    if boom_defer { panic("defer_boom") }
  }
  defer { log.push(20) }
  log.push(30)
  if boom_primary { panic("primary_boom") }
  99
}

fn sync_defer_loop(n: Int) -> Int / Mut {
  let c = Atomic[Int].new(0)
  let mut acc = 0
  let mut i = 0
  while i < n {
    let r = if (i % 50) == 0 {
      match recover {
        defer { ignore(c.fetch_add(1)) }
        if i >= 0 { panic("loop_err") }
        i
      } {
        .Ok(v) => v,
        .Err(_) => i + 1
      }
    } else {
      defer { ignore(c.fetch_add(1)) }
      acc.wrapping_add(i)
    }
    acc = r
    i = i + 1
  }
  acc.wrapping_add(c.load())
}

fn async_fn_with_defer(log: Atomic[Int], ch: Channel[Int]) -> Int / {Async, Mut} {
  defer { ignore(log.store(log.load() * 100 + 99)) }
  match await ch.recv() {
    .Some(v) => ignore(log.store(log.load() * 100 + v)),
    .None => ignore(log.store(-1))
  }
  ignore(log.store(log.load() * 100 + 7))
  11
}

fn test_table_overlay() -> Result[Unit, String] / Mut {
  let m = MutMap[String, Int].new()
  let mut i = 0
  while i < 320 {
    let _ = m.insert("k_\${i}", i)
    i = i + 1
  }
  let snap1 = m.snapshot()
  let _ = m.insert("k_5", 5555)
  let _ = m.insert("k_new", 999)
  let _ = m.remove("k_10")
  let snap2 = m.snapshot()
  let _ = m.insert("k_5", 6666)
  if snap1.get("k_5") != .Some(5) { return .Err("snap1 k_5") }
  if snap1.contains("k_new") { return .Err("snap1 k_new") }
  if snap1.get("k_10") != .Some(10) { return .Err("snap1 k_10") }
  if snap2.get("k_5") != .Some(5555) { return .Err("snap2 k_5") }
  if snap2.contains("k_10") { return .Err("snap2 k_10") }
  if snap2.get("k_new") != .Some(999) { return .Err("snap2 k_new") }
  if m.get("k_5") != .Some(6666) { return .Err("m k_5") }
  if snap1.len != 320 || snap2.len != 320 || m.len != 320 { return .Err("len mismatch") }
  // Force mixed table promotion with nominal tuple key
  let tm = MutMap[(Int, String), Int].new()
  let mut j = 0
  while j < 40 {
    let _ = tm.insert((j & 7, "hello_\${j}"), j)
    let _ = tm.insert((j & 7, "héllo_\${j}"), j + 100)
    j = j + 1
  }
  if tm.get((3, "hello_3")) != .Some(3) { return .Err("ascii tuple miss") }
  if tm.get((3, "héllo_3")) != .Some(103) { return .Err("utf8 tuple miss") }
  .Ok(unit)
}

fn test_utf8_paths() -> Result[Unit, String] / {} {
  let ascii = "json_key_0123456789"
  match ascii.bytes().to_string() {
    .Ok(s) => if s != ascii { return .Err("ascii roundtrip") },
    .Err(e) => return .Err(e)
  }
  let utf8 = "héllo_世界_🚀"
  match utf8.bytes().to_string() {
    .Ok(s) => if s != utf8 { return .Err("utf8 roundtrip") },
    .Err(e) => return .Err(e)
  }
  let bad = Bytes.build { out =>
    out.push_byte(0xc3)
    out.push_byte(0x28)
  }
  match bad.to_string() {
    .Ok(_) => return .Err("invalid utf8 accepted"),
    .Err(_) => unit
  }
  .Ok(unit)
}

fn main() -> String / {Async, Mut} {
  let log = MutList[Int].new()
  let v1 = sync_defer_lifo(log)
  if v1 != 42 { return "ERR:v1" }
  if log.snapshot() != [0, 3, 2, 1] { return "ERR:lifo" }

  let log2 = MutList[Int].new()
  match recover { sync_defer_panic(log2, true, false) } {
    .Ok(_) => return "ERR:expected_panic",
    .Err(f) => if f.primary != "primary_boom" || f.suppressed.len != 0 { return "ERR:panic_msg" }
  }
  if log2.snapshot() != [30, 20, 10] { return "ERR:panic_lifo" }

  let log3 = MutList[Int].new()
  match recover { sync_defer_panic(log3, true, true) } {
    .Ok(_) => return "ERR:expected_chained",
    .Err(f) => {
      if f.primary != "primary_boom" || f.suppressed.len != 1 { return "ERR:suppressed_len" }
      match f.suppressed.get(0) {
        .Some(s) => if s != "defer_boom" { return "ERR:suppressed_msg" },
        .None => return "ERR:suppressed_none"
      }
    }
  }
  if log3.snapshot() != [30, 20, 10] { return "ERR:chained_lifo" }

  // Warm past sync JIT threshold (32 calls) and verify identical result
  let mut k = 0
  let mut sum = 0
  while k < 100 {
    sum = sum.wrapping_add(sync_defer_loop(80))
    k = k + 1
  }

  let log4 = Atomic[Int].new(0)
  let ch = Channel[Int].new()
  let t = await async.spawn { await async_fn_with_defer(log4, ch) }
  await ch.send(77)
  let r4 = match await t.join() {
    .Ok(v) => v,
    .Err(f) => return "ERR:async_join:\${f.primary}"
  }
  if r4 != 11 { return "ERR:async_ret" }
  if log4.load() != 770799 { return "ERR:async_log" }

  match test_table_overlay() {
    .Ok(_) => unit,
    .Err(e) => return "ERR:table:\${e}"
  }
  match test_utf8_paths() {
    .Ok(_) => unit,
    .Err(e) => return "ERR:utf8:\${e}"
  }
  "W9_A_OK sum=\${sum}"
}
`;
  fs.writeFileSync(srcPath, src, "utf8");
  const outWasm = path.join(tmpDir, "w9_a_test.wasm");
  const env = { ...process.env, KEEL_STD_DIR: path.join(repoRoot, "std") };
  execFileSync(keelBin, ["--emit-wasm", outWasm, "--opt", "--no-cache", "--file", srcPath], {
    env,
    stdio: "pipe",
  });
  const parseOut = raw => {
    const j = JSON.parse(raw);
    assert.equal(j.status, "ok", `WASM run failed: ${raw}`);
    return j.value;
  };
  const outJit = parseOut(execFileSync(process.execPath, [hostPath, outWasm], { encoding: "utf8", env }));
  const outNoJit = parseOut(execFileSync(process.execPath, [hostPath, outWasm], {
    encoding: "utf8",
    env: { ...env, KEEL_WASM_NO_JIT: "1" },
  }));
  assert.ok(outJit.includes("W9_A_OK sum="), `unexpected JIT output: ${outJit}`);
  assert.equal(outJit, outNoJit, `JIT vs NO_JIT mismatch: ${outJit} != ${outNoJit}`);
  console.log(`[PASS] runtime/test_wasm_w9.mjs: ${outJit} (JIT == NO_JIT)`);
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
