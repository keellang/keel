// Wave 10 Track C regression & edge-case tests:
// - s.runes().len fusion vs materialized s.runes() on ASCII, 2/3/4-byte UTF-8, emoji/surrogate pairs
// - Bytes.build + push_byte (unboxed byte SMI) + push_string + to_string() short/long + strict RFC-3629 invalid UTF-8
// - Non-shared & shared CoW overlay tables (insert/overwrite/remove/get/contains/snapshot/entries/flatten)
// - Discard semantics vs used return value + Option SROA (including nested Option[Int] storing .None)
// - MutSet insert/remove/contains/snapshot/discard + NominalKey/tuple non-primitive table ops
// - Constant shift ops + exact JIT == NO_JIT parity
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

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "keel-w10-c-"));
try {
  const srcPath = path.join(tmpDir, "w10_c_test.keel");
  const src = `
record NomKey(a: Int, b: String) : Eq, Hashable {
  pub fn eq(self, other: NomKey) -> Bool / {} = self.a == other.a && self.b == other.b
  pub fn hash(self, h: scoped HashState) -> Unit / {} {
    h.write_int(self.a)
    h.write_bytes(self.b.bytes())
  }
}

fn check_rune_len(s: String, expected: Int) -> Bool / {} {
  let fused = s.runes().len
  let rs = s.runes()
  // Use rs twice so OP_STR_RUNE_LEN fusion cannot fire on rs
  let mat = rs.len + (if rs.len >= 0 { 0 } else { 1 })
  fused == expected && mat == expected
}

fn test_runes_and_utf8() -> Result[Int, String] / {} {
  if !check_rune_len("", 0) { return .Err("empty_runes") }
  if !check_rune_len("a", 1) { return .Err("ascii1_runes") }
  if !check_rune_len("hello_world_0123456789", 22) { return .Err("ascii22_runes") }
  if !check_rune_len("é", 1) { return .Err("utf2_single") }
  if !check_rune_len("café_αβγδ", 9) { return .Err("utf2_multi") }
  if !check_rune_len("雪", 1) { return .Err("utf3_single") }
  if !check_rune_len("世界こんにちは", 7) { return .Err("utf3_multi") }
  if !check_rune_len("🚀", 1) { return .Err("emoji_single") }
  if !check_rune_len("🚀🎉🌍", 3) { return .Err("emoji_multi") }
  if !check_rune_len("a🚀é雪🎉b", 6) { return .Err("mixed_runes") }

  // Short & long ASCII + UTF-8 push_string / push_byte / byte-view roundtrip
  let samples = [
    "",
    "x",
    "abcd",
    "12345678",
    "123456789",
    "0123456789abcdef0123456789abcdef",
    "0123456789abcdef0123456789abcdef_extra_over_32_and_64_bytes_long_string_payload!",
    "héllo_世界_🚀",
    "long_utf8_prefix_0123456789_αβγδεζ_世界こんにちは_🚀🎉🌍_tail_0123456789_0123456789"
  ]
  let mut acc = 0
  let mut i = 0
  while i < samples.len {
    let s = samples[i]
    let rebuilt = Bytes.build { out =>
      out.push_string(s)
    }
    match rebuilt.to_string() {
      .Ok(rt) => if rt != s { return .Err("push_string_rt_\${i}") },
      .Err(e) => return .Err("push_string_err_\${i}:\${e}")
    }
    // Exercise unboxed byte SMI switch + push_byte loop
    let bs = s.bytes()
    let escaped = Bytes.build { out =>
      let mut bi = 0
      while bi < bs.len {
        let ch = bs.byte_at(bi)
        if ch == 34 {
          out.push_string("\\\\\\"")
        } else if ch == 92 {
          out.push_string("\\\\\\\\")
        } else if ch == 10 {
          out.push_string("\\\\n")
        } else {
          out.push_byte(ch)
        }
        bi = bi + 1
      }
    }
    match escaped.to_string() {
      .Ok(es) => if es != s { return .Err("byte_loop_rt_\${i}") },
      .Err(e) => return .Err("byte_loop_err_\${i}:\${e}")
    }
    acc = acc.wrapping_add(s.runes().len.wrapping_mul(31).wrapping_add(bs.len))
    i = i + 1
  }

  // Strict RFC-3629 invalid UTF-8 sequences must ALL be rejected
  let bad_cases = [
    [0xc0, 0xaf],
    [0xc1, 0xbf],
    [0xe0, 0x80, 0x80],
    [0xe0, 0x9f, 0xbf],
    [0xed, 0xa0, 0x80],
    [0xed, 0xbf, 0xbf],
    [0xf0, 0x80, 0x80, 0x80],
    [0xf0, 0x8f, 0xbf, 0xbf],
    [0xf4, 0x90, 0x80, 0x80],
    [0xf5, 0x80, 0x80, 0x80],
    [0xc2],
    [0xe2, 0x82],
    [0xf0, 0x9f, 0x9a],
    [0x80],
    [0xbf],
    [0xc3, 0x28],
    [0xe2, 0x82, 0x20]
  ]
  let mut ci = 0
  while ci < bad_cases.len {
    let raw = bad_cases[ci]
    let b = Bytes.build { out =>
      let mut j = 0
      while j < raw.len {
        out.push_byte(raw[j])
        j = j + 1
      }
    }
    match b.to_string() {
      .Ok(_) => return .Err("bad_utf8_accepted_\${ci}"),
      .Err(_) => acc = acc.wrapping_add(1)
    }
    ci = ci + 1
  }
  .Ok(acc)
}

fn test_table_nonshared_and_sroa() -> Result[Int, String] / Mut {
  // 1. Non-shared MutMap[Int, Int]: used vs discard insert/remove, entries cache invalidation
  let m = MutMap[Int, Int].new()
  match m.insert(1, 10) {
    .None => unit,
    .Some(_) => return .Err("ns_ins_new")
  }
  match m.insert(1, 20) {
    .Some(v) => if v != 10 { return .Err("ns_ins_ovw_val") },
    .None => return .Err("ns_ins_ovw_none")
  }
  let _ = m.insert(2, 200)
  let _ = m.insert(2, 202)
  let _ = m.insert(3, 300)
  if m.entries().len != 3 { return .Err("ns_entries_3") }
  // Option SROA on remove hit + miss
  let r1 = match m.remove(2) {
    .Some(v) => v,
    .None => -1
  }
  if r1 != 202 { return .Err("ns_rem_hit") }
  let r2 = match m.remove(999) {
    .Some(_) => 1,
    .None => 0
  }
  if r2 != 0 { return .Err("ns_rem_miss") }
  // Discard remove hit + miss
  let _ = m.remove(3)
  let _ = m.remove(888)
  if m.len != 1 || m.entries().len != 1 { return .Err("ns_entries_after_rem") }
  if m.contains(2) || m.contains(3) || !m.contains(1) { return .Err("ns_contains") }

  // Escaping Option from get & remove (must stay boxed Option, not SROA)
  let opts = MutList[Option[Int]].new()
  opts.push(m.get(1))
  opts.push(m.get(99))
  opts.push(m.remove(1))
  opts.push(m.remove(1))
  if opts.snapshot() != [.Some(20), .None, .Some(20), .None] { return .Err("ns_escaping_opt") }

  // 2. Nested Option[Int] stored as map value: .None value MUST NOT be confused with missing key!
  let om = MutMap[Int, Option[Int]].new()
  let _ = om.insert(10, .None)
  let _ = om.insert(20, .Some(42))
  let v10 = match om.get(10) {
    .Some(inner) => match inner {
      .None => 100,
      .Some(_) => -1
    },
    .None => -2
  }
  if v10 != 100 { return .Err("nested_opt_get_none") }
  let v20 = match om.get(20) {
    .Some(inner) => match inner {
      .Some(x) => x,
      .None => -1
    },
    .None => -2
  }
  if v20 != 42 { return .Err("nested_opt_get_some") }
  let v30 = match om.get(30) {
    .Some(_) => -1,
    .None => 7
  }
  if v30 != 7 { return .Err("nested_opt_get_miss") }
  let rv10 = match om.remove(10) {
    .Some(inner) => match inner {
      .None => 111,
      .Some(_) => -1
    },
    .None => -2
  }
  if rv10 != 111 { return .Err("nested_opt_rem_none") }
  if om.contains(10) { return .Err("nested_opt_after_rem") }

  // 3. MutSet[String]: insert/remove/discard/snapshot CoW
  let st = MutSet[String].new()
  if !st.insert("alpha") { return .Err("set_ins_1") }
  if st.insert("alpha") { return .Err("set_ins_dup") }
  let _ = st.insert("beta")
  let _ = st.insert("beta")
  let ss = st.snapshot()
  if !st.remove("alpha") { return .Err("set_rem_1") }
  if st.remove("alpha") { return .Err("set_rem_2") }
  let _ = st.remove("beta")
  let _ = st.remove("gamma")
  if st.len != 0 || ss.len != 2 || !ss.contains("alpha") || !ss.contains("beta") {
    return .Err("set_cow_fail")
  }
  .Ok(r1 + v10 + v20 + v30 + rv10)
}

fn test_table_overlay_and_flatten() -> Result[Int, String] / Mut {
  // >256 entries triggers CoW overlay on snapshot
  let m = MutMap[Int, Int].new()
  let mut i = 0
  while i < 300 {
    let _ = m.insert(i, i * 10)
    i = i + 1
  }
  let snap1 = m.snapshot()
  // Overwrite base key (used return + discard)
  match m.insert(5, 555) {
    .Some(v) => if v != 50 { return .Err("ov_ovw_used") },
    .None => return .Err("ov_ovw_none")
  }
  let _ = m.insert(6, 666)
  // Insert new key in overlay
  match m.insert(500, 5000) {
    .None => unit,
    .Some(_) => return .Err("ov_new_used")
  }
  let _ = m.insert(501, 5010)
  // Remove overlay-only key (stays overlay)
  match m.remove(500) {
    .Some(v) => if v != 5000 { return .Err("ov_rem_new") },
    .None => return .Err("ov_rem_new_none")
  }
  if m.contains(500) || !m.contains(501) || !m.contains(5) || !m.contains(200) {
    return .Err("ov_contains_1")
  }
  let snap2 = m.snapshot()
  // Remove base key (triggers flatten)
  let rb = match m.remove(10) {
    .Some(v) => v,
    .None => -1
  }
  if rb != 100 || m.contains(10) { return .Err("ov_rem_base") }
  // Force OVERLAY_MAX_DELTA (>512) flatten on another snapshot
  let snap3 = m.snapshot()
  let mut k = 1000
  while k < 1560 {
    let _ = m.insert(k, k)
    k = k + 1
  }
  if snap1.len != 300 || snap1.get(5) != .Some(50) || snap1.get(10) != .Some(100) || snap1.contains(501) {
    return .Err("snap1_corrupt")
  }
  if snap2.len != 301 || snap2.get(5) != .Some(555) || snap2.get(6) != .Some(666) || snap2.get(501) != .Some(5010) || snap2.contains(500) || !snap2.contains(10) {
    return .Err("snap2_corrupt")
  }
  if snap3.len != 300 || snap3.contains(10) || snap3.contains(1000) {
    return .Err("snap3_corrupt")
  }
  if m.len != 860 || m.get(1559) != .Some(1559) || m.contains(10) {
    return .Err("m_final_corrupt")
  }
  .Ok(snap1.len + snap2.len + snap3.len + m.len + rb)
}

fn test_nonprim_tables_and_shifts() -> Result[Int, String] / Mut {
  let nm = MutMap[NomKey, Int].new()
  let tm = MutMap[(Int, String), Int].new()
  let mut i = 0
  while i < 64 {
    let nk = NomKey(i / 4, "k_\${i}")
    let _ = nm.insert(nk, i * 3)
    let _ = tm.insert((i & 7, "t_\${i}"), i * 5)
    i = i + 1
  }
  // Overwrite + used return + discard + remove + snapshot CoW
  match nm.insert(NomKey(1, "k_4"), 999) {
    .Some(old) => if old != 12 { return .Err("nom_ovw_val") },
    .None => return .Err("nom_ovw_none")
  }
  let nsnap = nm.snapshot()
  let remv = match nm.remove(NomKey(0, "k_0")) {
    .Some(v) => v,
    .None => -1
  }
  if remv != 0 || nm.contains(NomKey(0, "k_0")) || !nsnap.contains(NomKey(0, "k_0")) {
    return .Err("nom_rem_cow")
  }
  let _ = nm.remove(NomKey(0, "k_1"))
  if nm.len != 62 || nsnap.len != 64 || nm.entries().len != 62 { return .Err("nom_len") }

  let tsnap = tm.snapshot()
  let _ = tm.insert((0, "t_0"), 777)
  if tsnap.get((0, "t_0")) != .Some(0) || tm.get((0, "t_0")) != .Some(777) {
    return .Err("tup_cow")
  }

  // Constant shifts on positive and negative i64 values
  let pos = 0x12345678
  let neg = -1024
  let s1 = (pos << 3) ^ (pos >> 2) ^ (pos >>> 5)
  let s2 = (neg << 2) ^ (neg >> 3) ^ (neg >>> 4)
  .Ok(s1.wrapping_add(s2).wrapping_add(nm.len).wrapping_add(tm.len))
}

fn main() -> String / Mut {
  // Run multiple iterations so functions compile & run hot under sync JIT
  let mut iter = 0
  let mut total = 0
  while iter < 40 {
    let r1 = match test_runes_and_utf8() {
      .Ok(v) => v,
      .Err(e) => return "ERR:utf8:\${e}"
    }
    let r2 = match test_table_nonshared_and_sroa() {
      .Ok(v) => v,
      .Err(e) => return "ERR:ns:\${e}"
    }
    let r3 = match test_table_overlay_and_flatten() {
      .Ok(v) => v,
      .Err(e) => return "ERR:ov:\${e}"
    }
    let r4 = match test_nonprim_tables_and_shifts() {
      .Ok(v) => v,
      .Err(e) => return "ERR:np:\${e}"
    }
    total = total.wrapping_add(r1).wrapping_add(r2).wrapping_add(r3).wrapping_add(r4)
    iter = iter + 1
  }
  "W10_C_OK total=\${total}"
}
`;
  fs.writeFileSync(srcPath, src, "utf8");
  const outWasm = path.join(tmpDir, "w10_c_test.wasm");
  const env = { ...process.env, KEEL_STD_DIR: path.join(repoRoot, "std") };
  execFileSync(keelBin, ["--emit-wasm", outWasm, "--opt", "--no-cache", "--file", srcPath], {
    env,
    stdio: "pipe",
  });

  const runHost = (noJit) => {
    const out = execFileSync(process.execPath, [hostPath, outWasm, "--json"], {
      env: { ...process.env, KEEL_WASM_NO_JIT: noJit ? "1" : "0" },
      encoding: "utf8",
    }).trim();
    return JSON.parse(out);
  };

  const jitRes = runHost(false);
  const noJitRes = runHost(true);
  assert.equal(jitRes.status, "ok", `JIT failed: ${JSON.stringify(jitRes)}`);
  assert.equal(noJitRes.status, "ok", `NO_JIT failed: ${JSON.stringify(noJitRes)}`);
  assert.match(jitRes.value, /^"W10_C_OK total=-?\d+"$/, `unexpected JIT value: ${jitRes.value}`);
  assert.equal(jitRes.value, noJitRes.value, `JIT vs NO_JIT mismatch: ${jitRes.value} !== ${noJitRes.value}`);
  console.log(`[PASS] runtime/test_wasm_w10.mjs: ${JSON.stringify(jitRes.value)} (JIT == NO_JIT)`);
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
