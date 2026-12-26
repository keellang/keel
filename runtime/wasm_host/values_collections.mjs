// Keel WebAssembly host runtime values, WasmEnum handles, SIMD, equality, hashing, strings, and collections.
import {
  I64_MAX, I64_MIN, FNV_OFFSET,
  utf8Encoder, utf8Decoder,
  bytesEqual, bytesCompare, ocamlEscapeBytes, ocamlFloatString,
  fnvByte, fnvInt64, fnvTagInt64, fnvWriteBytes, fnvWriteAscii,
  scratchF64Dv, scratchSimdDvB, scratchSimdBufOut, scratchSimdDvOut,
  emptyU8, BYTE_BIG, makeRune,
  floatBits64, bits64ToFloat,
  unit, list, tuple, bytes, quote, QNAN_BITS,
  invalid, Panic, HAS_NODE_BUFFER,
} from "./abi.mjs";

// Monomorphic fixed-arity Variant (zero extra items array for 0..3 args) + bounded 0-arg cache
// + optional lazy linear-memory handle (_wPtr/_wLayout/_wRt) for Layer B flat recursive enums.
class Variant {
  constructor(owner, tag, len, a0, a1, a2, rest, wPtr = 0, wLayout = null, wRt = null) {
    this.k = "variant";
    this.owner = owner;
    this.tag = tag;
    this.len = len;
    this.a0 = a0;
    this.a1 = a1;
    this.a2 = a2;
    this.rest = rest;
    this._wPtr = wPtr;
    this._wLayout = wLayout;
    this._wRt = wRt;
  }
}

function wrapWasmEnum(rt, layout, ptr, register = true) {
  ptr = ptr >>> 0;
  if (rt.fastBuf !== rt.memory.buffer) rt.refreshFastViews();
  const bufLen = rt.fastBuf.byteLength;
  if ((ptr & 7) !== 0 || ptr < rt.fastInitBase || ptr + 8 > bufLen) {
    throw new Error("invalid Keel WASM enum handle pointer");
  }
  const tagIdx = rt.fastI32[ptr >> 2];
  if (tagIdx < 0 || tagIdx >= layout.cases.length) {
    throw new Error("invalid Keel WASM enum tag index");
  }
  const c = layout.cases[tagIdx];
  const n = c.types.length;
  if (ptr + 8 + n * 8 > bufLen) {
    throw new Error("Keel WASM enum handle out of memory bounds");
  }
  const v = new Variant(layout.owner, c.tag, n, undefined, undefined, undefined, null, ptr, n === 0 ? null : layout, rt);
  if (register) {
    if (typeof WeakRef !== "undefined") {
      rt.registerLiveEnumHandle(v);
    } else if (n > 0) {
      materializeWasmVariantDeep(v);
    } else {
      v._wPtr = 0;
      v._wRt = null;
    }
  }
  return v;
}

function materializeWasmVariant(v, registerChildren = true) {
  const layout = v._wLayout;
  if (layout === null) return;
  const rt = v._wRt;
  const ptr = v._wPtr >>> 0;
  if (!rt || rt.fastBuf !== rt.memory.buffer) {
    if (!rt) throw new Error("invalid Keel WASM enum handle runtime");
    rt.refreshFastViews();
  }
  const bufLen = rt.fastBuf.byteLength;
  if ((ptr & 7) !== 0 || ptr < rt.fastInitBase || ptr + 8 > bufLen) {
    throw new Error("invalid Keel WASM enum handle pointer");
  }
  const i32 = rt.fastI32, i64 = rt.fastI64, f64 = rt.fastF64;
  const tagIdx = i32[ptr >> 2];
  if (tagIdx < 0 || tagIdx >= layout.cases.length) {
    throw new Error("invalid Keel WASM enum tag index");
  }
  const types = layout.cases[tagIdx].types;
  const n = types.length;
  if (ptr + 8 + n * 8 > bufLen) {
    throw new Error("Keel WASM enum handle out of memory bounds");
  }
  const readField = idx => {
    const off = ptr + 8 + idx * 8;
    const t = types[idx];
    if (t === 0) return i64[off >> 3];
    if (t === 1) return f64[off >> 3];
    if (t === 2) return i32[off >> 2] !== 0;
    if (t === 3) return makeRune(i32[off >> 2]);
    if (t === 4) return unit;
    if (t === 6 || t === 7) {
      const bp = i32[off >> 2] >>> 0;
      const bl = i32[(off >> 2) + 1] >>> 0;
      if (bl === 0) return t === 6 ? "" : bytes(emptyU8);
      if (bp < rt.fastInitBase || bp + bl > bufLen) {
        throw new Error("Keel WASM enum string/bytes field out of memory bounds");
      }
      if (t === 7) return bytes(rt.fastU8.slice(bp, bp + bl));
      return decodeWasmUtf8(rt.fastU8, bp, bl);
    }
    return wrapWasmEnum(rt, layout, i32[off >> 2], registerChildren);
  };
  if (n > 0) v.a0 = readField(0);
  if (n > 1) v.a1 = readField(1);
  if (n > 2) v.a2 = readField(2);
  if (n > 3) {
    const rest = [];
    for (let i = 3; i < n; i++) rest.push(readField(i));
    v.rest = rest;
  }
  v._wLayout = null;
}

function materializeWasmVariantDeep(v) {
  if (!v || v.k !== "variant" || v._wPtr === 0) return;
  const rt = v._wRt;
  const maxNodes = rt && rt.fastBuf ? Math.max(1024, (rt.fastBuf.byteLength >>> 3) + 1) : 1048576;
  const stack = [v];
  let visited = 0;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || cur._wPtr === 0) continue;
    if (++visited > maxNodes) throw new Error("Keel WASM enum handle graph exceeds memory bounds");
    if (cur._wLayout !== null) materializeWasmVariant(cur, false);
    cur._wPtr = 0;
    cur._wRt = null;
    const len = cur.len;
    if (len > 0 && cur.a0 && cur.a0.k === "variant" && cur.a0._wPtr !== 0) stack.push(cur.a0);
    if (len > 1 && cur.a1 && cur.a1.k === "variant" && cur.a1._wPtr !== 0) stack.push(cur.a1);
    if (len > 2 && cur.a2 && cur.a2.k === "variant" && cur.a2._wPtr !== 0) stack.push(cur.a2);
    if (len > 3 && cur.rest) {
      for (let i = 0; i < cur.rest.length; i++) {
        const x = cur.rest[i];
        if (x && x.k === "variant" && x._wPtr !== 0) stack.push(x);
      }
    }
  }
}

function parseFastEnumSpec(spec, schemas, schemaTypes) {
  const parts = spec.split("|");
  if (parts.length !== 3 || parts[0] !== "E" || parts[1].length === 0 || parts[2].length === 0) {
    throw new Error("invalid Keel WASM enum spec");
  }
  const owner = parts[1];
  const sc = schemas.get(owner);
  if (!sc || sc.kind !== "enum") throw new Error("invalid Keel WASM enum schema");
  const st = schemaTypes.get(owner);
  if (!st || st.kind !== "enum" || st.entries.length === 0) {
    throw new Error("missing or invalid trusted Keel WASM enum schema types");
  }
  const caseStrs = parts[2].split(",");
  if (caseStrs.length !== st.entries.length || caseStrs.length === 0 || caseStrs.length > 256) {
    throw new Error("Keel WASM enum spec case count mismatch");
  }
  const seenTags = new Set();
  const cases = [];
  for (let i = 0; i < caseStrs.length; i++) {
    if (caseStrs[i] !== st.entries[i]) {
      throw new Error("Keel WASM enum spec does not match trusted schema");
    }
    const colon = caseStrs[i].indexOf(":");
    if (colon <= 0 || caseStrs[i].indexOf(":", colon + 1) !== -1) {
      throw new Error("invalid Keel WASM enum case spec");
    }
    const tag = caseStrs[i].slice(0, colon);
    if (seenTags.has(tag)) throw new Error("duplicate Keel WASM enum case tag");
    seenTags.add(tag);
    const fstr = caseStrs[i].slice(colon + 1);
    if (fstr.length > 64) throw new Error("Keel WASM enum case arity exceeds limit");
    const types = new Int32Array(fstr.length);
    for (let j = 0; j < fstr.length; j++) {
      const ch = fstr[j];
      if (ch === "J") types[j] = 0;
      else if (ch === "D") types[j] = 1;
      else if (ch === "B") types[j] = 2;
      else if (ch === "R") types[j] = 3;
      else if (ch === "U") types[j] = 4;
      else if (ch === "E") types[j] = 5;
      else if (ch === "S") types[j] = 6;
      else if (ch === "Y") types[j] = 7;
      else throw new Error("invalid Keel WASM enum field code: " + ch);
    }
    cases.push({ tag, types });
  }
  return { owner, cases };
}

const zeroVariantCache = new Map();
const MAX_ZERO_VARIANTS = 4096;

function variant0(owner, tag) {
  const key = owner + "\0" + tag;
  let v = zeroVariantCache.get(key);
  if (v === undefined) {
    v = new Variant(owner, tag, 0, undefined, undefined, undefined, null);
    if (zeroVariantCache.size < MAX_ZERO_VARIANTS) zeroVariantCache.set(key, v);
  }
  return v;
}

function variant(owner, tag, items) {
  const n = items.length;
  if (n === 0) return variant0(owner, tag);
  if (n === 1) return new Variant(owner, tag, 1, items[0], undefined, undefined, null);
  if (n === 2) return new Variant(owner, tag, 2, items[0], items[1], undefined, null);
  if (n === 3) return new Variant(owner, tag, 3, items[0], items[1], items[2], null);
  return new Variant(owner, tag, n, items[0], items[1], items[2], items.slice(3));
}

function variantItem(v, i) {
  if (v._wLayout !== null) materializeWasmVariant(v);
  if (i === 0) return v.a0;
  if (i === 1) return v.a1;
  if (i === 2) return v.a2;
  return v.rest[i - 3];
}

// Scalars use their JS primitive except for Rune, whose numeric payload

const none = variant0("Option", "None");
const some = value => new Variant("Option", "Some", 1, value, undefined, undefined, null);
const ok = value => new Variant("Result", "Ok", 1, value, undefined, undefined, null);
const err = value => new Variant("Result", "Err", 1, value, undefined, undefined, null);
const simd = (kind, lo, hi) => ({ k: "simd", kind, lo: BigInt.asIntN(64, lo), hi: BigInt.asIntN(64, hi) });

function loadSimdDv(dv, lo, hi) {
  dv.setBigInt64(0, lo, true);
  dv.setBigInt64(8, hi, true);
  return dv;
}

function viewToSimd(kind, dv) {
  return simd(kind, dv.getBigInt64(0, true), dv.getBigInt64(8, true));
}

function showSimd(v) {
  const dv = loadSimdDv(scratchF64Dv, v.lo, v.hi);
  if (v.kind === 0) {
    const out = [];
    for (let i = 0; i < 16; i++) out.push(String(dv.getUint8(i)));
    return "U8x16(" + out.join(", ") + ")";
  }
  if (v.kind === 1) {
    const out = [];
    for (let i = 0; i < 4; i++) out.push(String(dv.getInt32(i * 4, true)));
    return "I32x4(" + out.join(", ") + ")";
  }
  if (v.kind === 2) return `I64x2(${v.lo}, ${v.hi})`;
  if (v.kind === 3) {
    return `F64x2(${ocamlFloatString(dv.getFloat64(0, true))}, ${ocamlFloatString(dv.getFloat64(8, true))})`;
  }
  return invalid("simd kind " + v.kind);
}

function show(v) {
  const items = xs => xs.map(show).join(", ");
  switch (typeof v) {
    case "boolean": case "bigint": return String(v);
    case "number": return ocamlFloatString(v);
    case "string": return quote(v);
  }
  switch (v.k) {
    case "unit": return "unit";
    case "rune": return "'" + String.fromCodePoint(v.value) + "'";
    case "bytes": return "Bytes(" + ocamlEscapeBytes(v.data) + ")";
    case "range": return v.start + (v.inclusive ? ".." : "..<") + v.stop;
    case "failure": return "Failure(" + quote(v.message) + ", [" + items(v.suppressed.map(([s]) => s)) + "])";
    case "tuple": return "(" + items(v.items) + ")";
    case "variant": {
      if (v._wLayout !== null) materializeWasmVariant(v);
      if (v.len === 0) return "." + v.tag;
      if (v.len === 1) return "." + v.tag + "(" + show(v.a0) + ")";
      if (v.len === 2) return "." + v.tag + "(" + show(v.a0) + ", " + show(v.a1) + ")";
      if (v.len === 3) return "." + v.tag + "(" + show(v.a0) + ", " + show(v.a1) + ", " + show(v.a2) + ")";
      const parts = [show(v.a0), show(v.a1), show(v.a2)];
      for (let i = 0; i < v.rest.length; i++) parts.push(show(v.rest[i]));
      return "." + v.tag + "(" + parts.join(", ") + ")";
    }
    case "record": {
      const fs = v.schema.fields, vals = v.vals;
      const parts = new Array(fs.length);
      for (let i = 0; i < fs.length; i++) parts[i] = fs[i] + " = " + show(vals[i]);
      return "{" + parts.join(", ") + "}";
    }
    case "class": return "<" + v.owner + ">";
    case "list": return "[" + items(v.items) + "]";
    case "set": return "Set[" + items(v.ordered === null ? Array.from(primMap(v).keys()) : Array.from(v.ordered, e => e.key)) + "]";
    case "map": return "Map[" + items(v.ordered === null ? Array.from(primMap(v), ([k, item]) => tuple([k, item])) : Array.from(v.ordered, e => tuple([e.key, e.item]))) + "]";
    case "closure": return "<fn " + v.name + ">";
    case "evidence": return "<witness " + v.name + ">";
    case "mutable": return "<mutable collection>";
    case "builder": return "<builder>";
    case "slice": return "<ByteSlice>";
    case "cell": return "<cell>";
    case "atomic": return "<Atomic>";
    case "mutex": return "<Mutex>";
    case "guard": return "<MutexGuard>";
    case "channel": return "<Channel>";
    case "task": return "<Task>";
    case "scope": return "<scope>";
    case "hash": return "<HashState>";
    case "simd": return showSimd(v);
    default: return invalid("show " + v.k);
  }
}

function literal([kind, value]) {
  switch (kind) {
    case "unit": return unit;
    case "int": return BigInt(value);
    case "float": return bits64ToFloat(BigInt(value));
    case "bytes": return bytes(Uint8Array.from(value));
    case "bool": case "string": return value;
    case "rune": return makeRune(value);
    default: return invalid(kind);
  }
}

function intResult(at, mode, n) {
  const fits = n >= I64_MIN && n <= I64_MAX;
  switch (mode) {
    case "checked": return fits ? some(n) : none;
    case "wrapping": return BigInt.asIntN(64, n);
    case "saturating": return fits ? n : n < I64_MIN ? I64_MIN : I64_MAX;
    default:
      if (!fits) throw new Panic("integer overflow", at);
      return n;
  }
}

function intOp(at, mode, op, a, b) {
  let n;
  switch (op) {
    case "neg": n = -a; break;
    case "add": n = a + b; break;
    case "sub": n = a - b; break;
    case "mul": n = a * b; break;
    case "div": case "rem":
      if (b === 0n) {
        if (mode === "checked") return none;
        throw new Panic("division by zero", at);
      }
      if (mode === "checked" && a === I64_MIN && b === -1n) return none;
      n = op === "div" ? a / b : a % b;
      break;
    case "shl": case "shr": case "ushr":
      if (mode === "wrapping") b &= 63n;
      if (b < 0n || b > 63n) {
        if (mode === "checked") return none;
        throw new Panic("shift count out of range", at);
      }
      n = op === "shl" ? a << b : (op === "shr" ? a : BigInt.asUintN(64, a)) >> b;
      n = BigInt.asIntN(64, n);
      break;
    default: return invalid(op);
  }
  return intResult(at, mode, n);
}

function scalarString(value) {
  if (value === unit) return "unit";
  if (value.k === "rune") return String.fromCodePoint(value.value);
  if (value.k === "simd") return showSimd(value);
  return typeof value === "number" ? ocamlFloatString(value) : String(value);
}

function simdOp(at, op, args) {
  const dot = op.indexOf(".");
  if (dot < 0) return invalid(op);
  const prefix = op.slice(0, dot);
  const method = op.slice(dot + 1);
  const kind = prefix === "u8x16" ? 0 : prefix === "i32x4" ? 1 : prefix === "i64x2" ? 2 : prefix === "f64x2" ? 3 : -1;
  if (kind < 0) return invalid(op);
  if (method === "load_bytes" || method === "load_slice") {
    const mem = byteView(args[0]);
    const len = BigInt(mem.length);
    const offB = args[1];
    if (offB < 0n || offB > len || (len - offB) < 16n) throw new Panic("index out of bounds", at);
    const off = Number(offB);
    new Uint8Array(scratchSimdBufOut).set(mem.subarray(off, off + 16));
    return viewToSimd(kind, scratchSimdDvOut);
  }
  if (method === "from_bits") return simd(3, args[0].lo, args[0].hi);
  if (method === "splat") {
    if (kind === 2) return simd(2, args[0], args[0]);
    if (kind === 3) {
      const b = floatBits64(args[0]);
      return simd(3, b, b);
    }
    const dv = scratchSimdDvOut;
    if (kind === 0) {
      const b = Number(args[0] & 0xffn);
      for (let i = 0; i < 16; i++) dv.setUint8(i, b);
    } else {
      const x = Number(BigInt.asIntN(32, args[0]));
      for (let i = 0; i < 4; i++) dv.setInt32(i * 4, x, true);
    }
    return viewToSimd(kind, dv);
  }
  if (method === "from_lanes") {
    if (kind === 2) return simd(2, args[0], args[1]);
    if (kind === 3) return simd(3, floatBits64(args[0]), floatBits64(args[1]));
    const dv = scratchSimdDvOut;
    if (kind === 0) for (let i = 0; i < 16; i++) dv.setUint8(i, Number(args[i] & 0xffn));
    else for (let i = 0; i < 4; i++) dv.setInt32(i * 4, Number(BigInt.asIntN(32, args[i])), true);
    return viewToSimd(kind, dv);
  }
  const a = args[0];
  switch (method) {
    case "to_bytes": {
      const buf = new ArrayBuffer(16);
      const dv = new DataView(buf);
      dv.setBigInt64(0, a.lo, true);
      dv.setBigInt64(8, a.hi, true);
      return bytes(new Uint8Array(buf));
    }
    case "to_u8x16": return simd(0, a.lo, a.hi);
    case "to_i32x4": return simd(1, a.lo, a.hi);
    case "to_i64x2": case "to_bits": return simd(2, a.lo, a.hi);
    case "to_f64x2": return simd(3, a.lo, a.hi);
    case "not": return simd(kind, ~a.lo, ~a.hi);
    case "and": return simd(kind, a.lo & args[1].lo, a.hi & args[1].hi);
    case "or": return simd(kind, a.lo | args[1].lo, a.hi | args[1].hi);
    case "xor": return simd(kind, a.lo ^ args[1].lo, a.hi ^ args[1].hi);
    case "bitselect":
      return simd(kind, (a.lo & args[1].lo) | ((~a.lo) & args[2].lo), (a.hi & args[1].hi) | ((~a.hi) & args[2].hi));
  }
  if (kind === 2) {
    if (method === "extract") return (Number(args[1]) & 1) === 0 ? a.lo : a.hi;
    if (method === "replace") return (Number(args[1]) & 1) === 0 ? simd(2, args[2], a.hi) : simd(2, a.lo, args[2]);
    if (method === "wrapping_sum") return BigInt.asIntN(64, a.lo + a.hi);
    if (method === "neg") return simd(2, -a.lo, -a.hi);
    if (method === "shl" || method === "shr" || method === "ushr") {
      const sh = BigInt(Number(args[1] & 63n));
      if (method === "shl") return simd(2, a.lo << sh, a.hi << sh);
      if (method === "shr") return simd(2, a.lo >> sh, a.hi >> sh);
      return simd(2, BigInt.asUintN(64, a.lo) >> sh, BigInt.asUintN(64, a.hi) >> sh);
    }
    const b = args[1];
    switch (method) {
      case "add": return simd(2, a.lo + b.lo, a.hi + b.hi);
      case "sub": return simd(2, a.lo - b.lo, a.hi - b.hi);
      case "mul": return simd(2, a.lo * b.lo, a.hi * b.hi);
      case "eq_mask": return simd(2, a.lo === b.lo ? -1n : 0n, a.hi === b.hi ? -1n : 0n);
      case "lt_mask": return simd(2, a.lo < b.lo ? -1n : 0n, a.hi < b.hi ? -1n : 0n);
      case "le_mask": return simd(2, a.lo <= b.lo ? -1n : 0n, a.hi <= b.hi ? -1n : 0n);
      case "gt_mask": return simd(2, a.lo > b.lo ? -1n : 0n, a.hi > b.hi ? -1n : 0n);
      case "ge_mask": return simd(2, a.lo >= b.lo ? -1n : 0n, a.hi >= b.hi ? -1n : 0n);
      default: return invalid(op);
    }
  }
  const dvA = loadSimdDv(scratchF64Dv, a.lo, a.hi);
  if (method === "extract") {
    const idx = Number(args[1]);
    if (kind === 0) return BigInt(dvA.getUint8(idx & 15));
    if (kind === 1) return BigInt(dvA.getInt32((idx & 3) * 4, true));
    return dvA.getFloat64((idx & 1) * 8, true);
  }
  if (method === "replace") {
    const idx = Number(args[1]);
    if (kind === 0) dvA.setUint8(idx & 15, Number(args[2] & 0xffn));
    else if (kind === 1) dvA.setInt32((idx & 3) * 4, Number(BigInt.asIntN(32, args[2])), true);
    else dvA.setFloat64((idx & 1) * 8, args[2], true);
    return viewToSimd(kind, dvA);
  }
  const out = scratchSimdDvOut;
  if (kind === 0) {
    if (method === "sum_u64" || method === "wrapping_sum") {
      let s = 0;
      for (let i = 0; i < 16; i++) s += dvA.getUint8(i);
      return BigInt(method === "wrapping_sum" ? (s & 0xff) : s);
    }
    if (method === "shl" || method === "shr") {
      const sh = Number(args[1] & 7n);
      for (let i = 0; i < 16; i++) {
        const x = dvA.getUint8(i);
        out.setUint8(i, method === "shl" ? ((x << sh) & 0xff) : ((x >>> sh) & 0xff));
      }
      return viewToSimd(0, out);
    }
    const dvB = loadSimdDv(scratchSimdDvB, args[1].lo, args[1].hi);
    for (let i = 0; i < 16; i++) {
      const x = dvA.getUint8(i), y = dvB.getUint8(i);
      let r = 0;
      switch (method) {
        case "add": r = (x + y) & 0xff; break;
        case "sub": r = (x - y) & 0xff; break;
        case "mul": r = (x * y) & 0xff; break;
        case "sat_add": r = Math.min(255, x + y); break;
        case "sat_sub": r = Math.max(0, x - y); break;
        case "min": r = Math.min(x, y); break;
        case "max": r = Math.max(x, y); break;
        case "eq_mask": r = x === y ? 0xff : 0; break;
        case "lt_mask": r = x < y ? 0xff : 0; break;
        case "le_mask": r = x <= y ? 0xff : 0; break;
        case "gt_mask": r = x > y ? 0xff : 0; break;
        case "ge_mask": r = x >= y ? 0xff : 0; break;
        default: return invalid(op);
      }
      out.setUint8(i, r);
    }
    return viewToSimd(0, out);
  }
  if (kind === 1) {
    if (method === "wrapping_sum" || method === "sum_i64") {
      let s = 0n;
      for (let i = 0; i < 4; i++) {
        const x = BigInt(dvA.getInt32(i * 4, true));
        s = method === "wrapping_sum" ? BigInt.asIntN(32, s + x) : (s + x);
      }
      return s;
    }
    if (method === "neg") {
      for (let i = 0; i < 4; i++) out.setInt32(i * 4, (-dvA.getInt32(i * 4, true)) | 0, true);
      return viewToSimd(1, out);
    }
    if (method === "shl" || method === "shr" || method === "ushr") {
      const sh = Number(args[1] & 31n);
      for (let i = 0; i < 4; i++) {
        const x = dvA.getInt32(i * 4, true);
        out.setInt32(i * 4, method === "shl" ? (x << sh) : method === "shr" ? (x >> sh) : (x >>> sh), true);
      }
      return viewToSimd(1, out);
    }
    const dvB = loadSimdDv(scratchSimdDvB, args[1].lo, args[1].hi);
    for (let i = 0; i < 4; i++) {
      const x = dvA.getInt32(i * 4, true), y = dvB.getInt32(i * 4, true);
      let r = 0;
      switch (method) {
        case "add": r = (x + y) | 0; break;
        case "sub": r = (x - y) | 0; break;
        case "mul": r = Math.imul(x, y); break;
        case "sat_add": r = Math.max(-2147483648, Math.min(2147483647, x + y)); break;
        case "sat_sub": r = Math.max(-2147483648, Math.min(2147483647, x - y)); break;
        case "min": r = Math.min(x, y); break;
        case "max": r = Math.max(x, y); break;
        case "eq_mask": r = x === y ? -1 : 0; break;
        case "lt_mask": r = x < y ? -1 : 0; break;
        case "le_mask": r = x <= y ? -1 : 0; break;
        case "gt_mask": r = x > y ? -1 : 0; break;
        case "ge_mask": r = x >= y ? -1 : 0; break;
        default: return invalid(op);
      }
      out.setInt32(i * 4, r, true);
    }
    return viewToSimd(1, out);
  }
  // kind === 3 (F64x2)
  const a0 = dvA.getFloat64(0, true), a1 = dvA.getFloat64(8, true);
  if (method === "sum") return a0 + a1;
  if (method === "neg") return simd(3, a.lo ^ (-9223372036854775808n), a.hi ^ (-9223372036854775808n));
  if (method === "abs") return simd(3, a.lo & 0x7fffffffffffffffn, a.hi & 0x7fffffffffffffffn);
  if (method === "sqrt") {
    const r0 = Math.sqrt(a0), r1 = Math.sqrt(a1);
    return simd(3, Number.isNaN(r0) ? QNAN_BITS : floatBits64(r0), Number.isNaN(r1) ? QNAN_BITS : floatBits64(r1));
  }
  const dvB = loadSimdDv(scratchSimdDvB, args[1].lo, args[1].hi);
  const b0 = dvB.getFloat64(0, true), b1 = dvB.getFloat64(8, true);
  if (method.endsWith("_mask")) {
    const cmp = (x, y) => {
      switch (method) {
        case "eq_mask": return x === y ? -1n : 0n;
        case "lt_mask": return x < y ? -1n : 0n;
        case "le_mask": return x <= y ? -1n : 0n;
        case "gt_mask": return x > y ? -1n : 0n;
        case "ge_mask": return x >= y ? -1n : 0n;
        default: return invalid(op);
      }
    };
    return simd(2, cmp(a0, b0), cmp(a1, b1));
  }
  const fminBits = (x, y) => {
    if (Number.isNaN(x) || Number.isNaN(y)) return QNAN_BITS;
    if (x === 0 && y === 0) return (Object.is(x, -0) || Object.is(y, -0)) ? -9223372036854775808n : 0n;
    return floatBits64(x < y ? x : y);
  };
  const fmaxBits = (x, y) => {
    if (Number.isNaN(x) || Number.isNaN(y)) return QNAN_BITS;
    if (x === 0 && y === 0) return (Object.is(x, 0) || Object.is(y, 0)) ? 0n : -9223372036854775808n;
    return floatBits64(x > y ? x : y);
  };
  const fbin = (x, y) => {
    switch (method) {
      case "add": return floatBits64(x + y);
      case "sub": return floatBits64(x - y);
      case "mul": return floatBits64(x * y);
      case "div": return floatBits64(x / y);
      case "min": return fminBits(x, y);
      case "max": return fmaxBits(x, y);
      default: return invalid(op);
    }
  };
  return simd(3, fbin(a0, b0), fbin(a1, b1));
}

function numberMember(at, op, a, b) {
  switch (op) {
    case "to_bits": return floatBits64(a);
    case "to_int":
      if (!(a >= -(2 ** 63) && a < 2 ** 63)) throw new Panic("float to int out of range", at);
      return BigInt(Math.trunc(a));
    case "to_string": return scalarString(a);
    case "to_float": return Number(a);
    default: {
      const [mode, operation] = op.split("_");
      return intOp(at, mode, operation, a, b);
    }
  }
}

const intOps = new Map(Object.entries({
  "+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem",
  "<<": "shl", ">>": "shr", ">>>": "ushr",
}));

function binary(at, op, a, b) {
  if (typeof a === "bigint" && intOps.has(op)) return intOp(at, null, intOps.get(op), a, b);
  if (typeof a === "string") {
    a = bytesCompare(utf8Encoder.encode(a), utf8Encoder.encode(b));
    b = 0;
  } else if (a.k === "rune") {
    a = a.value;
    b = b.value;
  }
  switch (op) {
    case "+": return a + b;
    case "-": return a - b;
    case "*": return a * b;
    case "/": return a / b;
    case "&": return a & b;
    case "|": return a | b;
    case "^": return a ^ b;
    case "&&": return a && b;
    case "||": return a || b;
    case "<": return a < b;
    case "<=": return a <= b;
    case ">": return a > b;
    case ">=": return a >= b;
    case "..": case "..<": return { k: "range", start: a, stop: b, inclusive: op === ".." };
    default: return invalid(op);
  }
}

// Hash buckets use portable Keel hashes. Primitive keys (String/Int/Bool) use
// a direct JS Map for O(1) lookup without UTF-8 encoding or BigInt FNV hashing.
// While ordered === null, the table holds only primitive keys and stores
// key -> item directly in prim (preserving JS Map insertion order with zero
// wrapper entry objects, zero Set overhead, and native Map CoW clone).
// If a non-primitive key is ever inserted, promoteTableToMixed upgrades in place.
const OVERLAY_MIN_BASE = 256;
const OVERLAY_MAX_DELTA = 512;
class Table {
  constructor(k, prim, base = null, size = 0) {
    this.k = k;
    this.ordered = null;
    this.buckets = null;
    this.prim = prim;
    this.shared = false;
    this._entries = null;
    this._base = base;
    this._size = size;
  }
}
const table = k => new Table(k, new Map());
const tableSize = v => v.ordered === null ? (v._base === null ? v.prim.size : v._size) : v.ordered.size;

function flattenOverlay(v) {
  const flat = new Map(v._base.prim);
  for (const [k, item] of v.prim) flat.set(k, item);
  return new Table(v.k, flat);
}

function primMap(v) {
  if (v._base === null) return v.prim;
  const flat = new Map(v._base.prim);
  for (const [k, item] of v.prim) flat.set(k, item);
  return flat;
}

function promoteTableToMixed(t) {
  if (t._base !== null) {
    t.prim = primMap(t);
    t._base = null;
    t._size = 0;
  }
  const ordered = new Set();
  const buckets = new Map();
  for (const [k, item] of t.prim) {
    const entry = { hash: null, key: k, item };
    t.prim.set(k, entry);
    ordered.add(entry);
  }
  t.ordered = ordered;
  t.buckets = buckets;
}

function isPrimKey(key) {
  const t = typeof key;
  return t === "string" || t === "bigint" || t === "boolean";
}

function primKeyHash(v) {
  if (typeof v === "bigint") return fnvInt64(fnvByte(FNV_OFFSET, 3), v);
  if (typeof v === "boolean") return fnvByte(fnvByte(FNV_OFFSET, 2), Number(v));
  return writeStringUtf8Hash(FNV_OFFSET, v);
}

function entryHash(e) {
  return e.hash !== null ? e.hash : (e.hash = primKeyHash(e.key));
}

function addPrimEntry(t, key, item, hash = null) {
  const entry = { hash, key, item };
  t.prim.set(key, entry);
  t.ordered.add(entry);
}

function addEntry(t, hash, key, item) {
  if (t.ordered === null) promoteTableToMixed(t);
  const entry = { hash, key, item };
  let bucket = t.buckets.get(hash);
  if (!bucket) { bucket = []; t.buckets.set(hash, bucket); }
  bucket.unshift(entry);
  t.ordered.add(entry);
}

function tablePrimGetFromContents(t, key) {
  const found = t.prim.get(key);
  if (found !== undefined) return some(t.ordered === null ? found : found.item);
  const base = t._base;
  if (base !== null) {
    const bf = base.prim.get(key);
    if (bf !== undefined) return some(bf);
  }
  return none;
}

function tablePrimGetUnboxed(t, key) {
  const found = t.prim.get(key);
  if (found !== undefined) return t.ordered === null ? found : found.item;
  const base = t._base;
  return base !== null ? base.prim.get(key) : undefined;
}

function tablePrimContainsDirect(recv, key) {
  const t = recv.k === "mutable" ? recv.value : (recv.k === "map" || recv.k === "set" ? recv : contents(recv));
  if (t.prim.has(key)) return true;
  return t._base !== null && t._base.prim.has(key);
}

function tablePrimRemoveDirect(recv, key, discard = false) {
  const fv = recv.value;
  if (fv !== undefined && !fv.shared && fv.ordered === null && fv._base === null) {
    if (fv.k === "map") {
      if (discard) {
        if (!fv.prim.delete(key)) return none;
        fv._entries = null;
        if (recv.k === "mutable") ++recv.version;
        return unit;
      }
      const old = fv.prim.get(key);
      if (old === undefined) return none;
      fv.prim.delete(key);
      fv._entries = null;
      if (recv.k === "mutable") ++recv.version;
      return some(old);
    }
    if (fv.k === "set") {
      if (!fv.prim.delete(key)) return false;
      fv._entries = null;
      if (recv.k === "mutable") ++recv.version;
      return true;
    }
  }
  const v = contents(recv);
  const inBase = v._base !== null && v._base.prim.has(key);
  if (!v.prim.has(key) && !inBase) return v.k === "map" ? none : false;
  const t = writableTable(recv, inBase);
  if (t.ordered === null) {
    const old = t.prim.get(key);
    t.prim.delete(key);
    if (t._base !== null) t._size--;
    if (recv.k === "mutable") ++recv.version;
    return t.k === "map" ? (discard ? unit : some(old)) : true;
  }
  const found = t.prim.get(key);
  t.ordered.delete(found);
  t.prim.delete(key);
  if (recv.k === "mutable") ++recv.version;
  return t.k === "map" ? (discard ? unit : some(found.item)) : true;
}

function tablePrimRemoveUnboxed(recv, key) {
  const fv = recv.value;
  if (fv !== undefined && !fv.shared && fv.ordered === null && fv._base === null && fv.k === "map") {
    const old = fv.prim.get(key);
    if (old === undefined) return undefined;
    fv.prim.delete(key);
    fv._entries = null;
    if (recv.k === "mutable") ++recv.version;
    return old;
  }
  const v = contents(recv);
  const inBase = v._base !== null && v._base.prim.has(key);
  if (!v.prim.has(key) && !inBase) return undefined;
  const t = writableTable(recv, inBase);
  if (t.ordered === null) {
    const old = t.prim.get(key);
    t.prim.delete(key);
    if (t._base !== null) t._size--;
    if (recv.k === "mutable") ++recv.version;
    return old;
  }
  const found = t.prim.get(key);
  t.ordered.delete(found);
  t.prim.delete(key);
  if (recv.k === "mutable") ++recv.version;
  return found.item;
}

function tablePrimInsertDirect(recv, key, value, discard = false) {
  const fv = recv.value;
  if (fv !== undefined && !fv.shared && fv.ordered === null && fv._base === null) {
    if (fv.k === "map") {
      if (discard) {
        fv.prim.set(key, value);
        fv._entries = null;
        if (recv.k === "mutable") ++recv.version;
        return unit;
      }
      const found = fv.prim.get(key);
      fv.prim.set(key, value);
      fv._entries = null;
      if (recv.k === "mutable") ++recv.version;
      return found === undefined ? none : some(found);
    }
    if (fv.k === "set") {
      if (fv.prim.has(key)) return false;
      fv.prim.set(key, unit);
      fv._entries = null;
      if (recv.k === "mutable") ++recv.version;
      return true;
    }
  }
  let t = writableTable(recv, false);
  if (t.ordered === null) {
    if (t._base !== null) {
      if (t.prim.size >= OVERLAY_MAX_DELTA) {
        t = flattenOverlay(t);
        recv.value = t;
      } else {
        const found = t.prim.get(key);
        if (found !== undefined) {
          if (t.k === "set") return false;
          const prev = discard ? unit : some(found);
          t.prim.set(key, value);
          if (recv.k === "mutable") ++recv.version;
          return prev;
        }
        const bfound = t._base.prim.get(key);
        if (bfound !== undefined) {
          if (t.k === "set") return false;
          const prev = discard ? unit : some(bfound);
          t.prim.set(key, value);
          if (recv.k === "mutable") ++recv.version;
          return prev;
        }
        t.prim.set(key, t.k === "set" ? unit : value);
        t._size++;
        if (recv.k === "mutable") ++recv.version;
        return t.k === "set" ? true : none;
      }
    }
    if (t.k === "set") {
      if (!t.prim.has(key)) {
        t.prim.set(key, unit);
        if (recv.k === "mutable") ++recv.version;
        return true;
      }
      return false;
    }
    if (discard) {
      t.prim.set(key, value);
      if (recv.k === "mutable") ++recv.version;
      return unit;
    }
    const found = t.prim.get(key);
    t.prim.set(key, value);
    if (recv.k === "mutable") ++recv.version;
    return found === undefined ? none : some(found);
  }
  const found = t.prim.get(key);
  if (t.k === "set") {
    if (found === undefined) {
      addPrimEntry(t, key, unit, null);
      if (recv.k === "mutable") ++recv.version;
      return true;
    }
    return false;
  }
  if (found === undefined) {
    addPrimEntry(t, key, value, null);
    if (recv.k === "mutable") ++recv.version;
    return none;
  }
  const prev = discard ? unit : some(found.item);
  found.item = value;
  if (recv.k === "mutable") ++recv.version;
  return prev;
}

function tablePrimOp(t, op, key, value, discard = false) {
  const found = t.prim.get(key);
  if (t.ordered === null) {
    switch (op) {
      case "get": return [found !== undefined ? some(found) : none, false];
      case "contains": return [found !== undefined, false];
      case "insert": {
        if (t.k === "set") {
          if (found === undefined) {
            t.prim.set(key, unit);
            return [true, true];
          }
          return [false, false];
        }
        if (found === undefined) {
          t.prim.set(key, value);
          return [none, true];
        }
        const prev = discard ? unit : some(found);
        t.prim.set(key, value);
        return [prev, true];
      }
      case "remove": {
        if (found === undefined) return [t.k === "map" ? none : false, false];
        t.prim.delete(key);
        return [t.k === "map" ? (discard ? unit : some(found)) : true, true];
      }
      default: return invalid(op);
    }
  }
  switch (op) {
    case "get": return [found !== undefined ? some(found.item) : none, false];
    case "contains": return [found !== undefined, false];
    case "insert": {
      if (t.k === "set") {
        if (found === undefined) {
          addPrimEntry(t, key, unit, null);
          return [true, true];
        }
        return [false, false];
      }
      if (found === undefined) {
        addPrimEntry(t, key, value, null);
        return [none, true];
      }
      const prev = discard ? unit : some(found.item);
      found.item = value;
      return [prev, true];
    }
    case "remove": {
      if (found === undefined) return [t.k === "map" ? none : false, false];
      t.ordered.delete(found);
      t.prim.delete(key);
      return [t.k === "map" ? (discard ? unit : some(found.item)) : true, true];
    }
    default: return invalid(op);
  }
}

function writeData(h, tag, data) {
  return fnvWriteBytes(h, tag, data);
}

function writeStringUtf8Hash(h, s) {
  const n = s.length;
  for (let i = 0; i < n; i++) {
    if (s.charCodeAt(i) >= 0x80) return fnvWriteBytes(h, 0x53, n <= 64 ? encodeUtf8Short(s) : utf8Encoder.encode(s));
  }
  return fnvWriteAscii(h, 0x53, s);
}

function* hashValue(call, h, v) {
  switch (typeof v) {
    case "bigint": return fnvInt64(fnvByte(h, 3), v);
    case "boolean": return fnvByte(fnvByte(h, 2), Number(v));
    case "string": return writeStringUtf8Hash(h, v);
  }
  switch (v.k) {
    case "unit": return fnvByte(h, 1);
    case "rune": return fnvInt64(fnvByte(h, 5), BigInt(v.value));
    case "bytes": return writeData(h, 0x42, v.data);
    case "simd":
      if (v.kind === 3) return invalid("value has no inherent Hashable");
      return fnvInt64(fnvInt64(fnvByte(h, 0x30 + v.kind), v.lo), v.hi);
    case "tuple": case "list":
      h = fnvInt64(fnvByte(h, v.k === "tuple" ? 0x18 : 0x14), BigInt(v.items.length));
      for (const x of v.items) h = yield* hashValue(call, h, x);
      return h;
    case "variant":
      if (v.owner === "Option") {
        if (v.tag === "None") return fnvByte(h, 0x10);
        return yield* hashValue(call, fnvByte(h, 0x11), v.a0);
      }
      if (v.owner === "Result") {
        return yield* hashValue(call, fnvByte(h, v.tag === "Ok" ? 0x12 : 0x13), v.a0);
      }
      // Nominal enum and record keys use their inherent implementation.
    case "record": {
      const state = { k: "hash", value: h };
      yield call(v.owner + ".hash", [v, state]);
      return state.value;
    }
    case "set": case "map": {
      let sum = 0n;
      if (v.ordered === null) {
        const pm = primMap(v);
        for (const [k, item] of pm) {
          const eh = primKeyHash(k);
          sum += v.k === "set" ? eh : yield* hashValue(call, fnvInt64(FNV_OFFSET, eh), item);
        }
        h = fnvInt64(fnvByte(h, v.k === "set" ? 0x15 : 0x16), BigInt(pm.size));
        return fnvInt64(h, sum);
      }
      for (const e of v.ordered) {
        const eh = entryHash(e);
        sum += v.k === "set" ? eh : yield* hashValue(call, fnvInt64(FNV_OFFSET, eh), e.item);
      }
      h = fnvInt64(fnvByte(h, v.k === "set" ? 0x15 : 0x16), BigInt(v.ordered.size));
      return fnvInt64(h, sum);
    }
    default: return invalid("value has no inherent Hashable");
  }
}

function callSync2Direct(rt, sp, depth, at, sc, owner, suffix, a0, a1) {
  let fnObj;
  if (sc !== undefined) {
    const prop = suffix === ".eq" ? "_eqFn" : "_hashFn";
    fnObj = sc[prop];
    if (fnObj === undefined) fnObj = sc[prop] = rt.functions.get(owner + suffix) ?? null;
  } else {
    fnObj = rt.functions.get(owner + suffix) ?? null;
  }
  if (!fnObj) return rt.callSyncByName(depth + 1, at, owner + suffix, [a0, a1]);
  const nd = depth + 1;
  if (nd > rt.maxDepth) throw new Panic("stack overflow", at);
  if (!fnObj.canSuspend && nd < 128) {
    let cj = fnObj._jit;
    if (cj === undefined) {
      if (!fnObj.vmCode) rt.ensureVmOps(fnObj);
      if ((fnObj._jitCalls = (fnObj._jitCalls || 0) + 1) >= (fnObj.hasLoop ? 1 : 32)) {
        cj = rt.compileSyncVmFn(fnObj);
      }
    }
    if (cj) return cj(rt, nd, sp + 1, a0, a1);
  }
  const sv = rt.vmSp;
  rt.vmSp = sp + 1;
  try { return rt.callSync(null, null, nd, at, fnObj, [a0, a1], 2); }
  finally { rt.vmSp = sv; }
}

function hashValueRt(rt, sp, depth, at, h, v) {
  switch (typeof v) {
    case "bigint": return fnvTagInt64(h, 3, v);
    case "boolean": return fnvByte(fnvByte(h, 2), Number(v));
    case "string": return writeStringUtf8Hash(h, v);
  }
  switch (v.k) {
    case "unit": return fnvByte(h, 1);
    case "rune": return fnvTagInt64(h, 5, BigInt(v.value));
    case "bytes": return writeData(h, 0x42, v.data);
    case "simd":
      if (v.kind === 3) return invalid("value has no inherent Hashable");
      return fnvInt64(fnvInt64(fnvByte(h, 0x30 + v.kind), v.lo), v.hi);
    case "tuple": case "list": {
      const items = v.items;
      h = fnvTagInt64(h, v.k === "tuple" ? 0x18 : 0x14, BigInt(items.length));
      for (let i = 0; i < items.length; i++) h = hashValueRt(rt, sp, depth, at, h, items[i]);
      return h;
    }
    case "variant":
      if (v.owner === "Option") {
        if (v.tag === "None") return fnvByte(h, 0x10);
        return hashValueRt(rt, sp, depth, at, fnvByte(h, 0x11), v.a0);
      }
      if (v.owner === "Result") {
        return hashValueRt(rt, sp, depth, at, fnvByte(h, v.tag === "Ok" ? 0x12 : 0x13), v.a0);
      }
    case "record": {
      const state = { k: "hash", value: h };
      callSync2Direct(rt, sp, depth, at, v.schema, v.owner, ".hash", v, state);
      return state.value;
    }
    case "set": case "map": {
      let sum = 0n;
      if (v.ordered === null) {
        const pm = primMap(v);
        for (const [k, item] of pm) {
          const eh = primKeyHash(k);
          sum += v.k === "set" ? eh : hashValueRt(rt, sp, depth, at, fnvInt64(FNV_OFFSET, eh), item);
        }
        h = fnvTagInt64(h, v.k === "set" ? 0x15 : 0x16, BigInt(pm.size));
        return fnvInt64(h, sum);
      }
      for (const e of v.ordered) {
        const eh = entryHash(e);
        sum += v.k === "set" ? eh : hashValueRt(rt, sp, depth, at, fnvInt64(FNV_OFFSET, eh), e.item);
      }
      h = fnvTagInt64(h, v.k === "set" ? 0x15 : 0x16, BigInt(v.ordered.size));
      return fnvInt64(h, sum);
    }
    default: return invalid("value has no inherent Hashable");
  }
}

function equalFullRt(rt, sp, depth, at, key, a, b) {
  if (typeof a !== "object" || typeof b !== "object") return a === b;
  if (a.k !== b.k) return false;
  switch (a.k) {
    case "unit": return true;
    case "rune": return a.value === b.value;
    case "bytes": return bytesEqual(a.data, b.data);
    case "simd":
      if (a.kind !== b.kind) return false;
      if (a.kind === 3) return bits64ToFloat(a.lo) === bits64ToFloat(b.lo) && bits64ToFloat(a.hi) === bits64ToFloat(b.hi);
      return a.lo === b.lo && a.hi === b.hi;
    case "range": return a.start === b.start && a.stop === b.stop && a.inclusive === b.inclusive;
    case "failure":
      return a.message === b.message && a.suppressed.length === b.suppressed.length &&
        a.suppressed.every(([message], i) => message === b.suppressed[i][0]);
    case "record": case "variant":
      if (a.owner !== b.owner) return false;
      if (key && a.owner !== "Option" && a.owner !== "Result") {
        return callSync2Direct(rt, sp, depth, at, a.schema, a.owner, ".eq", a, b);
      }
      if (a.k === "record") {
        const av = a.vals, bv = b.vals;
        for (let i = 0; i < av.length; i++) if (!equalFullRt(rt, sp, depth, at, key, av[i], bv[i])) return false;
        return true;
      }
      if (a.tag !== b.tag || a.len !== b.len) return false;
      if (a.len === 0) return true;
      if (a._wLayout !== null) materializeWasmVariant(a);
      if (b._wLayout !== null) materializeWasmVariant(b);
      if (!equalFullRt(rt, sp, depth, at, key, a.a0, b.a0)) return false;
      if (a.len === 1) return true;
      if (!equalFullRt(rt, sp, depth, at, key, a.a1, b.a1)) return false;
      if (a.len === 2) return true;
      if (!equalFullRt(rt, sp, depth, at, key, a.a2, b.a2)) return false;
      if (a.len === 3) return true;
      for (let i = 0; i < a.rest.length; ++i) if (!equalFullRt(rt, sp, depth, at, key, a.rest[i], b.rest[i])) return false;
      return true;
    case "list": case "tuple": {
      const ai = a.items, bi = b.items;
      if (ai.length !== bi.length) return false;
      for (let i = 0; i < ai.length; ++i) if (!equalFullRt(rt, sp, depth, at, key, ai[i], bi[i])) return false;
      return true;
    }
    case "map": case "set": {
      if (tableSize(a) !== tableSize(b)) return false;
      const bPrim = b.ordered === null, bBase = b._base;
      const lookupB = k => {
        const hit = b.prim.get(k);
        if (hit !== undefined) return bPrim ? hit : hit.item;
        return bBase !== null ? bBase.prim.get(k) : undefined;
      };
      if (a.ordered === null) {
        for (const [k, item] of primMap(a)) {
          const other = lookupB(k);
          if (other === undefined) return false;
          if (a.k === "map" && !equalFullRt(rt, sp, depth, at, key, item, other)) return false;
        }
        return true;
      }
      for (const e of a.ordered) {
        if (isPrimKey(e.key)) {
          const other = lookupB(e.key);
          if (other === undefined) return false;
          if (a.k === "map" && !equalFullRt(rt, sp, depth, at, key, e.item, other)) return false;
        } else {
          const other = findEntryRt(rt, sp, depth, at, b, entryHash(e), e.key);
          if (!other || (a.k === "map" && !equalFullRt(rt, sp, depth, at, key, e.item, other.item))) return false;
        }
      }
      return true;
    }
    default: return false;
  }
}

function findEntryRt(rt, sp, depth, at, t, hash, key) {
  if (t.buckets === null) return undefined;
  const bucket = t.buckets.get(hash);
  if (!bucket) return undefined;
  for (let i = 0; i < bucket.length; i++) {
    const e = bucket[i];
    if (equalFullRt(rt, sp, depth, at, true, e.key, key)) return e;
  }
  return undefined;
}

function tableNonPrimOp(rt, sp, depth, at, op, recv, key, value, discard, unbox) {
  const isMut = op === "insert" || op === "remove";
  const t = isMut ? writableTable(recv) : (recv.k === "mutable" ? recv.value : (recv.k === "map" || recv.k === "set" ? recv : contents(recv)));
  const hash = hashValueRt(rt, sp, depth, at, FNV_OFFSET, key);
  const found = findEntryRt(rt, sp, depth, at, t, hash, key);
  if (op === "get") {
    if (unbox) return found ? found.item : undefined;
    return found ? some(found.item) : none;
  }
  if (op === "contains") return !!found;
  if (op === "insert") {
    const prev = found && !discard ? some(found.item) : (discard ? unit : none);
    if (!found) addEntry(t, hash, key, value ?? unit);
    else if (t.k === "map") found.item = value;
    if ((t.k === "map" || !found) && recv.k === "mutable") ++recv.version;
    return t.k === "map" ? prev : !found;
  }
  // remove
  if (found) {
    t.ordered.delete(found);
    const bucket = t.buckets.get(hash);
    bucket.splice(bucket.indexOf(found), 1);
    if (!bucket.length) t.buckets.delete(hash);
    if (recv.k === "mutable") ++recv.version;
  }
  if (unbox) return found ? found.item : undefined;
  return t.k === "map" ? (found ? (discard ? unit : some(found.item)) : none) : !!found;
}

function hashValueSync(syncCall, h, v) {
  switch (typeof v) {
    case "bigint": return fnvTagInt64(h, 3, v);
    case "boolean": return fnvByte(fnvByte(h, 2), Number(v));
    case "string": return writeStringUtf8Hash(h, v);
  }
  switch (v.k) {
    case "unit": return fnvByte(h, 1);
    case "rune": return fnvTagInt64(h, 5, BigInt(v.value));
    case "bytes": return writeData(h, 0x42, v.data);
    case "simd":
      if (v.kind === 3) return invalid("value has no inherent Hashable");
      return fnvInt64(fnvInt64(fnvByte(h, 0x30 + v.kind), v.lo), v.hi);
    case "tuple": case "list":
      h = fnvInt64(fnvByte(h, v.k === "tuple" ? 0x18 : 0x14), BigInt(v.items.length));
      for (let i = 0; i < v.items.length; i++) h = hashValueSync(syncCall, h, v.items[i]);
      return h;
    case "variant":
      if (v.owner === "Option") {
        if (v.tag === "None") return fnvByte(h, 0x10);
        return hashValueSync(syncCall, fnvByte(h, 0x11), v.a0);
      }
      if (v.owner === "Result") {
        return hashValueSync(syncCall, fnvByte(h, v.tag === "Ok" ? 0x12 : 0x13), v.a0);
      }
      // Nominal enum and record keys use their inherent implementation.
    case "record": {
      const state = { k: "hash", value: h };
      syncCall(v.owner + ".hash", [v, state]);
      return state.value;
    }
    case "set": case "map": {
      let sum = 0n;
      if (v.ordered === null) {
        const pm = primMap(v);
        for (const [k, item] of pm) {
          const eh = primKeyHash(k);
          sum += v.k === "set" ? eh : hashValueSync(syncCall, fnvInt64(FNV_OFFSET, eh), item);
        }
        h = fnvInt64(fnvByte(h, v.k === "set" ? 0x15 : 0x16), BigInt(pm.size));
        return fnvInt64(h, sum);
      }
      for (const e of v.ordered) {
        const eh = entryHash(e);
        sum += v.k === "set" ? eh : hashValueSync(syncCall, fnvInt64(FNV_OFFSET, eh), e.item);
      }
      h = fnvInt64(fnvByte(h, v.k === "set" ? 0x15 : 0x16), BigInt(v.ordered.size));
      return fnvInt64(h, sum);
    }
    default: return invalid("value has no inherent Hashable");
  }
}

function* findEntry(call, t, hash, key) {
  if (t.buckets === null) return undefined;
  const bucket = t.buckets.get(hash);
  if (!bucket) return undefined;
  for (const e of bucket) {
    if (yield* equal(call, true, e.key, key)) return e;
  }
}

function findEntrySync(syncCall, t, hash, key) {
  if (t.buckets === null) return undefined;
  const bucket = t.buckets.get(hash);
  if (!bucket) return undefined;
  for (let i = 0; i < bucket.length; i++) {
    const e = bucket[i];
    if (equalFullSync(syncCall, true, e.key, key)) return e;
  }
  return undefined;
}

function* equal(call, key, a, b) {
  if (typeof a !== "object" || typeof b !== "object") return a === b;
  if (a.k !== b.k) return false;
  switch (a.k) {
    case "unit": return true;
    case "rune": return a.value === b.value;
    case "bytes": return bytesEqual(a.data, b.data);
    case "simd": {
      if (a.kind !== b.kind) return false;
      if (a.kind === 3) {
        return bits64ToFloat(a.lo) === bits64ToFloat(b.lo) && bits64ToFloat(a.hi) === bits64ToFloat(b.hi);
      }
      return a.lo === b.lo && a.hi === b.hi;
    }
    case "range": return a.start === b.start && a.stop === b.stop && a.inclusive === b.inclusive;
    case "failure":
      return a.message === b.message && a.suppressed.length === b.suppressed.length &&
        a.suppressed.every(([message], i) => message === b.suppressed[i][0]);
    case "record": case "variant":
      if (a.owner !== b.owner) return false;
      if (key && a.owner !== "Option" && a.owner !== "Result") return yield call(a.owner + ".eq", [a, b]);
      if (a.k === "record") {
        const av = a.vals, bv = b.vals;
        for (let i = 0; i < av.length; i++) {
          if (!(yield* equal(call, key, av[i], bv[i]))) return false;
        }
        return true;
      }
      if (a.tag !== b.tag || a.len !== b.len) return false;
      if (a.len === 0) return true;
      if (a._wLayout !== null) materializeWasmVariant(a);
      if (b._wLayout !== null) materializeWasmVariant(b);
      if (!(yield* equal(call, key, a.a0, b.a0))) return false;
      if (a.len === 1) return true;
      if (!(yield* equal(call, key, a.a1, b.a1))) return false;
      if (a.len === 2) return true;
      if (!(yield* equal(call, key, a.a2, b.a2))) return false;
      if (a.len === 3) return true;
      for (let i = 0; i < a.rest.length; ++i) {
        if (!(yield* equal(call, key, a.rest[i], b.rest[i]))) return false;
      }
      return true;
    case "list": case "tuple":
      if (a.items.length !== b.items.length) return false;
      for (let i = 0; i < a.items.length; ++i) {
        if (!(yield* equal(call, key, a.items[i], b.items[i]))) return false;
      }
      return true;
    case "map": case "set": {
      if (tableSize(a) !== tableSize(b)) return false;
      const bPrim = b.ordered === null;
      const bBase = b._base;
      const lookupB = k => {
        const hit = b.prim.get(k);
        if (hit !== undefined) return bPrim ? hit : hit.item;
        return bBase !== null ? bBase.prim.get(k) : undefined;
      };
      if (a.ordered === null) {
        for (const [k, item] of primMap(a)) {
          const other = lookupB(k);
          if (other === undefined) return false;
          if (a.k === "map" && !(yield* equal(call, key, item, other))) return false;
        }
        return true;
      }
      for (const e of a.ordered) {
        if (isPrimKey(e.key)) {
          const other = lookupB(e.key);
          if (other === undefined) return false;
          if (a.k === "map" && !(yield* equal(call, key, e.item, other))) return false;
        } else {
          const other = yield* findEntry(call, b, entryHash(e), e.key);
          if (!other || (a.k === "map" && !(yield* equal(call, key, e.item, other.item)))) return false;
        }
      }
      return true;
    }
    default: return false;
  }
}

function equalFullSync(syncCall, key, a, b) {
  if (typeof a !== "object" || typeof b !== "object") return a === b;
  if (a.k !== b.k) return false;
  switch (a.k) {
    case "unit": return true;
    case "rune": return a.value === b.value;
    case "bytes": return bytesEqual(a.data, b.data);
    case "simd":
      if (a.kind !== b.kind) return false;
      if (a.kind === 3) return bits64ToFloat(a.lo) === bits64ToFloat(b.lo) && bits64ToFloat(a.hi) === bits64ToFloat(b.hi);
      return a.lo === b.lo && a.hi === b.hi;
    case "range": return a.start === b.start && a.stop === b.stop && a.inclusive === b.inclusive;
    case "failure":
      return a.message === b.message && a.suppressed.length === b.suppressed.length &&
        a.suppressed.every(([message], i) => message === b.suppressed[i][0]);
    case "record": case "variant":
      if (a.owner !== b.owner) return false;
      if (key && a.owner !== "Option" && a.owner !== "Result") return syncCall(a.owner + ".eq", [a, b]);
      if (a.k === "record") {
        const av = a.vals, bv = b.vals;
        for (let i = 0; i < av.length; i++) {
          if (!equalFullSync(syncCall, key, av[i], bv[i])) return false;
        }
        return true;
      }
      if (a.tag !== b.tag || a.len !== b.len) return false;
      if (a.len === 0) return true;
      if (a._wLayout !== null) materializeWasmVariant(a);
      if (b._wLayout !== null) materializeWasmVariant(b);
      if (!equalFullSync(syncCall, key, a.a0, b.a0)) return false;
      if (a.len === 1) return true;
      if (!equalFullSync(syncCall, key, a.a1, b.a1)) return false;
      if (a.len === 2) return true;
      if (!equalFullSync(syncCall, key, a.a2, b.a2)) return false;
      if (a.len === 3) return true;
      for (let i = 0; i < a.rest.length; ++i) {
        if (!equalFullSync(syncCall, key, a.rest[i], b.rest[i])) return false;
      }
      return true;
    case "list": case "tuple":
      if (a.items.length !== b.items.length) return false;
      for (let i = 0; i < a.items.length; ++i) {
        if (!equalFullSync(syncCall, key, a.items[i], b.items[i])) return false;
      }
      return true;
    case "map": case "set": {
      if (tableSize(a) !== tableSize(b)) return false;
      const bPrim = b.ordered === null;
      const bBase = b._base;
      const lookupB = k => {
        const hit = b.prim.get(k);
        if (hit !== undefined) return bPrim ? hit : hit.item;
        return bBase !== null ? bBase.prim.get(k) : undefined;
      };
      if (a.ordered === null) {
        for (const [k, item] of primMap(a)) {
          const other = lookupB(k);
          if (other === undefined) return false;
          if (a.k === "map" && !equalFullSync(syncCall, key, item, other)) return false;
        }
        return true;
      }
      for (const e of a.ordered) {
        if (isPrimKey(e.key)) {
          const other = lookupB(e.key);
          if (other === undefined) return false;
          if (a.k === "map" && !equalFullSync(syncCall, key, e.item, other)) return false;
        } else {
          const other = findEntrySync(syncCall, b, entryHash(e), e.key);
          if (!other || (a.k === "map" && !equalFullSync(syncCall, key, e.item, other.item))) return false;
        }
      }
      return true;
    }
    default: return false;
  }
}

function* tableMember(call, t, op, key, value, discard = false) {
  if (isPrimKey(key)) return tablePrimOp(t, op, key, value, discard);
  const hash = yield* hashValue(call, FNV_OFFSET, key);
  const found = yield* findEntry(call, t, hash, key);
  const previous = found && !discard ? some(found.item) : none;
  switch (op) {
    case "get": return [previous, false];
    case "contains": return [!!found, false];
    case "insert":
      if (!found) addEntry(t, hash, key, value ?? unit);
      else if (t.k === "map") found.item = value;
      return t.k === "map" ? [previous, true] : [!found, !found];
    case "remove":
      if (found) {
        t.ordered.delete(found);
        const bucket = t.buckets.get(hash);
        bucket.splice(bucket.indexOf(found), 1);
        if (!bucket.length) t.buckets.delete(hash);
      }
      return [t.k === "map" ? previous : !!found, !!found];
    default: return invalid(op);
  }
}

function tableMemberSync(syncCall, t, op, key, value, discard = false) {
  if (isPrimKey(key)) return tablePrimOp(t, op, key, value, discard);
  const hash = hashValueSync(syncCall, FNV_OFFSET, key);
  const found = findEntrySync(syncCall, t, hash, key);
  const previous = found && !discard ? some(found.item) : none;
  switch (op) {
    case "get": return [previous, false];
    case "contains": return [!!found, false];
    case "insert":
      if (!found) addEntry(t, hash, key, value ?? unit);
      else if (t.k === "map") found.item = value;
      return t.k === "map" ? [previous, true] : [!found, !found];
    case "remove":
      if (found) {
        t.ordered.delete(found);
        const bucket = t.buckets.get(hash);
        bucket.splice(bucket.indexOf(found), 1);
        if (!bucket.length) t.buckets.delete(hash);
      }
      return [t.k === "map" ? previous : !!found, !!found];
    default: return invalid(op);
  }
}

function newBuilder(seed, target) {
  if (seed && (seed.k === "map" || seed.k === "set")) seed.shared = true;
  const value = seed ?? (target === "Bytes" ? newByteBuilder() : newCollection(target));
  return { k: "builder", value };
}

function newCollection(ty) {
  switch (ty) {
    case "List": return list([]);
    case "Set": return table("set");
    case "Map": return table("map");
    case "Bytes": return bytes(new Uint8Array());
    case "Mut_list": case "Mut_set": case "Mut_map":
      return { k: "mutable", version: 0, value: newCollection(ty[4].toUpperCase() + ty.slice(5)) };
    default: return invalid("collection type " + ty);
  }
}

function contents(v) {
  if (v.k === "builder" && v.value === undefined) invalid("frozen builder");
  return v.k === "builder" || v.k === "mutable" ? v.value : v;
}

function length(v) {
  switch (v.k) {
    case "list": return v.items.length;
    case "map": case "set": return v.ordered === null ? (v._base === null ? v.prim.size : v._size) : v.ordered.size;
    case "bytes": case "slice": return v.data.length;
    case "byte_builder": return v.used;
    default: return invalid("len");
  }
}

function index(at, len, i) {
  if (i < 0n || i >= len) throw new Panic("index out of bounds", at);
  return Number(i);
}

function equalSync(a, b) {
  if (typeof a !== "object" || typeof b !== "object") return a === b;
  if (a.k !== b.k) return false;
  switch (a.k) {
    case "unit": return true;
    case "rune": return a.value === b.value;
    case "bytes": return bytesEqual(a.data, b.data);
    case "simd":
      if (a.kind !== b.kind) return false;
      if (a.kind === 3) return bits64ToFloat(a.lo) === bits64ToFloat(b.lo) && bits64ToFloat(a.hi) === bits64ToFloat(b.hi);
      return a.lo === b.lo && a.hi === b.hi;
    case "range": return a.start === b.start && a.stop === b.stop && a.inclusive === b.inclusive;
    case "failure":
      return a.message === b.message && a.suppressed.length === b.suppressed.length &&
        a.suppressed.every(([message], i) => message === b.suppressed[i][0]);
    case "record": {
      if (a.owner !== b.owner) return false;
      const av = a.vals, bv = b.vals;
      for (let i = 0; i < av.length; i++) {
        const r = equalSync(av[i], bv[i]);
        if (!r) return r;
      }
      return true;
    }
    case "variant": {
      if (a.owner !== b.owner || a.tag !== b.tag || a.len !== b.len) return false;
      const len = a.len;
      if (len === 0) return true;
      if (a._wLayout !== null) materializeWasmVariant(a);
      if (b._wLayout !== null) materializeWasmVariant(b);
      let r = equalSync(a.a0, b.a0);
      if (!r) return r;
      if (len === 1) return true;
      r = equalSync(a.a1, b.a1);
      if (!r) return r;
      if (len === 2) return true;
      r = equalSync(a.a2, b.a2);
      if (!r) return r;
      if (len === 3) return true;
      const ar = a.rest, br = b.rest;
      for (let i = 0; i < ar.length; ++i) {
        r = equalSync(ar[i], br[i]);
        if (!r) return r;
      }
      return true;
    }
    case "list": case "tuple":
      if (a.items.length !== b.items.length) return false;
      for (let i = 0; i < a.items.length; ++i) {
        const r = equalSync(a.items[i], b.items[i]);
        if (!r) return r;
      }
      return true;
    default: return null; // fall back to generator equal for map/set
  }
}

function fieldOther(at, v, name) {
  if (v.k === "failure") {
    if (name === "primary") return v.message;
    if (name === "suppressed") return list(v.suppressed.map(([s]) => s));
  }
  if (v.k === "range") {
    if (name !== "len") return v[name];
    const n = v.stop - v.start + BigInt(v.inclusive);
    if (v.stop < v.start || n > I64_MAX) throw new Panic("range length overflow", at);
    return n;
  }
  if (name === "len") return BigInt(length(v));
  return invalid(name);
}

function field(at, recv, name) {
  const v = contents(recv);
  if (v.k === "record" || v.k === "class") return v.vals[v.schema.indexMap.get(name)];
  return fieldOther(at, v, name);
}

function byteView(v) {
  return v.k === "byte_builder" ? v.data.subarray(0, v.used) : v.data;
}

function slice(at, v, r, borrow) {
  const len = length(v);
  if (r.start < 0n || r.start > r.stop || (r.inclusive ? r.stop >= len : r.stop > len)) {
    throw new Panic("slice range out of bounds", at);
  }
  const lo = Number(r.start), hi = Number(r.stop) + (r.inclusive ? 1 : 0);
  if (v.k === "list") return list(v.items.slice(lo, hi));
  if (v.k === "byte_builder") v.borrowed = true;
  return { k: borrow ? "slice" : "bytes", data: byteView(v).subarray(lo, hi) };
}

const bbPool = [];
const BB_POOL_MAX = 16;

function allocByteBuf(minCap) {
  for (let i = bbPool.length - 1; i >= 0; i--) {
    const b = bbPool[i];
    if (b.length >= minCap) {
      bbPool.splice(i, 1);
      return b;
    }
  }
  return new Uint8Array(Math.max(64, minCap));
}

function releaseByteBuf(buf) {
  if (buf && buf.length >= 64 && buf.length <= 65536 && bbPool.length < BB_POOL_MAX) {
    bbPool.push(buf);
  }
}

function newByteBuilder() {
  return { k: "byte_builder", data: allocByteBuf(64), used: 0, borrowed: false };
}

function growByteBuilder(bb, need) {
  const old = bb.data;
  const next = allocByteBuf(Math.max(need, 64, old.length * 2));
  next.set(old.subarray(0, bb.used));
  bb.data = next;
  if (!bb.borrowed) releaseByteBuf(old);
}

function freezeByteBuilder(bb) {
  const used = bb.used;
  const buf = bb.data;
  bb.data = emptyU8;
  bb.used = 0;
  if (used === 0) {
    if (!bb.borrowed) releaseByteBuf(buf);
    return bytes(emptyU8);
  }
  if (used <= 256) {
    const copy = buf.slice(0, used);
    if (!bb.borrowed) releaseByteBuf(buf);
    return bytes(copy);
  }
  return bytes(buf.subarray(0, used));
}

function appendBytes(builder, data) {
  const used = builder.used + data.length;
  if (used > builder.data.length) {
    if (builder.k === "byte_builder") {
      growByteBuilder(builder, used);
    } else {
      const buffer = new Uint8Array(Math.max(used, 16, 2 * builder.data.length));
      buffer.set(builder.data);
      builder.data = buffer;
    }
  }
  builder.data.set(data, builder.used);
  builder.used = used;
}

function asByte(at, n) {
  if (n < 0n || n > 255n) throw new Panic("byte out of range", at);
  return Number(n);
}

function countRunes(s) {
  const len = s.length;
  let cnt = len;
  for (let i = 0; i < len; i++) {
    if ((s.charCodeAt(i) & 0xfc00) === 0xd800 && i + 1 < len && (s.charCodeAt(i + 1) & 0xfc00) === 0xdc00) {
      cnt--;
      i++;
    }
  }
  return cnt;
}

function decodeUtf8Short(u8, ptr, len) {
  const end = ptr + len;
  const codes = [];
  let i = ptr;
  while (i < end) {
    const b0 = u8[i++];
    if (b0 < 0x80) {
      codes.push(b0);
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i >= end) return null;
      const b1 = u8[i++];
      if ((b1 & 0xc0) !== 0x80) return null;
      codes.push(((b0 & 0x1f) << 6) | (b1 & 0x3f));
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      if (i + 1 >= end) return null;
      const b1 = u8[i++], b2 = u8[i++];
      if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80) return null;
      if ((b0 === 0xe0 && b1 < 0xa0) || (b0 === 0xed && b1 >= 0xa0)) return null;
      codes.push(((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      if (i + 2 >= end) return null;
      const b1 = u8[i++], b2 = u8[i++], b3 = u8[i++];
      if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80) return null;
      if ((b0 === 0xf0 && b1 < 0x90) || (b0 === 0xf4 && b1 >= 0x90)) return null;
      const cp = (((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f)) - 0x10000;
      codes.push(0xd800 | (cp >> 10), 0xdc00 | (cp & 0x3ff));
    } else {
      return null;
    }
  }
  return String.fromCharCode.apply(null, codes);
}

function encodeUtf8Short(s) {
  const slen = s.length;
  const out = new Uint8Array(slen * 3);
  let pos = 0;
  for (let i = 0; i < slen; i++) {
    const c = s.charCodeAt(i);
    if (c < 0x80) {
      out[pos++] = c;
    } else if (c < 0x800) {
      out[pos++] = 0xc0 | (c >> 6);
      out[pos++] = 0x80 | (c & 0x3f);
    } else if ((c & 0xfc00) === 0xd800) {
      if (i + 1 >= slen) return utf8Encoder.encode(s);
      const lo = s.charCodeAt(i + 1);
      if ((lo & 0xfc00) !== 0xdc00) return utf8Encoder.encode(s);
      i++;
      const cp = ((c - 0xd800) << 10) + (lo - 0xdc00) + 0x10000;
      out[pos++] = 0xf0 | (cp >> 18);
      out[pos++] = 0x80 | ((cp >> 12) & 0x3f);
      out[pos++] = 0x80 | ((cp >> 6) & 0x3f);
      out[pos++] = 0x80 | (cp & 0x3f);
    } else if ((c & 0xfc00) === 0xdc00) {
      return utf8Encoder.encode(s);
    } else {
      out[pos++] = 0xe0 | (c >> 12);
      out[pos++] = 0x80 | ((c >> 6) & 0x3f);
      out[pos++] = 0x80 | (c & 0x3f);
    }
  }
  return out.subarray(0, pos);
}

function decodeAsciiShort(u8, ptr, len) {
  switch (len) {
    case 1: return String.fromCharCode(u8[ptr]);
    case 2: return String.fromCharCode(u8[ptr], u8[ptr + 1]);
    case 3: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2]);
    case 4: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2], u8[ptr + 3]);
    case 5: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2], u8[ptr + 3], u8[ptr + 4]);
    case 6: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2], u8[ptr + 3], u8[ptr + 4], u8[ptr + 5]);
    case 7: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2], u8[ptr + 3], u8[ptr + 4], u8[ptr + 5], u8[ptr + 6]);
    case 8: return String.fromCharCode(u8[ptr], u8[ptr + 1], u8[ptr + 2], u8[ptr + 3], u8[ptr + 4], u8[ptr + 5], u8[ptr + 6], u8[ptr + 7]);
  }
  if (HAS_NODE_BUFFER) return Buffer.from(u8.buffer, u8.byteOffset + ptr, len).toString("latin1");
  return String.fromCharCode.apply(null, u8.subarray(ptr, ptr + len));
}

function decodeWasmUtf8(u8, ptr, len) {
  if (len === 0) return "";
  if (len <= 256) {
    let ascii = true;
    const end = ptr + len;
    for (let i = ptr; i < end; i++) {
      if (u8[i] >= 0x80) { ascii = false; break; }
    }
    if (ascii) return decodeAsciiShort(u8, ptr, len);
    if (len <= 64) {
      const s = decodeUtf8Short(u8, ptr, len);
      if (s !== null) return s;
    }
  }
  return utf8Decoder.decode(u8.subarray(ptr, ptr + len));
}

function bytesToStringFast(d) {
  const dlen = d.length;
  if (dlen === 0) return ok("");
  if (dlen <= 256) {
    let ascii = true;
    for (let i = 0; i < dlen; i++) {
      if (d[i] >= 0x80) { ascii = false; break; }
    }
    if (ascii) return ok(decodeAsciiShort(d, 0, dlen));
    if (dlen <= 64) {
      const s = decodeUtf8Short(d, 0, dlen);
      if (s !== null) return ok(s);
      return err("invalid UTF-8");
    }
  }
  try { return ok(utf8Decoder.decode(d)); }
  catch (error) {
    if (!(error instanceof TypeError)) throw error;
    return err("invalid UTF-8");
  }
}

// Only length and checked byte reads can observe this VM-local representation.
function stringByteView(s) {
  const len = s.length;
  for (let i = 0; i < len; i++) {
    if (s.charCodeAt(i) >= 128) return len <= 64 ? encodeUtf8Short(s) : utf8Encoder.encode(s);
  }
  return s;
}

function byteViewAt(view, idx, at) {
  if (idx < 0n || idx >= view.length) throw new Panic("index out of bounds", at);
  return BYTE_BIG[typeof view === "string" ? view.charCodeAt(Number(idx)) : view[Number(idx)]];
}

function stringToBytesFast(a) {
  const len = a.length;
  if (len === 0) return bytes(emptyU8);
  if (len <= 256) {
    const out = new Uint8Array(len);
    let ascii = true;
    for (let i = 0; i < len; i++) {
      const ch = a.charCodeAt(i);
      if (ch >= 0x80) { ascii = false; break; }
      out[i] = ch;
    }
    if (ascii) return bytes(out);
    if (len <= 64) return bytes(encodeUtf8Short(a));
  }
  return bytes(utf8Encoder.encode(a));
}

function pushStringFast(bb, s) {
  const slen = s.length;
  if (slen === 0) return;
  if (slen <= 256) {
    const used = bb.used;
    const need = used + slen;
    if (need > bb.data.length) growByteBuilder(bb, need);
    const dst = bb.data;
    let i = 0;
    for (; i < slen; i++) {
      const ch = s.charCodeAt(i);
      if (ch >= 0x80) break;
      dst[used + i] = ch;
    }
    if (i === slen) {
      bb.used = need;
      return;
    }
    if (slen <= 64) {
      const maxNeed = used + i + (slen - i) * 3;
      if (maxNeed > bb.data.length) growByteBuilder(bb, maxNeed);
      const buf = bb.data;
      let pos = used + i;
      let okFast = true;
      for (let j = i; j < slen; j++) {
        const c = s.charCodeAt(j);
        if (c < 0x80) {
          buf[pos++] = c;
        } else if (c < 0x800) {
          buf[pos++] = 0xc0 | (c >> 6);
          buf[pos++] = 0x80 | (c & 0x3f);
        } else if ((c & 0xfc00) === 0xd800) {
          if (j + 1 >= slen) { okFast = false; break; }
          const lo = s.charCodeAt(j + 1);
          if ((lo & 0xfc00) !== 0xdc00) { okFast = false; break; }
          j++;
          const cp = ((c - 0xd800) << 10) + (lo - 0xdc00) + 0x10000;
          buf[pos++] = 0xf0 | (cp >> 18);
          buf[pos++] = 0x80 | ((cp >> 12) & 0x3f);
          buf[pos++] = 0x80 | ((cp >> 6) & 0x3f);
          buf[pos++] = 0x80 | (cp & 0x3f);
        } else if ((c & 0xfc00) === 0xdc00) {
          okFast = false; break;
        } else {
          buf[pos++] = 0xe0 | (c >> 12);
          buf[pos++] = 0x80 | ((c >> 6) & 0x3f);
          buf[pos++] = 0x80 | (c & 0x3f);
        }
      }
      if (okFast) {
        bb.used = pos;
        return;
      }
    }
  }
  appendBytes(bb, utf8Encoder.encode(s));
}

function stringOp(at, op, recv, b, c) {
  const a = recv === undefined ? undefined : contents(recv);
  switch (op) {
    case "show": return scalarString(recv);
    case "empty": return bytes(emptyU8);
    case "from_string": case "bytes": return stringToBytesFast(a);
    case "byte_len": {
      const len = a.length;
      if (len <= 256) {
        let ascii = true;
        for (let i = 0; i < len; i++) {
          if (a.charCodeAt(i) >= 0x80) { ascii = false; break; }
        }
        if (ascii) return BigInt(len);
      }
      return BigInt(utf8Encoder.encode(a).length);
    }
    case "concat": return a + b;
    case "rune_spans": {
      let stop = 0n;
      const out = [];
      for (let i = 0, len = a.length; i < len; i++) {
        let value = a.charCodeAt(i);
        if (value >= 0xd800 && value <= 0xdbff && i + 1 < len) {
          const lo = a.charCodeAt(i + 1);
          if (lo >= 0xdc00 && lo <= 0xdfff) {
            value = ((value - 0xd800) << 10) + (lo - 0xdc00) + 0x10000;
            i++;
          }
        }
        const start = stop;
        stop += value < 0x80 ? 1n : value < 0x800 ? 2n : value < 0x10000 ? 3n : 4n;
        out.push(tuple([makeRune(value), start, stop]));
      }
      return list(out);
    }
    case "runes": {
      const len = a.length;
      const out = [];
      for (let i = 0; i < len; i++) {
        let value = a.charCodeAt(i);
        if (value >= 0xd800 && value <= 0xdbff && i + 1 < len) {
          const lo = a.charCodeAt(i + 1);
          if (lo >= 0xdc00 && lo <= 0xdfff) {
            value = ((value - 0xd800) << 10) + (lo - 0xdc00) + 0x10000;
            i++;
          }
        }
        out.push(makeRune(value));
      }
      return list(out);
    }
    case "to_string": return bytesToStringFast(a.data);
    case "len": return BigInt(length(a));
    case "byte_at": return BigInt(a.data[index(at, length(a), b)]);
    case "push_byte": {
      const bv = asByte(at, b);
      const used = a.used;
      if (used >= a.data.length) growByteBuilder(a, used + 1);
      a.data[used] = bv;
      a.used = used + 1;
      break;
    }
    case "set_byte": {
      const value = asByte(at, c);
      a.data[index(at, a.used, b)] = value;
      break;
    }
    case "push_string": pushStringFast(a, b); break;
    case "push_slice": appendBytes(a, b.data); break;
    case "write_int": a.value = fnvTagInt64(a.value, 3, b); break;
    case "write_bytes": a.value = writeData(a.value, 0x42, b.data); break;
    default: return invalid(op);
  }
  return unit;
}

function tableEntries(v) {
  if (v._entries !== null) return v._entries;
  if (v.ordered === null) {
    const pm = primMap(v);
    const out = new Array(pm.size);
    let i = 0;
    for (const pair of pm) out[i++] = { k: "tuple", items: pair };
    return v._entries = list(out);
  }
  const out = new Array(v.ordered.size);
  let i = 0;
  for (const e of v.ordered) out[i++] = tuple([e.key, e.item]);
  return v._entries = list(out);
}

function snapshotTable(v) {
  v.shared = true;
  return v;
}

// Snapshots share the table until a writer needs its own copy.
// Primitive-only tables clone V8's OrderedHashMap directly via new Map(v.prim).
// Mixed tables reuse stored hashes so detaching never runs user equality or hash code.
function writableTable(recv, wantFlat = true) {
  const v = contents(recv);
  if (!v.shared) {
    if (wantFlat && v._base !== null) {
      const copy = flattenOverlay(v);
      recv.value = copy;
      return copy;
    }
    v._entries = null;
    return v;
  }
  if (v.ordered === null) {
    if (wantFlat) {
      const copy = v._base !== null
        ? flattenOverlay(v)
        : new Table(v.k, new Map(v.prim));
      recv.value = copy;
      return copy;
    }
    if (v._base === null && v.prim.size >= OVERLAY_MIN_BASE) {
      const copy = new Table(v.k, new Map(), v, v.prim.size);
      recv.value = copy;
      return copy;
    }
    if (v._base !== null && v.prim.size < OVERLAY_MAX_DELTA && v.prim.size * 2 < v._base.prim.size) {
      const copy = new Table(v.k, new Map(v.prim), v._base, v._size);
      recv.value = copy;
      return copy;
    }
    const copy = v._base !== null
      ? flattenOverlay(v)
      : new Table(v.k, new Map(v.prim));
    recv.value = copy;
    return copy;
  }
  const copy = table(v.k);
  copy.ordered = new Set();
  copy.buckets = new Map();
  for (const e of v.ordered) {
    if (isPrimKey(e.key)) addPrimEntry(copy, e.key, e.item, e.hash);
    else addEntry(copy, e.hash, e.key, e.item);
  }
  recv.value = copy;
  return copy;
}

function popList(recv, discard) {
  const items = contents(recv).items;
  if (!items.length) return none;
  const value = items.pop();
  if (recv.k === "mutable") ++recv.version;
  return discard ? unit : some(value);
}

function collectionMemberSync(at, syncCall, op, recv, b, c, discard = false) {
  const v = contents(recv);
  let result = unit, changed = false;
  switch (op) {
    case "push": v.items.push(b); changed = true; break;
    case "pop":
      changed = v.items.length !== 0;
      result = changed ? some(v.items.pop()) : none;
      break;
    case "set": v.items[index(at, v.items.length, b)] = c; changed = true; break;
    case "map": case "for_each": {
      const items = v.items;
      const mapped = op === "map" ? new Array(items.length) : null;
      for (let i = 0; i < items.length; i++) {
        const before = recv.version;
        const value = syncCall(b.name, b.captures.length ? b.captures.concat([items[i]]) : [items[i]]);
        if (recv.version !== before) throw new Panic("collection modified during iteration", at);
        if (mapped) mapped[i] = value;
      }
      return mapped ? list(mapped) : unit;
    }
    case "join": return v.items.join(b);
    case "insert": case "remove": case "contains": case "get":
      if (op === "get" && v.k === "list") {
        return b >= 0n && b < v.items.length ? some(v.items[Number(b)]) : none;
      }
      [result, changed] = tableMemberSync(syncCall, op === "insert" || op === "remove" ? writableTable(recv) : v, op, b, c, discard);
      break;
    case "entries": return tableEntries(v);
    case "snapshot":
      return v.k === "list" ? list(v.items.slice()) : snapshotTable(v);
    default: return stringOp(at, op, recv, b, c);
  }
  if (changed && recv.k === "mutable") ++recv.version;
  return result;
}

function* collectionMember(at, call, op, args, discard = false) {
  const [recv, b, c] = args;
  const v = contents(recv);
  let result = unit, changed = false;
  switch (op) {
    case "push": v.items.push(b); changed = true; break;
    case "pop":
      changed = v.items.length !== 0;
      result = changed ? some(v.items.pop()) : none;
      break;
    case "set": v.items[index(at, v.items.length, b)] = c; changed = true; break;
    case "map": case "for_each": {
      const mapped = [];
      for (const x of v.items) {
        const before = recv.version;
        const value = yield call(b.name, b.captures.concat([x]));
        if (recv.version !== before) throw new Panic("collection modified during iteration", at);
        if (op === "map") mapped.push(value);
      }
      return op === "map" ? list(mapped) : unit;
    }
    case "join": return v.items.join(b);
    case "insert": case "remove": case "contains": case "get":
      if (op === "get" && v.k === "list") {
        return b >= 0n && b < v.items.length ? some(v.items[Number(b)]) : none;
      }
      [result, changed] = yield* tableMember(call, op === "insert" || op === "remove" ? writableTable(recv) : v, op, b, c, discard);
      break;
    case "entries": return tableEntries(v);
    case "snapshot":
      return v.k === "list" ? list(v.items.slice()) : snapshotTable(v);
    default: return stringOp(at, op, recv, b, c);
  }
  if (changed && recv.k === "mutable") ++recv.version;
  return result;
}

function* reduce(call, xs, cb, start, count) {
  if (count === 1) return xs[start];
  const half = Math.floor(count / 2);
  const left = yield* reduce(call, xs, cb, start, half);
  const right = yield* reduce(call, xs, cb, start + half, count - half);
  return yield call(cb.name, cb.captures.concat([left, right]));
}

export {
  Variant, wrapWasmEnum, materializeWasmVariant, materializeWasmVariantDeep, parseFastEnumSpec,
  variant0, variant, variantItem,
  none, some, ok, err, simd, showSimd,
  show, literal, intResult, intOp, scalarString, simdOp, numberMember, binary,
  table, tableSize, isPrimKey, primKeyHash, entryHash, addPrimEntry, addEntry,
  tablePrimGetFromContents, tablePrimGetUnboxed, tablePrimContainsDirect,
  tablePrimRemoveDirect, tablePrimRemoveUnboxed,
  tablePrimInsertDirect, tablePrimOp, tableNonPrimOp, writeData,
  hashValue, hashValueSync, hashValueRt, findEntry, findEntrySync,
  equal, equalFullSync, equalFullRt, tableMember, tableMemberSync,
  newBuilder, newCollection, contents, length, index, equalSync,
  fieldOther, field, byteView, slice,
  newByteBuilder, growByteBuilder, freezeByteBuilder, appendBytes, asByte,
  countRunes, decodeWasmUtf8, bytesToStringFast, stringByteView, byteViewAt,
  stringToBytesFast, pushStringFast, stringOp,
  tableEntries, snapshotTable, writableTable, popList,
  collectionMemberSync, collectionMember, reduce,
};
