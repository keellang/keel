// Keel WebAssembly host ABI constants, diagnostics, formatting, opcodes, and JS/ESM marshaling.
const CONTINUE = -1, DONE = 0, SUSPENDED = 1, PANICKED = 2;
const FAST_DEOPT_SENTINEL = Symbol("fast_deopt");
const I64_MAX = (1n << 63n) - 1n, I64_MIN = -(1n << 63n);
const FNV_OFFSET = 0xcbf29ce484222325n, FNV_PRIME = 0x100000001b3n;
const noSpan = { source: "", start: 0, stop: 0, line: 0, col: 0 };
const utf8Encoder = new TextEncoder();
const utf8Decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const MAX_STDIN_LINE_BYTES = 16 * 1024 * 1024;
const MAX_STDIN_BYTES = 64 * 1024 * 1024;
const MAX_META_BYTES = 64 * 1024 * 1024;
const MAX_JSON_DEPTH = 64;

function checkJsonDepth(bytes, maxDepth) {
  let depth = 0;
  let inStr = false;
  let esc = false;
  for (let i = 0; i < bytes.length; i++) {
    const b = bytes[i];
    if (inStr) {
      if (esc) { esc = false; }
      else if (b === 0x5c) { esc = true; }
      else if (b === 0x22) { inStr = false; }
    } else if (b === 0x22) {
      inStr = true;
    } else if (b === 0x7b || b === 0x5b) {
      depth++;
      if (depth > maxDepth) throw new Error("Keel WASM metadata JSON nesting depth exceeded");
    } else if (b === 0x7d || b === 0x5d) {
      depth--;
      if (depth < 0) throw new Error("invalid Keel WASM metadata");
    }
  }
}

function isWellFormedUtf16(s) {
  if (typeof s.isWellFormed === "function") return s.isWellFormed();
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdbff) {
      if (i + 1 >= s.length) return false;
      const next = s.charCodeAt(i + 1);
      if (next < 0xdc00 || next > 0xdfff) return false;
      i++;
    } else if (c >= 0xdc00 && c <= 0xdfff) {
      return false;
    }
  }
  return true;
}

function writeAllSync(fsMod, fd, bytes) {
  let offset = 0;
  while (offset < bytes.length) {
    try {
      const n = fsMod.writeSync(fd, bytes, offset, bytes.length - offset);
      if (n <= 0) return false;
      offset += n;
    } catch (err) {
      if (err && (err.code === "EAGAIN" || err.code === "EINTR")) continue;
      return false;
    }
  }
  return true;
}

// Captured events retain the [stream, string] ABI. Binary writes use one
// code unit per byte so JSON round trips even malformed UTF-8 losslessly.
function binaryString(data) {
  let text = "";
  for (let pos = 0; pos < data.length; pos += 16384) {
    text += String.fromCharCode(...data.subarray(pos, pos + 16384));
  }
  return text;
}

// Node drops environment entries whose names are not valid UTF-8. Linux
// exposes the original bytes for validation, including undecodable names.
function* rawLinuxEnv(fs) {
  if (process.platform !== "linux") return;
  let raw;
  try { raw = fs.readFileSync("/proc/self/environ"); }
  catch { return; } // procfs is optional
  for (let start = 0; start < raw.length;) {
    const nul = raw.indexOf(0, start);
    const end = nul < 0 ? raw.length : nul;
    const entry = raw.subarray(start, end);
    const eq = entry.indexOf(61);
    if (eq > 0 && entry.indexOf("KEEL_RT_") !== 0)
      yield [entry.subarray(0, eq), entry.subarray(eq + 1)];
    start = end + 1;
  }
}

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function bytesCompare(a, b) {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  }
  return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
}

function ocamlEscapeBytes(bytes) {
  let out = '"';
  for (let i = 0; i < bytes.length; i++) {
    const b = bytes[i];
    if (b === 0x22) out += '\\"';
    else if (b === 0x5c) out += "\\\\";
    else if (b === 0x0a) out += "\\n";
    else if (b === 0x0d) out += "\\r";
    else if (b === 0x09) out += "\\t";
    else if (b === 0x08) out += "\\b";
    else if (b >= 0x20 && b <= 0x7e) out += String.fromCharCode(b);
    else out += "\\" + String(b).padStart(3, "0");
  }
  return out + '"';
}

function ocamlFloatString(f) {
  if (Number.isNaN(f)) return "NaN";
  if (f === Infinity) return "+inf";
  if (f === -Infinity) return "-inf";
  if (f === 0) return Object.is(f, -0) ? "-0." : "0.";
  const sign = f < 0 ? "-" : "";
  const abs = Math.abs(f);
  // Exact IEEE-754 dyadic rational -> 12 significant decimal digits with round-half-to-even (C %.12g)
  const bits = BigInt.asUintN(64, floatBits64(abs));
  const rawExp = Number((bits >> 52n) & 0x7ffn);
  const frac = bits & ((1n << 52n) - 1n);
  const mant = rawExp === 0 ? frac : (1n << 52n) | frac;
  const e2 = rawExp === 0 ? -1074 : rawExp - 1075;
  let exp10 = Math.floor(Math.log10(abs));
  const p10 = 11 - exp10;
  let num = mant * (e2 >= 0 ? 1n << BigInt(e2) : 1n) * (p10 >= 0 ? 10n ** BigInt(p10) : 1n);
  let den = (e2 < 0 ? 1n << BigInt(-e2) : 1n) * (p10 < 0 ? 10n ** BigInt(-p10) : 1n);
  const ten11 = 100000000000n;
  const ten12 = 1000000000000n;
  while (num >= ten12 * den) {
    exp10 += 1;
    den *= 10n;
  }
  while (num < ten11 * den) {
    exp10 -= 1;
    num *= 10n;
  }
  let q = num / den;
  const r = num % den;
  const twiceR = r * 2n;
  if (twiceR > den || (twiceR === den && (q & 1n) === 1n)) {
    q += 1n;
  }
  if (q === ten12) {
    q = ten11;
    exp10 += 1;
  }
  let mantissa = q.toString();
  while (mantissa.length > 1 && mantissa.endsWith("0")) {
    mantissa = mantissa.slice(0, -1);
  }
  if (exp10 < -4 || exp10 >= 12) {
    const m = mantissa.length === 1 ? mantissa : mantissa[0] + "." + mantissa.slice(1);
    const eSign = exp10 >= 0 ? "+" : "-";
    const eDigits = String(Math.abs(exp10)).padStart(2, "0");
    return `${sign}${m}e${eSign}${eDigits}`;
  }
  if (exp10 < 0) {
    return `${sign}0.${"0".repeat(-exp10 - 1)}${mantissa}`;
  }
  if (exp10 + 1 >= mantissa.length) {
    return `${sign}${mantissa}${"0".repeat(exp10 + 1 - mantissa.length)}.`;
  }
  return `${sign}${mantissa.slice(0, exp10 + 1)}.${mantissa.slice(exp10 + 1)}`;
}

const scratchF64Buf = new ArrayBuffer(16);
const scratchF64Dv = new DataView(scratchF64Buf);
const scratchSimdBufB = new ArrayBuffer(16);
const scratchSimdDvB = new DataView(scratchSimdBufB);
const scratchSimdBufOut = new ArrayBuffer(16);
const scratchSimdDvOut = new DataView(scratchSimdBufOut);
const emptyU8 = new Uint8Array(0);
const BYTE_BIG = Array.from({ length: 256 }, (_, i) => BigInt(i));
const ASCII_RUNES = Array.from({ length: 128 }, (_, i) => Object.freeze({ k: "rune", value: i }));
const makeRune = value => (value >= 0 && value < 128) ? ASCII_RUNES[value] : { k: "rune", value };

function fnvByte(h, b) {
  return BigInt.asIntN(64, (h ^ BYTE_BIG[b & 0xff]) * FNV_PRIME);
}

function fnvInt64(h, n) {
  const u = BigInt.asUintN(64, n);
  let acc = BigInt.asIntN(64, (h ^ (u & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 8n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 16n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 24n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 32n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 40n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 48n) & 0xffn)) * FNV_PRIME);
  return BigInt.asIntN(64, (acc ^ (u >> 56n)) * FNV_PRIME);
}

function fnvTagInt64(h, tag, n) {
  const u = BigInt.asUintN(64, n);
  let acc = BigInt.asIntN(64, (h ^ BYTE_BIG[tag & 0xff]) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ (u & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 8n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 16n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 24n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 32n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 40n) & 0xffn)) * FNV_PRIME);
  acc = BigInt.asIntN(64, (acc ^ ((u >> 48n) & 0xffn)) * FNV_PRIME);
  return BigInt.asIntN(64, (acc ^ (u >> 56n)) * FNV_PRIME);
}

function fnvWriteBytes(h, tag, data) {
  let acc = fnvTagInt64(h, tag, BigInt(data.length));
  for (let i = 0; i < data.length; i++) acc = BigInt.asIntN(64, (acc ^ BYTE_BIG[data[i]]) * FNV_PRIME);
  return acc;
}

function fnvWriteAscii(h, tag, s) {
  const len = s.length;
  let acc = fnvTagInt64(h, tag, BigInt(len));
  for (let i = 0; i < len; i++) acc = BigInt.asIntN(64, (acc ^ BYTE_BIG[s.charCodeAt(i)]) * FNV_PRIME);
  return acc;
}

function floatBits64(f) {
  scratchF64Dv.setFloat64(0, f, true);
  return scratchF64Dv.getBigInt64(0, true);
}

function bits64ToFloat(bits) {
  scratchF64Dv.setBigInt64(0, bits, true);
  return scratchF64Dv.getFloat64(0, true);
}

function makePacked(n, fillVal) {
  const out = [];
  for (let i = 0; i < n; i++) out.push(fillVal);
  return out;
}

// must stay distinguishable from Float in polymorphic code.
const unit = Object.freeze({ k: "unit" });
const list = items => ({ k: "list", items });
const tuple = items => ({ k: "tuple", items });
const closure = (name, captures = []) => ({ k: "closure", name, captures });
const bytes = data => ({ k: "bytes", data, _wPtr: 0, _wRt: null });
const quote = s => ocamlEscapeBytes(utf8Encoder.encode(s));
const QNAN_BITS = 0x7ff8000000000000n;

function invalid(operation) {
  throw new Error("invalid verified IR: " + operation);
}

class Panic {
  constructor(message, at, suppressed = []) {
    this.k = "failure";
    this.message = typeof message === "string" ? message : String(message ?? "");
    this.at = at;
    this.suppressed = suppressed;
  }
}

function diagnostic(code, message, label, at) {
  const error = new Error(message);
  Object.assign(error, { code, locations: [[label, at]], at });
  throw error;
}

const HAS_NODE_BUFFER = typeof Buffer !== "undefined";

const OP_OTHER = 0;
const OP_LIT = 1;
const OP_CONST_GET = 2;
const OP_UNARY = 3;
const OP_BIN_INT_ADD = 4;
const OP_BIN_INT_SUB = 5;
const OP_BIN_INT_MUL = 6;
const OP_BIN_DIV = 7;
const OP_BIN_REM = 8;
const OP_BIN_BIT_AND = 9;
const OP_BIN_BIT_OR = 10;
const OP_BIN_BIT_XOR = 11;
const OP_BIN_SHL = 12;
const OP_BIN_SHR = 13;
const OP_BIN_USHR = 14;
const OP_BIN_LT = 15;
const OP_BIN_LE = 16;
const OP_BIN_GT = 17;
const OP_BIN_GE = 18;
const OP_BIN_EQ = 19;
const OP_BIN_NE = 20;
const OP_BIN_OTHER = 21;
const OP_INT_WRAP_ADD = 22;
const OP_INT_WRAP_SUB = 23;
const OP_INT_WRAP_MUL = 24;
const OP_INT_WRAP_SHL = 25;
const OP_INT_WRAP_SHR = 26;
const OP_INT_WRAP_USHR = 27;
const OP_INT_TO_FLOAT = 28;
const OP_INT_TO_INT = 29;
const OP_INT_TO_BITS = 30;
const OP_INT_OTHER = 31;
const OP_TUPLE_MAKE = 32;
const OP_TUPLE_GET = 33;
const OP_CONSTRUCT = 34;
const OP_FIELD_GET = 35;
const OP_FIELD_SET = 36;
const OP_COPY = 37;
const OP_VARIANT = 38;
const OP_TAG_IS = 39;
const OP_LIST_MAKE = 40;
const OP_INDEX = 41;
const OP_COLL_NEW = 42;
const OP_COLL_PUSH = 43;
const OP_COLL_POP = 44;
const OP_COLL_SET = 45;
const OP_COLL_GET_LIST = 46;
const OP_COLL_BYTE_AT = 47;
const OP_COLL_LEN = 48;
const OP_COLL_PUSH_BYTE = 49;
const OP_COLL_SET_BYTE = 50;
const OP_BUILDER_NEW = 51;
const OP_BUILDER_FREEZE = 52;
const OP_SLICE_BORROW = 53;
const OP_STRING_OP = 54;
const OP_CELL_NEW = 55;
const OP_CELL_GET = 56;
const OP_CELL_SET = 57;
const OP_CLOSURE_MAKE = 58;
const OP_CALL_DIRECT = 59;
const OP_REF_EQ = 60;
const OP_PANIC = 61;
const OP_TRACE = 62;
const OP_RECOVER_ENTER = 63;
const OP_RECOVER_EXIT = 64;
const OP_SIMD_OP = 65;
const OP_EVIDENCE_MAKE = 66;
const OP_DEFER_PUSH = 67;
const OP_COLL_SYNC = 68;
const OP_CALL_INDIRECT = 69;
const OP_CALL_WITNESS = 70;
const OP_PAYLOAD = 71;
const OP_PAYLOAD_0 = 72;
const OP_PAYLOAD_1 = 73;
const OP_PAYLOAD_2 = 74;
const OP_VARIANT_1 = 75;
const OP_VARIANT_2 = 76;
const OP_VARIANT_3 = 77;
const OP_BIN_INT_ADD_K = 78;
const OP_BIN_INT_SUB_K = 79;
const OP_BIN_BIT_AND_K = 80;
const OP_BIN_BIT_XOR_K = 81;
const OP_BIN_LT_K = 82;
const OP_BIN_LE_K = 83;
const OP_BIN_GT_K = 84;
const OP_BIN_GE_K = 85;
const OP_BIN_EQ_K = 86;
const OP_BIN_NE_K = 87;
const OP_INT_WRAP_ADD_K = 88;
const OP_INT_WRAP_SUB_K = 89;
const OP_INT_WRAP_MUL_K = 90;
const OP_CALL_DIRECT_VM = 91;
const OP_CALL_DIRECT_FAST = 92;
const OP_LOCAL_CELL_NEW = 93;
const OP_LOCAL_CELL_GET = 94;
const OP_LOCAL_CELL_SET = 95;
const OP_TERM_GOTO = 96;
const OP_TERM_BRANCH = 97;
const OP_TERM_SWITCH = 98;
const OP_TERM_RETURN = 99;
const OP_TERM_UNREACHABLE = 100;
const OP_BR_LE_K = 101;
const OP_BR_LT_K = 102;
const OP_BR_EQ_K = 103;
const OP_BR_TAG = 104;
const OP_FIELD_LEN = 105;
const OP_STR_PUSH = 106;
const OP_STR_BYTES = 107;
const OP_STR_TO_STRING = 108;
const OP_STR_RUNE_LEN = 109;
const OP_IO_OP = 110;
const OP_COLL_INSERT_PRIM = 111;
const OP_BR_LT = 112;
const OP_BR_EQ_K_EDGE = 113;
const OP_LOCAL_CELL_ADD_K = 114;
const OP_COLL_PUSH_BYTE_K = 115;
const OP_BR_LT_EDGE = 116;
const OP_BR_GT_K = 117;
const OP_SHOW_SCALAR = 118;
const OP_STR_BYTE_VIEW = 119;
const OP_BYTE_VIEW_LEN = 120;
const OP_BYTE_VIEW_AT = 121;
const OP_GUARD_GET = 122;
const OP_GUARD_SET = 123;
const OP_ASYNC_AWAIT = 124;
const OP_CHAN_NEW = 125;
const OP_CHAN_SEND = 126;
const OP_CHAN_RECV = 127;
const OP_CHAN_CLOSE = 128;
const OP_ATOMIC_NEW = 129;
const OP_ATOMIC_FETCH_ADD = 130;
const OP_ATOMIC_LOAD = 131;
const OP_ATOMIC_STORE = 132;
const OP_MUTEX_NEW = 133;
const OP_MUTEX_WITH_LOCK = 134;
const OP_ATOMIC_CAS = 135;
const OP_DEFER_RUN = 136;
const OP_ASYNC_SPAWN = 137;
const OP_ASYNC_SCOPE = 138;
const OP_BIN_SHL_K = 139;
const OP_BIN_SHR_K = 140;
const OP_BIN_USHR_K = 141;
const OP_ASYNC_POOL = 142;
const OP_COUNT = 143;
const CELL_FWD_MODE = new Uint8Array(OP_COUNT);
for (const op of [
  OP_TERM_BRANCH, OP_TERM_SWITCH, OP_TERM_RETURN,
  OP_BR_LE_K, OP_BR_LT_K, OP_BR_GT_K, OP_BR_EQ_K, OP_BR_EQ_K_EDGE, OP_BR_TAG,
  OP_BIN_INT_ADD_K, OP_BIN_INT_SUB_K, OP_BIN_BIT_AND_K, OP_BIN_BIT_XOR_K,
  OP_BIN_SHL_K, OP_BIN_SHR_K, OP_BIN_USHR_K,
  OP_BIN_LT_K, OP_BIN_LE_K, OP_BIN_GT_K, OP_BIN_GE_K, OP_BIN_EQ_K, OP_BIN_NE_K,
  OP_INT_WRAP_ADD_K, OP_INT_WRAP_SUB_K, OP_INT_WRAP_MUL_K,
  OP_FIELD_GET, OP_FIELD_LEN, OP_COLL_LEN, OP_PAYLOAD_0, OP_PAYLOAD_1, OP_PAYLOAD_2, OP_PAYLOAD,
  OP_TUPLE_GET, OP_TAG_IS, OP_STR_RUNE_LEN, OP_STR_BYTES, OP_STR_TO_STRING, OP_SHOW_SCALAR,
  OP_INT_TO_FLOAT, OP_INT_TO_INT, OP_INT_TO_BITS, OP_UNARY, OP_LOCAL_CELL_NEW,
  OP_COLL_PUSH_BYTE_K, OP_VARIANT_1,
]) CELL_FWD_MODE[op] = 1;
for (const op of [
  OP_BR_LT, OP_BR_LT_EDGE,
  OP_BIN_INT_ADD, OP_BIN_INT_SUB, OP_BIN_INT_MUL, OP_BIN_DIV, OP_BIN_REM,
  OP_BIN_BIT_AND, OP_BIN_BIT_OR, OP_BIN_BIT_XOR, OP_BIN_SHL, OP_BIN_SHR, OP_BIN_USHR,
  OP_BIN_LT, OP_BIN_LE, OP_BIN_GT, OP_BIN_GE, OP_BIN_EQ, OP_BIN_NE,
  OP_INT_WRAP_ADD, OP_INT_WRAP_SUB, OP_INT_WRAP_MUL, OP_INT_WRAP_SHL, OP_INT_WRAP_SHR, OP_INT_WRAP_USHR,
  OP_LOCAL_CELL_SET, OP_FIELD_SET, OP_COLL_BYTE_AT, OP_COLL_GET_LIST,
  OP_COLL_PUSH, OP_COLL_PUSH_BYTE, OP_STR_PUSH, OP_INDEX, OP_REF_EQ, OP_VARIANT_2,
]) CELL_FWD_MODE[op] = 2;
CELL_FWD_MODE[OP_CALL_DIRECT_VM] = 3;
const NEED_GEN = Symbol("need_gen");

const TERM_GOTO = 1;
const TERM_BRANCH = 2;
const TERM_SWITCH = 3;
const TERM_RETURN = 4;
const TERM_UNREACHABLE = 5;

class KeelPanicError extends Error {
  constructor(message, at = noSpan, suppressed = [], code = "E_PANIC") {
    super(message);
    this.name = "KeelPanicError";
    this.code = code;
    this.at = at;
    this.suppressed = suppressed;
  }
}

function marshalJsToKeel(ty, val, fnName, idx) {
  switch (ty) {
    case "bool":
      if (typeof val !== "boolean") {
        throw new TypeError(`${fnName}: arg ${idx} expected boolean`);
      }
      return val;
    case "int":
      if (typeof val !== "bigint") {
        throw new TypeError(`${fnName}: arg ${idx} expected bigint (Int64)`);
      }
      if (val < I64_MIN || val > I64_MAX) {
        throw new RangeError(`${fnName}: arg ${idx} out of signed 64-bit integer range`);
      }
      return val;
    case "float":
      if (typeof val !== "number") {
        throw new TypeError(`${fnName}: arg ${idx} expected number (Float64)`);
      }
      return val;
    case "rune":
      if (
        typeof val !== "number" ||
        !Number.isInteger(val) ||
        val < 0 ||
        val > 0x10ffff ||
        (val >= 0xd800 && val <= 0xdfff)
      ) {
        throw new RangeError(`${fnName}: arg ${idx} expected valid Unicode scalar codepoint`);
      }
      return makeRune(val);
    case "string":
      if (typeof val !== "string") {
        throw new TypeError(`${fnName}: arg ${idx} expected string`);
      }
      if (!isWellFormedUtf16(val)) {
        throw new RangeError(`${fnName}: arg ${idx} contains unpaired UTF-16 surrogate`);
      }
      return val;
    case "bytes":
      if (!(val instanceof Uint8Array)) {
        throw new TypeError(`${fnName}: arg ${idx} expected Uint8Array`);
      }
      return bytes(new Uint8Array(val));
    default:
      throw new TypeError(`${fnName}: unsupported ABI parameter type ${ty}`);
  }
}

function marshalKeelScalarToJs(ty, val, fnName) {
  switch (ty) {
    case "unit":
      if (!val || val.k !== "unit") throw new TypeError(`${fnName}: expected Unit return`);
      return undefined;
    case "bool":
      if (typeof val !== "boolean") throw new TypeError(`${fnName}: expected Bool return`);
      return val;
    case "int":
      if (typeof val !== "bigint") throw new TypeError(`${fnName}: expected Int return`);
      return val;
    case "float":
      if (typeof val !== "number") throw new TypeError(`${fnName}: expected Float return`);
      return val;
    case "rune":
      if (!val || val.k !== "rune") throw new TypeError(`${fnName}: expected Rune return`);
      return val.value;
    case "string":
      if (typeof val !== "string") throw new TypeError(`${fnName}: expected String return`);
      return val;
    case "bytes":
      if (!val || val.k !== "bytes") throw new TypeError(`${fnName}: expected Bytes return`);
      return new Uint8Array(val.data);
    default:
      throw new TypeError(`${fnName}: unsupported ABI return type ${ty}`);
  }
}

function marshalKeelRetToJs(retSpec, val, fnName) {
  if (retSpec && typeof retSpec === "object" && retSpec.kind === "result_str") {
    if (!val || val.k !== "variant" || (val.tag !== "Ok" && val.tag !== "Err") || val.len < 1) {
      throw new TypeError(`${fnName}: expected Result[T, String] return`);
    }
    if (val.tag === "Ok") {
      return { ok: true, value: marshalKeelScalarToJs(retSpec.ok, val.a0, fnName) };
    }
    const errVal = val.a0;
    if (typeof errVal !== "string") {
      throw new TypeError(`${fnName}: expected String payload in Result.Err`);
    }
    return { ok: false, error: errVal };
  }
  return marshalKeelScalarToJs(retSpec, val, fnName);
}

const RESERVED_INSTANCE_PROPS = new Set([
  "then", "catch", "finally", "dispose", "lastTrace", "lastOutput",
  "constructor", "__proto__", "prototype", "toString", "valueOf",
]);

export {
  CONTINUE, DONE, SUSPENDED, PANICKED, FAST_DEOPT_SENTINEL,
  I64_MAX, I64_MIN, FNV_OFFSET, FNV_PRIME, noSpan,
  utf8Encoder, utf8Decoder,
  MAX_STDIN_LINE_BYTES, MAX_STDIN_BYTES, MAX_META_BYTES, MAX_JSON_DEPTH,
  checkJsonDepth, isWellFormedUtf16, writeAllSync, binaryString, rawLinuxEnv,
  bytesEqual, bytesCompare, ocamlEscapeBytes, ocamlFloatString,
  fnvByte, fnvInt64, fnvTagInt64, fnvWriteBytes, fnvWriteAscii,
  scratchF64Buf, scratchF64Dv, scratchSimdBufB, scratchSimdDvB,
  scratchSimdBufOut, scratchSimdDvOut,
  emptyU8, BYTE_BIG, ASCII_RUNES, makeRune,
  floatBits64, bits64ToFloat, makePacked,
  unit, list, tuple, closure, bytes, quote, QNAN_BITS,
  invalid, Panic, diagnostic, HAS_NODE_BUFFER,
  OP_OTHER, OP_LIT, OP_CONST_GET, OP_UNARY,
  OP_BIN_INT_ADD, OP_BIN_INT_SUB, OP_BIN_INT_MUL, OP_BIN_DIV, OP_BIN_REM,
  OP_BIN_BIT_AND, OP_BIN_BIT_OR, OP_BIN_BIT_XOR,
  OP_BIN_SHL, OP_BIN_SHR, OP_BIN_USHR,
  OP_BIN_LT, OP_BIN_LE, OP_BIN_GT, OP_BIN_GE, OP_BIN_EQ, OP_BIN_NE, OP_BIN_OTHER,
  OP_INT_WRAP_ADD, OP_INT_WRAP_SUB, OP_INT_WRAP_MUL,
  OP_INT_WRAP_SHL, OP_INT_WRAP_SHR, OP_INT_WRAP_USHR,
  OP_INT_TO_FLOAT, OP_INT_TO_INT, OP_INT_TO_BITS, OP_INT_OTHER,
  OP_TUPLE_MAKE, OP_TUPLE_GET, OP_CONSTRUCT, OP_FIELD_GET, OP_FIELD_SET,
  OP_COPY, OP_VARIANT, OP_TAG_IS, OP_LIST_MAKE, OP_INDEX,
  OP_COLL_NEW, OP_COLL_PUSH, OP_COLL_POP, OP_COLL_SET, OP_COLL_GET_LIST,
  OP_COLL_BYTE_AT, OP_COLL_LEN, OP_COLL_PUSH_BYTE, OP_COLL_SET_BYTE,
  OP_BUILDER_NEW, OP_BUILDER_FREEZE, OP_SLICE_BORROW, OP_STRING_OP,
  OP_CELL_NEW, OP_CELL_GET, OP_CELL_SET, OP_CLOSURE_MAKE, OP_CALL_DIRECT,
  OP_REF_EQ, OP_PANIC, OP_TRACE, OP_RECOVER_ENTER, OP_RECOVER_EXIT,
  OP_SIMD_OP, OP_EVIDENCE_MAKE, OP_DEFER_PUSH, OP_COLL_SYNC,
  OP_CALL_INDIRECT, OP_CALL_WITNESS,
  OP_PAYLOAD, OP_PAYLOAD_0, OP_PAYLOAD_1, OP_PAYLOAD_2,
  OP_VARIANT_1, OP_VARIANT_2, OP_VARIANT_3,
  OP_BIN_INT_ADD_K, OP_BIN_INT_SUB_K, OP_BIN_BIT_AND_K, OP_BIN_BIT_XOR_K,
  OP_BIN_LT_K, OP_BIN_LE_K, OP_BIN_GT_K, OP_BIN_GE_K, OP_BIN_EQ_K, OP_BIN_NE_K,
  OP_INT_WRAP_ADD_K, OP_INT_WRAP_SUB_K, OP_INT_WRAP_MUL_K,
  OP_CALL_DIRECT_VM, OP_CALL_DIRECT_FAST,
  OP_LOCAL_CELL_NEW, OP_LOCAL_CELL_GET, OP_LOCAL_CELL_SET,
  OP_TERM_GOTO, OP_TERM_BRANCH, OP_TERM_SWITCH, OP_TERM_RETURN, OP_TERM_UNREACHABLE,
  OP_BR_LE_K, OP_BR_LT_K, OP_BR_GT_K, OP_BR_EQ_K, OP_BR_TAG,
  OP_FIELD_LEN, OP_STR_PUSH, OP_STR_BYTES, OP_STR_TO_STRING, OP_STR_RUNE_LEN,
  OP_IO_OP, OP_COLL_INSERT_PRIM, OP_BR_LT, OP_BR_EQ_K_EDGE,
  OP_LOCAL_CELL_ADD_K, OP_COLL_PUSH_BYTE_K, OP_BR_LT_EDGE,
  OP_SHOW_SCALAR, OP_STR_BYTE_VIEW, OP_BYTE_VIEW_LEN, OP_BYTE_VIEW_AT,
  OP_GUARD_GET, OP_GUARD_SET, OP_ASYNC_AWAIT,
  OP_CHAN_NEW, OP_CHAN_SEND, OP_CHAN_RECV, OP_CHAN_CLOSE,
  OP_ATOMIC_NEW, OP_ATOMIC_FETCH_ADD, OP_ATOMIC_LOAD, OP_ATOMIC_STORE, OP_ATOMIC_CAS,
  OP_MUTEX_NEW, OP_MUTEX_WITH_LOCK,
  OP_DEFER_RUN, OP_ASYNC_SPAWN, OP_ASYNC_SCOPE, OP_ASYNC_POOL,
  OP_BIN_SHL_K, OP_BIN_SHR_K, OP_BIN_USHR_K, OP_COUNT,
  CELL_FWD_MODE, NEED_GEN,
  TERM_GOTO, TERM_BRANCH, TERM_SWITCH, TERM_RETURN, TERM_UNREACHABLE,
  KeelPanicError, marshalJsToKeel, marshalKeelScalarToJs, marshalKeelRetToJs,
  RESERVED_INSTANCE_PROPS,
};
