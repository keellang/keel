// Keel WebAssembly host step decoder, JIT environment wiring, and synchronous register VM execution.
import {
  FAST_DEOPT_SENTINEL, I64_MAX, I64_MIN, BYTE_BIG, floatBits64, makePacked,
  fnvByte, fnvInt64, fnvTagInt64,
  unit, list, tuple, closure, invalid, Panic, diagnostic,
  OP_LIT, OP_CONST_GET, OP_UNARY,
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
  OP_GUARD_GET, OP_GUARD_SET,
  OP_ATOMIC_NEW, OP_ATOMIC_FETCH_ADD, OP_ATOMIC_LOAD, OP_ATOMIC_STORE, OP_ATOMIC_CAS,
  OP_DEFER_RUN,
  OP_BIN_SHL_K, OP_BIN_SHR_K, OP_BIN_USHR_K,
  NEED_GEN, TERM_GOTO, TERM_BRANCH, TERM_SWITCH, TERM_RETURN, TERM_UNREACHABLE,
} from "./abi.mjs";
import {
  Variant, materializeWasmVariant, variantItem, none, some, ok, err,
  intResult, scalarString, simdOp, numberMember, binary,
  isPrimKey, tablePrimGetFromContents, tablePrimGetUnboxed, tablePrimContainsDirect,
  tablePrimRemoveDirect, tablePrimRemoveUnboxed, tablePrimInsertDirect, tablePrimOp, tableNonPrimOp, writeData,
  hashValueSync, equalFullSync, tableMemberSync,
  newBuilder, newCollection, contents, length, index, equalSync,
  fieldOther, field, slice, appendBytes,
  growByteBuilder, freezeByteBuilder, asByte,
  countRunes, bytesToStringFast, stringByteView, byteViewAt,
  stringToBytesFast, pushStringFast, stringOp,
  tableEntries, snapshotTable, writableTable, popList, collectionMemberSync,
} from "./values_collections.mjs";
import { tryCallFast, callFastC1YJ, callFastC1YJ_U, callFastC1YJ_J, callFastC1YJ_S, callFastJ1J, callFastJ2J } from "./fast_exec.mjs";
import { Fifo, park, yieldTurn } from "./scheduler_async.mjs";

function ensureJitSlots(rt, sp, n) {
  let f = rt.vmStack[sp];
  if (!f) {
    f = { fn: null, slots: makePacked(n > 32 ? n : 32, undefined), pc: 0, guards: null, retDst: 0 };
    rt.vmStack[sp] = f;
  } else if (!f.slots || f.slots.length < n) {
    f.slots = makePacked(n > 32 ? n : 32, undefined);
  }
  return f.slots;
}
function callSlowOp(rt, sp, op, site, slots, a0, a1, bigVal, depth) {
  const sv = rt.vmSp;
  rt.vmSp = sp + 1;
  try {
    return execSlowSyncOp(rt, op, site, slots, a0, a1, bigVal, depth);
  } finally {
    rt.vmSp = sv;
  }
}

function callVmFallback(rt, sp, nd, at, cl, ca, n) {
  const sv = rt.vmSp;
  rt.vmSp = sp + 1;
  try {
    return rt.runSyncVM(nd, at, cl, ca, n, true);
  } finally {
    rt.vmSp = sv;
  }
}

function callSyncFallback(rt, sp, nd, at, cl, ca, n) {
  const sv = rt.vmSp;
  rt.vmSp = sp + 1;
  try {
    return rt.callSync(null, null, nd, at, cl, ca, n);
  } finally {
    rt.vmSp = sv;
  }
}

let SYNC_JIT_ENV = null;
function initSyncJitEnv() {
  if (SYNC_JIT_ENV) return SYNC_JIT_ENV;
  SYNC_JIT_ENV = {
    ensureJitSlots, unit, some, none, Panic, BYTE_BIG, I64_MIN, I64_MAX,
    fnvByte, fnvInt64, fnvTagInt64, writeData,
    binary, contents, length, field, fieldOther, materializeWasmVariant,
    Variant, tablePrimGetFromContents, tablePrimGetUnboxed, tablePrimContainsDirect,
    tablePrimRemoveDirect, tablePrimRemoveUnboxed, tablePrimInsertDirect, tableNonPrimOp, isPrimKey,
    growByteBuilder, pushStringFast, appendBytes, slice, tuple,
    popList, stringByteView, byteViewAt, countRunes, scalarString,
    stringToBytesFast, bytesToStringFast, freezeByteBuilder, newBuilder,
    newCollection, tableEntries, snapshotTable, list, closure, diagnostic, makePacked, FAST_DEOPT_SENTINEL,
    yieldTurn, park, Fifo, equalSync, ok, err,
    tryCallFast, callFastC1YJ, callFastC1YJ_U, callFastC1YJ_J, callFastC1YJ_S, callFastJ1J, callFastJ2J, execSlowSyncOp,
    callSlowOp, callVmFallback, callSyncFallback,
  };
  return SYNC_JIT_ENV;
}
function applyEdge(slots, edges, edgeIdx, edgeTmp) {
  const pair = edges[edgeIdx];
  const dst = pair[0], src = pair[1];
  const n = dst.length;
  if (n === 1) {
    slots[dst[0]] = slots[src[0]];
  } else if (n === 2) {
    const v0 = slots[src[0]], v1 = slots[src[1]];
    slots[dst[0]] = v0;
    slots[dst[1]] = v1;
  } else if (n === 3) {
    const v0 = slots[src[0]], v1 = slots[src[1]], v2 = slots[src[2]];
    slots[dst[0]] = v0;
    slots[dst[1]] = v1;
    slots[dst[2]] = v2;
  } else {
    for (let j = 0; j < n; j++) edgeTmp[j] = slots[src[j]];
    for (let j = 0; j < n; j++) slots[dst[j]] = edgeTmp[j];
  }
}

function prepareStepDecoder(bytes, fnCount) {
  if (!(bytes instanceof Uint8Array) || bytes.length < 8) return null;
  if (bytes[0] !== 0x00 || bytes[1] !== 0x61 || bytes[2] !== 0x73 || bytes[3] !== 0x6d ||
      bytes[4] !== 0x01 || bytes[5] !== 0x00 || bytes[6] !== 0x00 || bytes[7] !== 0x00) return null;
  let pos = 8;
  const readUleb = () => {
    let val = 0, shift = 0;
    for (;;) {
      if (pos >= bytes.length) return -1;
      const b = bytes[pos++];
      val |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return val >>> 0;
      shift += 7;
      if (shift > 35) return -1;
    }
  };
  const skipName = () => {
    const len = readUleb();
    if (len < 0 || pos + len > bytes.length) { pos = bytes.length + 1; return; }
    pos += len;
  };
  const skipLimits = () => {
    const flags = bytes[pos++];
    readUleb();
    if (flags & 1) readUleb();
  };

  let numFuncImports = 0;
  let elemFuncs = null;
  let codeStart = -1, codeEnd = -1;
  while (pos < bytes.length) {
    const secId = bytes[pos++];
    const secLen = readUleb();
    if (secLen < 0 || pos + secLen > bytes.length) return null;
    const secEnd = pos + secLen;
    if (secId === 2) {
      const cnt = readUleb();
      for (let i = 0; i < cnt && pos < secEnd; i++) {
        skipName();
        skipName();
        const kind = bytes[pos++];
        if (kind === 0x00) { readUleb(); numFuncImports++; }
        else if (kind === 0x01) { pos++; skipLimits(); }
        else if (kind === 0x02) { skipLimits(); }
        else if (kind === 0x03) { pos += 2; }
        else { pos = secEnd; break; }
      }
      pos = secEnd;
    } else if (secId === 9) {
      const cnt = readUleb();
      if (cnt === 1 && bytes[pos] === 0x00 && bytes[pos + 1] === 0x41 && bytes[pos + 2] === 0x00 && bytes[pos + 3] === 0x0b) {
        pos += 4;
        const n = readUleb();
        elemFuncs = new Int32Array(n);
        for (let i = 0; i < n; i++) elemFuncs[i] = readUleb();
      }
      pos = secEnd;
    } else if (secId === 10) {
      codeStart = pos;
      codeEnd = secEnd;
      pos = secEnd;
    } else {
      pos = secEnd;
    }
  }
  if (numFuncImports !== 7 || codeStart < 0) return null;

  pos = codeStart;
  const bodyCount = readUleb();
  if (bodyCount < fnCount) return null;
  const bodyRanges = new Int32Array(bodyCount * 2);
  for (let i = 0; i < bodyCount; i++) {
    const bsz = readUleb();
    if (bsz < 0 || pos + bsz > codeEnd) return null;
    bodyRanges[i * 2] = pos;
    bodyRanges[i * 2 + 1] = pos + bsz;
    pos += bsz;
  }
  return { bytes, numFuncImports, elemFuncs, bodyCount, bodyRanges };
}

function decodeFnTerms(dec, fn) {
  if (!dec || fn.termsDecoded) return;
  fn.termsDecoded = true;
  const fi = fn.fnIndex;
  const defIdx = dec.elemFuncs ? (dec.elemFuncs[fi] - dec.numFuncImports) : fi;
  if (defIdx < 0 || defIdx >= dec.bodyCount) return;
  const bytes = dec.bytes;
  let pos = dec.bodyRanges[defIdx * 2];
  const bEnd = dec.bodyRanges[defIdx * 2 + 1];
  const readUleb = () => {
    let val = 0, shift = 0;
    for (;;) {
      if (pos >= bEnd) return -1;
      const b = bytes[pos++];
      val |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return val >>> 0;
      shift += 7;
      if (shift > 35) return -1;
    }
  };
  const readSleb32 = () => {
    let val = 0, shift = 0, b = 0;
    for (;;) {
      if (pos >= bEnd) return 0;
      b = bytes[pos++];
      val |= (b & 0x7f) << shift;
      shift += 7;
      if ((b & 0x80) === 0) break;
      if (shift > 35) return 0;
    }
    if (shift < 32 && (b & 0x40) !== 0) val |= (~0 << shift);
    return val | 0;
  };
  const localGroups = readUleb();
  for (let g = 0; g < localGroups; g++) {
    readUleb();
    pos++;
  }
  if (pos >= bEnd || bytes[bEnd - 1] !== 0x0b) return;
  const limitPos = bEnd - 1;
  const ops = [];
  const vals = [];
  let ok = true;
  while (pos < limitPos) {
    const op = bytes[pos++];
    let v = 0;
    switch (op) {
      case 0x00: case 0x05: case 0x0b: case 0x0f:
      case 0x47: case 0x49: case 0x4d:
        break;
      case 0x03: case 0x04:
        v = bytes[pos++];
        if (v !== 0x40) ok = false;
        break;
      case 0x0c: case 0x10: case 0x20: case 0x21: case 0x22:
        v = readUleb();
        break;
      case 0x36: {
        const al = readUleb();
        const off = readUleb();
        if (al !== 2 || off !== 0) ok = false;
        break;
      }
      case 0x41:
        v = readSleb32();
        break;
      default:
        ok = false;
        break;
    }
    if (!ok) break;
    ops.push(op);
    vals.push(v);
  }
  if (!ok || pos !== limitPos) return;

  let nonNullSites = 0;
  const nullPcs = [];
  for (let pc = 0; pc < fn.sites.length; pc++) {
    if (fn.sites[pc] === null) nullPcs.push(pc);
    else nonNullSites++;
  }

  let opCalls = 0;
  const parsedTerms = [];
  let ti = 0;
  const tlen = ops.length;
  const parseJump = () => {
    if (ti + 1 < tlen && ops[ti] === 0x41 && ops[ti + 1] === 0x21 && vals[ti + 1] === 1) {
      const target = vals[ti];
      ti += 2;
      return { edge: -1, target };
    }
    if (ti + 4 < tlen &&
        ops[ti] === 0x20 && vals[ti] === 0 &&
        ops[ti + 1] === 0x41 &&
        ops[ti + 2] === 0x10 && vals[ti + 2] === 4 &&
        ops[ti + 3] === 0x41 &&
        ops[ti + 4] === 0x21 && vals[ti + 4] === 1) {
      const edge = vals[ti + 1];
      const target = vals[ti + 3];
      ti += 5;
      return { edge, target };
    }
    return null;
  };
  const parseSwitchRest = (slot, cases) => {
    if (ti + 4 < tlen &&
        ops[ti] === 0x20 && vals[ti] === 0 &&
        ops[ti + 1] === 0x41 && vals[ti + 1] === slot &&
        ops[ti + 2] === 0x41 &&
        ops[ti + 3] === 0x10 && vals[ti + 3] === 3 &&
        ops[ti + 4] === 0x04) {
      const tix = vals[ti + 2];
      if (tix < 0 || tix >= fn.tags.length) return null;
      ti += 5;
      const yes = parseJump();
      if (!yes || ti >= tlen || ops[ti] !== 0x05) return null;
      ti++;
      cases.push(fn.tags[tix], yes.edge, yes.target);
      const res = parseSwitchRest(slot, cases);
      if (!res || ti >= tlen || ops[ti] !== 0x0b) return null;
      ti++;
      return res;
    }
    const other = parseJump();
    if (!other) return null;
    return { k: TERM_SWITCH, slot, cases, otherEdge: other.edge, otherTarget: other.target };
  };

  while (ti < tlen) {
    if (ops[ti] === 0x10 && vals[ti] === 1) {
      opCalls++;
      ti++;
      continue;
    }
    if (ops[ti] === 0x10 && vals[ti] === 6) {
      ti++;
      if (ti >= tlen) { ok = false; break; }
      if (ops[ti] === 0x00) {
        parsedTerms.push({ k: TERM_UNREACHABLE });
        ti++;
        continue;
      }
      const jmp = parseJump();
      if (jmp) {
        parsedTerms.push({ k: TERM_GOTO, edge: jmp.edge, target: jmp.target });
        continue;
      }
      if (ti + 4 < tlen &&
          ops[ti] === 0x20 && vals[ti] === 0 &&
          ops[ti + 1] === 0x41 &&
          ops[ti + 2] === 0x10 && vals[ti + 2] === 5 &&
          ops[ti + 3] === 0x41 && vals[ti + 3] === 0 &&
          ops[ti + 4] === 0x0f) {
        parsedTerms.push({ k: TERM_RETURN, slot: vals[ti + 1] });
        ti += 5;
        continue;
      }
      if (ti + 3 < tlen &&
          ops[ti] === 0x20 && vals[ti] === 0 &&
          ops[ti + 1] === 0x41 &&
          ops[ti + 2] === 0x10 && vals[ti + 2] === 2 &&
          ops[ti + 3] === 0x04) {
        const slot = vals[ti + 1];
        ti += 4;
        const yes = parseJump();
        if (!yes || ti >= tlen || ops[ti] !== 0x05) { ok = false; break; }
        ti++;
        const no = parseJump();
        if (!no || ti >= tlen || ops[ti] !== 0x0b) { ok = false; break; }
        ti++;
        parsedTerms.push({
          k: TERM_BRANCH, slot,
          yesEdge: yes.edge, yesTarget: yes.target,
          noEdge: no.edge, noTarget: no.target,
        });
        continue;
      }
      if (ti + 4 < tlen &&
          ops[ti] === 0x20 && vals[ti] === 0 &&
          ops[ti + 1] === 0x41 &&
          ops[ti + 2] === 0x41 &&
          ops[ti + 3] === 0x10 && vals[ti + 3] === 3 &&
          ops[ti + 4] === 0x04) {
        const slot = vals[ti + 1];
        const tix = vals[ti + 2];
        if (tix < 0 || tix >= fn.tags.length) { ok = false; break; }
        ti += 5;
        const yes = parseJump();
        if (!yes || ti >= tlen || ops[ti] !== 0x05) { ok = false; break; }
        ti++;
        const cases = [fn.tags[tix], yes.edge, yes.target];
        const sw = parseSwitchRest(slot, cases);
        if (!sw || ti >= tlen || ops[ti] !== 0x0b) { ok = false; break; }
        ti++;
        parsedTerms.push(sw);
        continue;
      }
      ok = false;
      break;
    }
    ti++;
  }
  if (!ok || opCalls !== nonNullSites || parsedTerms.length !== nullPcs.length) return;

  const siteLen = fn.sites.length;
  const edgeLen = fn.edges.length;
  const checkJump = (edge, target) =>
    target >= 0 && target < siteLen && (edge === -1 || (edge >= 0 && edge < edgeLen));
  for (let bi = 0; bi < parsedTerms.length; bi++) {
    const t = parsedTerms[bi];
    if (t.k === TERM_GOTO && !checkJump(t.edge, t.target)) { ok = false; break; }
    if (t.k === TERM_BRANCH && (!checkJump(t.yesEdge, t.yesTarget) || !checkJump(t.noEdge, t.noTarget))) {
      ok = false;
      break;
    }
    if (t.k === TERM_SWITCH) {
      if (!checkJump(t.otherEdge, t.otherTarget)) { ok = false; break; }
      for (let ci = 0; ci < t.cases.length; ci += 3) {
        if (!checkJump(t.cases[ci + 1], t.cases[ci + 2])) { ok = false; break; }
      }
    }
  }
  if (!ok) return;

  const terms = makePacked(siteLen, null);
  let maxSlot = fn.slotCount - 1;
  for (let bi = 0; bi < nullPcs.length; bi++) {
    const t = parsedTerms[bi];
    terms[nullPcs[bi]] = t;
    if (t && t.slot !== undefined && t.slot > maxSlot) maxSlot = t.slot;
  }
  fn.slotCount = maxSlot + 1;
  fn.terms = terms;
}

export function execSlowSyncOp(rt, op, site, slots, a0, a1, bigVal, depth) {
  const at = site.at;
  const n = site.argc;
  const a = n > 0 ? slots[a0] : undefined;
  const b = n > 1 ? slots[a1] : undefined;
  switch (op) {
    case OP_CONST_GET: {
      const cname = site.imm;
      if (!rt.constants.has(cname)) diagnostic("E_RUNTIME", "missing constant " + cname, "read", at);
      return rt.constants.get(cname);
    }
    case OP_UNARY: {
      const imm = site.imm;
      if (imm === "!") return !a;
      if (imm === "~") return ~a;
      if (imm === "-") return typeof a === "number" ? -a : intResult(at, null, -a);
      return invalid(imm);
    }
    case OP_BIN_INT_ADD:
      if (typeof a === "bigint") {
        const r = a + b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a + b;
    case OP_BIN_INT_SUB:
      if (typeof a === "bigint") {
        const r = a - b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a - b;
    case OP_BIN_INT_MUL:
      if (typeof a === "bigint") {
        const r = a * b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a * b;
    case OP_BIN_DIV:
      if (typeof a === "bigint") {
        if (b === 0n) throw new Panic("division by zero", at);
        const r = a / b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a / b;
    case OP_BIN_REM:
      if (typeof a === "bigint") {
        if (b === 0n) throw new Panic("division by zero", at);
        const r = a % b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a % b;
    case OP_BIN_BIT_AND: return a & b;
    case OP_BIN_BIT_OR: return a | b;
    case OP_BIN_BIT_XOR: return a ^ b;
    case OP_BIN_BIT_AND_K: return a & bigVal;
    case OP_BIN_BIT_XOR_K: return a ^ bigVal;
    case OP_BIN_LT: return (typeof a === "bigint" || typeof a === "number") ? a < b : binary(at, "<", a, b);
    case OP_BIN_LE: return (typeof a === "bigint" || typeof a === "number") ? a <= b : binary(at, "<=", a, b);
    case OP_BIN_GT: return (typeof a === "bigint" || typeof a === "number") ? a > b : binary(at, ">", a, b);
    case OP_BIN_GE: return (typeof a === "bigint" || typeof a === "number") ? a >= b : binary(at, ">=", a, b);
    case OP_BIN_LT_K: return a < bigVal;
    case OP_BIN_LE_K: return a <= bigVal;
    case OP_BIN_GT_K: return a > bigVal;
    case OP_BIN_GE_K: return a >= bigVal;
    case OP_BIN_EQ_K: return a === bigVal;
    case OP_BIN_NE_K: return a !== bigVal;
    case OP_BIN_SHL:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, a << b);
    case OP_BIN_SHR:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, a >> b);
    case OP_BIN_USHR:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, BigInt.asUintN(64, a) >> b);
    case OP_BIN_SHL_K: return BigInt.asIntN(64, a << bigVal);
    case OP_BIN_SHR_K: return BigInt.asIntN(64, a >> bigVal);
    case OP_BIN_USHR_K: return BigInt.asIntN(64, BigInt.asUintN(64, a) >> bigVal);
    case OP_BIN_EQ: {
      const eq = equalSync(a, b);
      return eq !== null ? eq : equalFullSync((nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), false, a, b);
    }
    case OP_BIN_NE: {
      const eq = equalSync(a, b);
      return eq !== null ? !eq : !equalFullSync((nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), false, a, b);
    }
    case OP_BIN_OTHER: return binary(at, site.imm, a, b);
    case OP_INT_WRAP_ADD: return BigInt.asIntN(64, a + b);
    case OP_INT_WRAP_SUB: return BigInt.asIntN(64, a - b);
    case OP_INT_WRAP_MUL: return BigInt.asIntN(64, a * b);
    case OP_INT_WRAP_ADD_K: return BigInt.asIntN(64, a + bigVal);
    case OP_INT_WRAP_SUB_K: return BigInt.asIntN(64, a - bigVal);
    case OP_INT_WRAP_MUL_K: return BigInt.asIntN(64, a * bigVal);
    case OP_INT_WRAP_SHL: return BigInt.asIntN(64, a << (b & 63n));
    case OP_INT_WRAP_SHR: return BigInt.asIntN(64, a >> (b & 63n));
    case OP_INT_WRAP_USHR: return BigInt.asIntN(64, BigInt.asUintN(64, a) >> (b & 63n));
    case OP_INT_TO_FLOAT: return Number(a);
    case OP_INT_TO_INT:
      if (!(a >= -(2 ** 63) && a < 2 ** 63)) throw new Panic("float to int out of range", at);
      return BigInt(Math.trunc(a));
    case OP_INT_TO_BITS: return floatBits64(a);
    case OP_INT_OTHER: return numberMember(at, site.imm, a, b);
    case OP_CELL_NEW: return { k: "cell", value: a };
    case OP_GUARD_GET: return a.mutex.value;
    case OP_GUARD_SET: a.mutex.value = b; return unit;
    case OP_CELL_GET: return a.value;
    case OP_CELL_SET: a.value = b; return unit;
    case OP_PAYLOAD: return variantItem(a, a1);
    case OP_TAG_IS: return a.tag === site.imm;
    case OP_VARIANT_1: return new Variant(site.vOwner, site.vTag, 1, a, undefined, undefined, null);
    case OP_VARIANT_2: return new Variant(site.vOwner, site.vTag, 2, a, b, undefined, null);
    case OP_VARIANT_3: return new Variant(site.vOwner, site.vTag, 3, a, b, slots[site.a2], null);
    case OP_COLL_LEN: return BigInt(length(contents(a)));
    case OP_INDEX: {
      const v = contents(a);
      if (typeof b === "bigint") {
        if (v.k === "list") {
          if (b < 0n || b >= v.items.length) throw new Panic("index out of bounds", at);
          return v.items[Number(b)];
        }
        if (b < 0n || b >= v.data.length) throw new Panic("index out of bounds", at);
        return BYTE_BIG[v.data[Number(b)]];
      }
      if (b.k === "range") return slice(at, v, b, false);
      const idx = index(at, length(v), b);
      return v.k === "list" ? v.items[idx] : BYTE_BIG[v.data[idx]];
    }
    case OP_BUILDER_NEW:
      return newBuilder(n > 0 ? a : undefined, site.aux);
    case OP_BUILDER_FREEZE: {
      const value = contents(a);
      a.value = undefined;
      return value.k === "byte_builder" ? freezeByteBuilder(value) : value;
    }
    case OP_CONSTRUCT: {
      const schema = site.aux, sargs = site.args, vals = new Array(n);
      for (let i = 0; i < n; i++) vals[i] = slots[sargs[i]];
      return { k: schema.kind, owner: schema.name, schema, vals };
    }
    case OP_COPY: {
      let idxs = site.icIdx;
      if (site.icSchema !== a.schema) {
        const keys = site.imm;
        idxs = new Int32Array(keys.length);
        for (let i = 0; i < keys.length; i++) idxs[i] = a.schema.indexMap.get(keys[i]);
        site.icSchema = a.schema;
        site.icIdx = idxs;
      }
      const vals = a.vals.slice(), sargs = site.args;
      for (let i = 0; i < idxs.length; i++) vals[idxs[i]] = slots[sargs[i + 1]];
      return { k: a.k, owner: a.owner, schema: a.schema, vals };
    }
    case OP_VARIANT: {
      const sargs = site.args, rest = new Array(n - 3);
      for (let i = 3; i < n; i++) rest[i - 3] = slots[sargs[i]];
      return new Variant(site.vOwner, site.vTag, n, a, b, slots[site.a2], rest);
    }
    case OP_TUPLE_MAKE: {
      const sargs = site.args, items = new Array(n);
      for (let i = 0; i < n; i++) items[i] = slots[sargs[i]];
      return tuple(items);
    }
    case OP_LIST_MAKE: {
      const sargs = site.args, items = new Array(n);
      for (let i = 0; i < n; i++) items[i] = slots[sargs[i]];
      return list(items);
    }
    case OP_COLL_NEW: return newCollection(site.ty);
    case OP_COLL_POP: return popList(a, site.discard);
    case OP_COLL_SET: {
      const v = contents(a);
      if (b < 0n || b >= v.items.length) throw new Panic("index out of bounds", at);
      v.items[Number(b)] = slots[site.a2];
      if (a.k === "mutable") ++a.version;
      return unit;
    }
    case OP_COLL_GET_LIST: {
      const v = contents(a);
      if (v.k === "list") return b >= 0n && b < v.items.length ? some(v.items[Number(b)]) : none;
      if (isPrimKey(b)) return tablePrimGetFromContents(v, b);
      const [r] = tableMemberSync((nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), v, "get", b, undefined);
      return r;
    }
    case OP_COLL_SYNC: {
      const c = n > 2 ? slots[site.a2] : undefined;
      const sop = site.imm;
      if ((sop === "insert" || sop === "contains" || sop === "remove") && isPrimKey(b)) {
        if (sop === "insert") return tablePrimInsertDirect(a, b, c, site.discard);
        if (sop === "contains") return tablePrimContainsDirect(a, b);
        return tablePrimRemoveDirect(a, b, site.discard);
      }
      if (sop === "entries") return tableEntries(contents(a));
      if (sop === "snapshot") {
        const v = contents(a);
        return v.k === "list" ? list(v.items.slice()) : snapshotTable(v);
      }
      if (sop === "join") return contents(a).items.join(b);
      if (sop !== "insert" && sop !== "contains" && sop !== "remove" && sop !== "get" && sop !== "map" && sop !== "for_each") {
        return stringOp(at, sop, a, b, c);
      }
      return collectionMemberSync(at, (nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), sop, a, b, c);
    }
    case OP_COLL_INSERT_PRIM: {
      const c = n > 2 ? slots[site.a2] : undefined;
      if (isPrimKey(b)) return tablePrimInsertDirect(a, b, c, site.discard);
      return collectionMemberSync(at, (nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), "insert", a, b, c, site.discard);
    }
    case OP_FIELD_LEN: return field(at, a, "len");
    case OP_STR_PUSH: pushStringFast(contents(a), b); return unit;
    case OP_STR_BYTES: return stringToBytesFast(a);
    case OP_STR_TO_STRING: return bytesToStringFast(contents(a).data);
    case OP_STR_RUNE_LEN: return BigInt(countRunes(a));
    case OP_IO_OP: {
      const sargs = site.args, cargs = new Array(n);
      for (let i = 0; i < n; i++) cargs[i] = slots[sargs[i]];
      return rt.execIoOp(null, at, site.imm, cargs);
    }
    case OP_COLL_SET_BYTE: {
      const v = contents(a);
      const bv = asByte(at, slots[site.a2]);
      if (b < 0n || b >= v.used) throw new Panic("index out of bounds", at);
      v.data[Number(b)] = bv;
      return unit;
    }
    case OP_SLICE_BORROW: return slice(at, contents(a), b, true);
    case OP_STRING_OP: return stringOp(at, site.imm, a, b, n > 2 ? slots[site.a2] : undefined);
    case OP_CLOSURE_MAKE: {
      const sargs = site.args, caps = new Array(n);
      for (let i = 0; i < n; i++) caps[i] = slots[sargs[i]];
      return closure(site.imm, caps);
    }
    case OP_EVIDENCE_MAKE: {
      const sargs = site.args, deps = new Array(n);
      for (let i = 0; i < n; i++) deps[i] = slots[sargs[i]];
      return { k: "evidence", name: site.imm, deps };
    }
    case OP_REF_EQ: return a === b;
    case OP_PANIC: throw new Panic(a, at);
    case OP_TRACE: rt.trace.push(a); return unit;
    case OP_ATOMIC_NEW: return { k: "atomic", value: a };
    case OP_ATOMIC_LOAD: return a.value;
    case OP_ATOMIC_STORE: a.value = b; return unit;
    case OP_ATOMIC_FETCH_ADD: {
      const old = a.value, r = old + b;
      if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
      a.value = r;
      return old;
    }
    case OP_ATOMIC_CAS: {
      const old = a.value;
      if (old !== b) return err(old);
      a.value = slots[site.a2];
      return ok(old);
    }
    case OP_SIMD_OP: {
      const sargs = site.args, args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[sargs[i]];
      return simdOp(at, site.imm, args);
    }
    case OP_CALL_DIRECT: {
      const callee = site.aux, sargs = site.args, cargs = new Array(n);
      for (let i = 0; i < n; i++) cargs[i] = slots[sargs[i]];
      return rt.callSync(null, null, depth + 1, at, callee, cargs, n);
    }
    case OP_CALL_WITNESS: {
      const wname = a.name + "." + site.imm;
      const callee = rt.functions.get(wname);
      if (callee) {
        const deps = a.deps, depLen = deps.length, restLen = n - 1, total = depLen + restLen;
        const cargs = new Array(total), sargs = site.args;
        for (let i = 0; i < depLen; i++) cargs[i] = deps[i];
        for (let i = 0; i < restLen; i++) cargs[depLen + i] = slots[sargs[1 + i]];
        return rt.callSync(null, null, depth + 1, at, callee, cargs, total);
      }
      if (site.imm === "show") return scalarString(b);
      const c = n > 2 ? slots[site.a2] : undefined;
      if (site.imm === "eq") return equalFullSync((nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), true, b, c);
      if (site.imm === "hash") {
        c.value = hashValueSync((nm, vs) => rt.callSyncByName(depth + 1, at, nm, vs), c.value, b);
        return unit;
      }
      return invalid(wname);
    }
    default:
      throw new Error("unexpected opcode in runSyncVM: " + op);
  }
}

export function runSyncVM(rt, baseDepth, entryAt, entryFn, entryArgs, entryNargs, suppressJit = false) {
  const maxDepth = rt.maxDepth;
  if (baseDepth > maxDepth) throw new Panic("stack overflow", entryAt);
  if (entryNargs !== entryFn.params.length) {
    diagnostic("E_RUNTIME", "wrong number of arguments for " + entryFn.name, "call", entryAt);
  }
  const vmStack = rt.vmStack;
  const spBase = rt.vmSp;
  let sp = spBase;
  let maxSp = spBase;
  let fn = entryFn;
  if (!suppressJit && baseDepth < 128) {
    let jit = fn._jit;
    if (jit === undefined) {
      if (!fn.vmCode) rt.ensureVmOps(fn);
      const cnt = (fn._jitCalls = (fn._jitCalls || 0) + 1);
      if (cnt >= (fn.hasLoop ? 1 : 32)) jit = rt.compileSyncVmFn(fn);
    }
    if (jit) {
      rt.vmSp = sp + 1;
      try {
        if (entryNargs === 0) return jit(rt, baseDepth, sp);
        if (entryNargs === 1) return jit(rt, baseDepth, sp, entryArgs[0]);
        if (entryNargs === 2) return jit(rt, baseDepth, sp, entryArgs[0], entryArgs[1]);
        if (entryNargs === 3) return jit(rt, baseDepth, sp, entryArgs[0], entryArgs[1], entryArgs[2]);
        if (entryNargs === 4) return jit(rt, baseDepth, sp, entryArgs[0], entryArgs[1], entryArgs[2], entryArgs[3]);
        return jit(rt, baseDepth, sp, ...entryArgs.slice(0, entryNargs));
      } finally {
        rt.vmSp = spBase;
      }
    }
  }
  let cur = vmStack[sp];
  if (!cur) {
    cur = { fn: null, slots: makePacked(Math.max(entryFn.slotCount, 32), undefined), pc: 0, guards: null, retDst: 0 };
    vmStack[sp] = cur;
  } else if (!cur.slots || cur.slots.length < entryFn.slotCount) {
    cur.slots = makePacked(Math.max(entryFn.slotCount, 32), undefined);
  }
  let slots = cur.slots;
  const eparams = fn.params;
  for (let i = 0; i < entryNargs; i++) slots[eparams[i]] = entryArgs[i];
  let code = fn.vmCode || rt.ensureVmOps(fn);
  let aux = fn.vmAux;
  let big = fn.vmBig;
  let vcall = fn.vmCall;
  let vschema = fn.vmSchema;
  let sites = fn.vmSites;
  let edges = fn.edges;
  let pc = fn.vmEntry;
  cur.fn = fn;
  cur.pc = pc;
  cur.guards = null;
  cur.retDst = 0;
  rt.vmSp = sp + 1;

  let depth = baseDepth;
  const edgeTmp = rt.edgeTmp;

  try {
    outer: for (;;) {
      try {
        for (;;) {
          const p = pc;
          const op = code[p];
          const d = code[p + 1];
          const a0 = code[p + 2];
          const a1 = code[p + 3];
          pc = p + 4;
          switch (op) {
            case OP_TERM_GOTO:
              if (a0 >= 0) applyEdge(slots, edges, a0, edgeTmp);
              pc = d;
              continue;
            case OP_TERM_BRANCH: {
              const eb = aux[p >> 2];
              if (slots[a0]) {
                if (eb !== null && eb[0] >= 0) applyEdge(slots, edges, eb[0], edgeTmp);
                pc = d;
              } else {
                if (eb !== null && eb[1] >= 0) applyEdge(slots, edges, eb[1], edgeTmp);
                pc = a1;
              }
              continue;
            }
            case OP_BR_LE_K: pc = slots[a0] <= big[p >> 2] ? d : a1; continue;
            case OP_BR_LT_K: pc = slots[a0] < big[p >> 2] ? d : a1; continue;
            case OP_BR_GT_K: pc = slots[a0] > big[p >> 2] ? d : a1; continue;
            case OP_BR_EQ_K: pc = slots[a0] === big[p >> 2] ? d : a1; continue;
            case OP_BR_EQ_K_EDGE: {
              const eb = aux[p >> 2];
              if (slots[a0] === big[p >> 2]) {
                if (eb[0] >= 0) applyEdge(slots, edges, eb[0], edgeTmp);
                pc = d;
              } else {
                if (eb[1] >= 0) applyEdge(slots, edges, eb[1], edgeTmp);
                pc = a1;
              }
              continue;
            }
            case OP_BR_LT: {
              const ts = aux[p >> 2], va = slots[a0], vb = slots[a1];
              const lt = (typeof va === "bigint" && typeof vb === "bigint") || (typeof va === "number" && typeof vb === "number")
                ? va < vb : binary(sites[p >> 2].at, "<", va, vb);
              pc = lt ? ts[0] : ts[1];
              continue;
            }
            case OP_BR_LT_EDGE: {
              const ts = aux[p >> 2], va = slots[a0], vb = slots[a1];
              const lt = (typeof va === "bigint" && typeof vb === "bigint") || (typeof va === "number" && typeof vb === "number")
                ? va < vb : binary(sites[p >> 2].at, "<", va, vb);
              if (lt) {
                if (ts[2] >= 0) applyEdge(slots, edges, ts[2], edgeTmp);
                pc = ts[0];
              } else {
                if (ts[3] >= 0) applyEdge(slots, edges, ts[3], edgeTmp);
                pc = ts[1];
              }
              continue;
            }
            case OP_BR_TAG: pc = slots[a0].tag === aux[p >> 2] ? d : a1; continue;
            case OP_TERM_SWITCH: {
              const vtag = slots[a0].tag;
              const cs = aux[p >> 2];
              let matched = false;
              for (let ci = 0; ci < cs.length; ci += 3) {
                if (cs[ci] === vtag) {
                  if (cs[ci + 1] >= 0) applyEdge(slots, edges, cs[ci + 1], edgeTmp);
                  pc = cs[ci + 2];
                  matched = true;
                  break;
                }
              }
              if (!matched) {
                if (a1 >= 0) applyEdge(slots, edges, a1, edgeTmp);
                pc = d;
              }
              continue;
            }
            case OP_TERM_RETURN: {
              const retVal = slots[a0];
              cur.guards = null;
              if (sp === spBase) return retVal;
              const retDst = cur.retDst;
              sp--;
              depth--;
              rt.vmSp = sp + 1;
              cur = vmStack[sp];
              fn = cur.fn;
              code = fn.vmCode;
              aux = fn.vmAux;
              big = fn.vmBig;
              vcall = fn.vmCall;
              vschema = fn.vmSchema;
              sites = fn.vmSites;
              edges = fn.edges;
              slots = cur.slots;
              pc = cur.pc;
              slots[retDst] = retVal;
              continue;
            }
            case OP_TERM_UNREACHABLE: throw new Error("unreachable verified IR");

            case OP_LIT: slots[d] = aux[p >> 2]; continue;
            case OP_LOCAL_CELL_NEW:
            case OP_LOCAL_CELL_GET: slots[d] = slots[a0]; continue;
            case OP_GUARD_GET: slots[d] = slots[a0].mutex.value; continue;
            case OP_GUARD_SET: slots[a0].mutex.value = slots[a1]; slots[d] = unit; continue;
            case OP_LOCAL_CELL_SET: slots[a0] = slots[a1]; slots[d] = unit; continue;
            case OP_LOCAL_CELL_ADD_K: {
              const r = slots[a0] + big[p >> 2];
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[a0] = r; slots[d] = unit; continue;
            }
            case OP_PAYLOAD_0: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a0; continue; }
            case OP_PAYLOAD_1: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a1; continue; }
            case OP_PAYLOAD_2: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a2; continue; }
            case OP_TUPLE_GET: slots[d] = slots[a0].items[a1]; continue;

            case OP_BIN_INT_ADD_K: {
              const r = slots[a0] + big[p >> 2];
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[d] = r; continue;
            }
            case OP_BIN_INT_SUB_K: {
              const r = slots[a0] - big[p >> 2];
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[d] = r; continue;
            }
            case OP_BIN_EQ_K: slots[d] = slots[a0] === big[p >> 2]; continue;
            case OP_BIN_NE_K: slots[d] = slots[a0] !== big[p >> 2]; continue;
            case OP_BIN_LT_K: slots[d] = slots[a0] < big[p >> 2]; continue;
            case OP_BIN_LE_K: slots[d] = slots[a0] <= big[p >> 2]; continue;
            case OP_BIN_GT_K: slots[d] = slots[a0] > big[p >> 2]; continue;
            case OP_BIN_GE_K: slots[d] = slots[a0] >= big[p >> 2]; continue;
            case OP_BIN_LT: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va < vb : binary(sites[p >> 2].at, "<", va, vb); continue; }
            case OP_BIN_LE: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va <= vb : binary(sites[p >> 2].at, "<=", va, vb); continue; }
            case OP_BIN_GT: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va > vb : binary(sites[p >> 2].at, ">", va, vb); continue; }
            case OP_BIN_GE: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va >= vb : binary(sites[p >> 2].at, ">=", va, vb); continue; }
            case OP_BIN_BIT_AND: slots[d] = slots[a0] & slots[a1]; continue;
            case OP_BIN_BIT_OR: slots[d] = slots[a0] | slots[a1]; continue;
            case OP_BIN_BIT_XOR: slots[d] = slots[a0] ^ slots[a1]; continue;
            case OP_BIN_BIT_AND_K: slots[d] = slots[a0] & big[p >> 2]; continue;
            case OP_BIN_BIT_XOR_K: slots[d] = slots[a0] ^ big[p >> 2]; continue;
            case OP_VARIANT_1: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 1, slots[a0], undefined, undefined, null); continue; }
            case OP_VARIANT_2: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 2, slots[a0], slots[a1], undefined, null); continue; }
            case OP_VARIANT_3: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 3, slots[a0], slots[a1], slots[vi.a2], null); continue; }
            case OP_BUILDER_NEW: {
              const site = sites[p >> 2];
              slots[d] = newBuilder(site.argc > 0 ? slots[a0] : undefined, site.aux);
              continue;
            }
            case OP_BUILDER_FREEZE: {
              const ba = slots[a0], bv = contents(ba);
              ba.value = undefined;
              slots[d] = bv.k === "byte_builder" ? freezeByteBuilder(bv) : bv;
              continue;
            }
            case OP_STR_BYTES: slots[d] = stringToBytesFast(slots[a0]); continue;
            case OP_STR_TO_STRING: slots[d] = bytesToStringFast(contents(slots[a0]).data); continue;
            case OP_SHOW_SCALAR: {
              const sv = slots[a0];
              slots[d] = typeof sv === "bigint" ? sv.toString() : scalarString(sv);
              continue;
            }
            case OP_COLL_NEW: slots[d] = newCollection(sites[p >> 2].ty); continue;
            case OP_COLL_LEN: slots[d] = BigInt(length(contents(slots[a0]))); continue;
            case OP_CLOSURE_MAKE: {
              const site = sites[p >> 2], sargs = site.args, n = site.argc, caps = new Array(n);
              for (let i = 0; i < n; i++) caps[i] = slots[sargs[i]];
              slots[d] = closure(site.imm, caps);
              continue;
            }
            case OP_LIST_MAKE: {
              const site = sites[p >> 2], sargs = site.args, n = site.argc, items = new Array(n);
              for (let i = 0; i < n; i++) items[i] = slots[sargs[i]];
              slots[d] = list(items);
              continue;
            }
            case OP_EVIDENCE_MAKE: {
              const site = sites[p >> 2], sargs = site.args, n = site.argc, deps = new Array(n);
              for (let i = 0; i < n; i++) deps[i] = slots[sargs[i]];
              slots[d] = { k: "evidence", name: site.imm, deps };
              continue;
            }
            case OP_CALL_WITNESS: {
              const site = sites[p >> 2];
              if (site.imm === "show" && !rt.functions.has(slots[a0].name + ".show")) {
                slots[d] = scalarString(slots[a1]);
                continue;
              }
              cur.pc = pc;
              rt.vmSp = sp + 1;
              slots[d] = execSlowSyncOp(rt, op, site, slots, a0, a1, big[p >> 2], depth);
              continue;
            }
            case OP_COLL_SYNC: {
              const site = sites[p >> 2], sop = site.imm;
              if (sop === "entries") {
                slots[d] = tableEntries(contents(slots[a0]));
                continue;
              }
              if (sop === "snapshot") {
                const v = contents(slots[a0]);
                slots[d] = v.k === "list" ? list(v.items.slice()) : snapshotTable(v);
                continue;
              }
              if (sop === "join") {
                slots[d] = contents(slots[a0]).items.join(slots[a1]);
                continue;
              }
              cur.pc = pc;
              rt.vmSp = sp + 1;
              slots[d] = execSlowSyncOp(rt, op, site, slots, a0, a1, big[p >> 2], depth);
              continue;
            }
            case OP_INT_WRAP_ADD_K: slots[d] = BigInt.asIntN(64, slots[a0] + big[p >> 2]); continue;
            case OP_INT_WRAP_MUL_K: slots[d] = BigInt.asIntN(64, slots[a0] * big[p >> 2]); continue;
            case OP_INT_WRAP_ADD: slots[d] = BigInt.asIntN(64, slots[a0] + slots[a1]); continue;
            case OP_BIN_USHR: {
              const vb = slots[a1];
              if (vb < 0n || vb > 63n) throw new Panic("shift count out of range", sites[p >> 2].at);
              slots[d] = BigInt.asIntN(64, BigInt.asUintN(64, slots[a0]) >> vb);
              continue;
            }
            case OP_BIN_SHL_K: slots[d] = BigInt.asIntN(64, slots[a0] << big[p >> 2]); continue;
            case OP_BIN_SHR_K: slots[d] = BigInt.asIntN(64, slots[a0] >> big[p >> 2]); continue;
            case OP_BIN_USHR_K: slots[d] = BigInt.asIntN(64, BigInt.asUintN(64, slots[a0]) >> big[p >> 2]); continue;

            case OP_FIELD_LEN: {
              const va = slots[a0];
              const k = va.k;
              let nlen;
              if (k === "bytes") nlen = va.data.length;
              else if (k === "list") nlen = va.items.length;
              else if (k === "map" || k === "set") nlen = va.ordered === null ? (va._base === null ? va.prim.size : va._size) : va.ordered.size;
              else {
                slots[d] = field(sites[p >> 2].at, va, "len");
                continue;
              }
              slots[d] = nlen < 256 ? BYTE_BIG[nlen] : BigInt(nlen);
              continue;
            }
            case OP_FIELD_GET: {
              const va = slots[a0];
              if (a1 >= 0 && va.schema === vschema[p >> 2]) {
                slots[d] = va.vals[a1];
                continue;
              }
              const site = sites[p >> 2];
              const v = (va.k === "class" || va.k === "record") ? va : contents(va);
              if (v.k === "class" || v.k === "record") {
                const idx = v.schema.indexMap.get(site.imm);
                if (va === v) { code[p + 3] = idx; vschema[p >> 2] = v.schema; }
                slots[d] = v.vals[idx];
              } else {
                slots[d] = fieldOther(site.at, v, site.imm);
              }
              continue;
            }
            case OP_FIELD_SET: {
              const site = sites[p >> 2];
              const va = slots[a0], vb = slots[a1];
              if (va.k === "class") {
                let idx = site.icIdx;
                if (site.icSchema !== va.schema) {
                  idx = va.schema.indexMap.get(site.imm);
                  site.icSchema = va.schema;
                  site.icIdx = idx;
                }
                va.vals[idx] = vb;
              } else {
                const rec = contents(va);
                const idx = rec.schema.indexMap.get(site.imm);
                const vals = rec.vals.slice();
                vals[idx] = vb;
                va.value = { k: rec.k, owner: rec.owner, schema: rec.schema, vals };
              }
              slots[d] = unit;
              continue;
            }
            case OP_COLL_BYTE_AT: {
              const va = slots[a0], vb = slots[a1];
              const v = va.k === "bytes" ? va : contents(va);
              const len = v.k === "byte_builder" ? v.used : v.data.length;
              if (vb < 0n || vb >= len) throw new Panic("index out of bounds", sites[p >> 2].at);
              slots[d] = BYTE_BIG[v.data[Number(vb)]];
              continue;
            }
            case OP_COLL_GET_LIST: {
              const va = slots[a0], vb = slots[a1];
              const v = va.k === "list" ? va : contents(va);
              if (v.k === "list") {
                slots[d] = vb >= 0n && vb < v.items.length ? some(v.items[Number(vb)]) : none;
              } else {
                cur.pc = pc;
                rt.vmSp = sp + 1;
                slots[d] = execSlowSyncOp(rt, op, sites[p >> 2], slots, a0, a1, 0n, depth);
              }
              continue;
            }
            case OP_COLL_INSERT_PRIM: {
              const va = slots[a0], vb = slots[a1];
              if (isPrimKey(vb)) {
                const site = sites[p >> 2];
                slots[d] = tablePrimInsertDirect(va, vb, site.argc > 2 ? slots[site.a2] : undefined, site.discard);
              } else {
                cur.pc = pc;
                rt.vmSp = sp + 1;
                slots[d] = execSlowSyncOp(rt, op, sites[p >> 2], slots, a0, a1, 0n, depth);
              }
              continue;
            }
            case OP_COLL_PUSH: {
              const va = slots[a0];
              (va.k === "builder" || va.k === "mutable" ? va.value : va).items.push(slots[a1]);
              if (va.k === "mutable") ++va.version;
              slots[d] = unit;
              continue;
            }
            case OP_COLL_PUSH_BYTE: {
              const va = slots[a0], vb = slots[a1];
              const v = va.k === "builder" ? va.value : contents(va);
              if (vb < 0n || vb > 255n) throw new Panic("byte out of range", sites[p >> 2].at);
              const used = v.used;
              if (used >= v.data.length) growByteBuilder(v, used + 1);
              v.data[used] = Number(vb);
              v.used = used + 1;
              slots[d] = unit;
              continue;
            }
            case OP_COLL_PUSH_BYTE_K: {
              const va = slots[a0];
              const v = va.k === "builder" ? va.value : contents(va);
              const used = v.used;
              if (used >= v.data.length) growByteBuilder(v, used + 1);
              v.data[used] = a1;
              v.used = used + 1;
              slots[d] = unit;
              continue;
            }
            case OP_STR_PUSH: {
              const va = slots[a0];
              pushStringFast(va.k === "builder" ? va.value : contents(va), slots[a1]);
              slots[d] = unit;
              continue;
            }
            case OP_COLL_POP: slots[d] = popList(slots[a0], sites[p >> 2].discard); continue;
            case OP_STR_BYTE_VIEW: slots[d] = stringByteView(slots[a0]); continue;
            case OP_BYTE_VIEW_LEN: slots[d] = BigInt(slots[a0].length); continue;
            case OP_BYTE_VIEW_AT: slots[d] = byteViewAt(slots[a0], slots[a1], sites[p >> 2].at); continue;
            case OP_STR_RUNE_LEN: slots[d] = BigInt(countRunes(slots[a0])); continue;

            case OP_CALL_DIRECT_VM: {
              const ci = vcall[p >> 2];
              const nextDepth = depth + 1;
              if (nextDepth > maxDepth) throw new Panic("stack overflow", ci.at);
              const callee = ci.callee;
              const n = ci.argc;
              if (!suppressJit && nextDepth < 128) {
                let cj = callee._jit;
                if (cj === undefined) {
                  if (!callee.vmCode) rt.ensureVmOps(callee);
                  if ((callee._jitCalls = (callee._jitCalls || 0) + 1) >= (callee.hasLoop ? 1 : 32)) {
                    cj = rt.compileSyncVmFn(callee);
                  }
                }
                if (cj) {
                  const nsp = sp + 1, sv = rt.vmSp;
                  cur.pc = pc;
                  rt.vmSp = nsp + 1;
                  try {
                    if (n === 0) slots[d] = cj(rt, nextDepth, nsp);
                    else if (n === 1) slots[d] = cj(rt, nextDepth, nsp, slots[a0]);
                    else if (n === 2) slots[d] = cj(rt, nextDepth, nsp, slots[a0], slots[a1]);
                    else if (n === 3) slots[d] = cj(rt, nextDepth, nsp, slots[a0], slots[a1], slots[ci.a2]);
                    else {
                      const sargs = ci.args, ca = new Array(n);
                      for (let i = 0; i < n; i++) ca[i] = slots[sargs[i]];
                      slots[d] = cj(rt, nextDepth, nsp, ...ca);
                    }
                  } finally { rt.vmSp = sv; }
                  continue;
                }
              }
              cur.pc = pc;
              sp++;
              if (sp > maxSp) maxSp = sp;
              depth = nextDepth;
              rt.vmSp = sp + 1;
              let nextFrame = vmStack[sp];
              const needSlots = callee.slotCount;
              if (!nextFrame) {
                nextFrame = { fn: null, slots: makePacked(Math.max(needSlots, 32), undefined), pc: 0, guards: null, retDst: 0 };
                vmStack[sp] = nextFrame;
              } else if (!nextFrame.slots || nextFrame.slots.length < needSlots) {
                nextFrame.slots = makePacked(Math.max(needSlots, 32), undefined);
              }
              const cslots = nextFrame.slots;
              if (n === 1) { cslots[ci.p0] = slots[a0]; }
              else if (n === 2) { cslots[ci.p0] = slots[a0]; cslots[ci.p1] = slots[a1]; }
              else if (n === 3) { cslots[ci.p0] = slots[a0]; cslots[ci.p1] = slots[a1]; cslots[ci.p2] = slots[ci.a2]; }
              else if (n > 0) {
                const cp = ci.cparams, sargs = ci.args;
                for (let i = 0; i < n; i++) cslots[cp[i]] = slots[sargs[i]];
              }
              code = callee.vmCode || rt.ensureVmOps(callee);
              aux = callee.vmAux;
              big = callee.vmBig;
              vcall = callee.vmCall;
              vschema = callee.vmSchema;
              sites = callee.vmSites;
              edges = callee.edges;
              nextFrame.fn = callee;
              nextFrame.pc = callee.vmEntry;
              nextFrame.guards = null;
              nextFrame.retDst = d;
              cur = nextFrame;
              fn = callee;
              slots = cslots;
              pc = callee.vmEntry;
              continue;
            }
            case OP_CALL_DIRECT_FAST: {
              const site = sites[p >> 2];
              const nextDepth = depth + 1;
              if (nextDepth > maxDepth) throw new Panic("stack overflow", site.at);
              const callee = site.aux;
              const fe = callee.fastExec;
              if (maxDepth > 260 && nextDepth < 256) {
                const fastRes = fe.isFastJ1J
                  ? rt.callFastJ1J(fe, slots[a0], nextDepth)
                  : fe.isFastJ2J
                    ? rt.callFastJ2J(fe, slots[a0], slots[a1], nextDepth)
                    : fe.isFastC1YJ
                      ? rt.callFastC1YJ(fe, slots[a0], nextDepth)
                      : rt.tryCallFastFromSlots(fe, slots, site.args, 0, site.argc, nextDepth);
                if (fastRes !== FAST_DEOPT_SENTINEL) {
                  slots[d] = fastRes;
                  continue;
                }
                if (fe.isFastC1YJ) {
                  const fastRes2 = rt.tryCallFastFromSlots(fe, slots, site.args, 0, site.argc, nextDepth);
                  if (fastRes2 !== FAST_DEOPT_SENTINEL) {
                    slots[d] = fastRes2;
                    continue;
                  }
                }
              }
              if (!callee.termsDecoded) decodeFnTerms(rt.stepDecoder, callee);
              if (callee.terms && !callee.canSuspend) {
                cur.pc = pc;
                sp++;
                if (sp > maxSp) maxSp = sp;
                depth = nextDepth;
                rt.vmSp = sp + 1;
                code = callee.vmCode || rt.ensureVmOps(callee);
                let nextFrame = vmStack[sp];
                const needSlots = callee.slotCount;
                if (!nextFrame) {
                  nextFrame = { fn: null, slots: makePacked(Math.max(needSlots, 32), undefined), pc: 0, guards: null, retDst: 0 };
                  vmStack[sp] = nextFrame;
                } else if (!nextFrame.slots || nextFrame.slots.length < needSlots) {
                  nextFrame.slots = makePacked(Math.max(needSlots, 32), undefined);
                }
                const cslots = nextFrame.slots, cp = callee.params, sargs = site.args, n = site.argc;
                for (let i = 0; i < n; i++) cslots[cp[i]] = slots[sargs[i]];
                aux = callee.vmAux;
                big = callee.vmBig;
                vcall = callee.vmCall;
                vschema = callee.vmSchema;
                sites = callee.vmSites;
                edges = callee.edges;
                nextFrame.fn = callee;
                nextFrame.pc = callee.vmEntry;
                nextFrame.guards = null;
                nextFrame.retDst = d;
                cur = nextFrame;
                fn = callee;
                slots = cslots;
                pc = callee.vmEntry;
                continue;
              }
              cur.pc = pc;
              rt.vmSp = sp + 1;
              const sargs = site.args, n = site.argc, cargs = new Array(n);
              for (let i = 0; i < n; i++) cargs[i] = slots[sargs[i]];
              slots[d] = rt.callSync(null, null, nextDepth, site.at, callee, cargs, n);
              continue;
            }
            case OP_CALL_INDIRECT: {
              const site = sites[p >> 2];
              const va = slots[a0];
              let callee = va._fn;
              if (callee === undefined) {
                callee = rt.functions.get(va.name);
                if (!callee) diagnostic("E_RUNTIME", "unknown function " + va.name, "call", site.at);
                va._fn = callee;
              }
              const nextDepth = depth + 1;
              if (nextDepth > maxDepth) throw new Panic("stack overflow", site.at);
              const caps = va.captures, capLen = caps.length, restLen = site.argc - 1, total = capLen + restLen;
              if (total !== callee.params.length) diagnostic("E_RUNTIME", "wrong number of arguments for " + va.name, "call", site.at);
              if (callee.fastExec && maxDepth > 260 && nextDepth < 256) {
                const fastRes = rt.tryCallFastWithPrefix(callee.fastExec, caps, slots, site.args, 1, restLen, nextDepth);
                if (fastRes !== FAST_DEOPT_SENTINEL) { slots[d] = fastRes; continue; }
              }
              if (!suppressJit && nextDepth < 128 && !callee.canSuspend) {
                let cj = callee._jit;
                if (cj === undefined) {
                  if (!callee.vmCode) rt.ensureVmOps(callee);
                  if ((callee._jitCalls = (callee._jitCalls || 0) + 1) >= (callee.hasLoop ? 1 : 32)) {
                    cj = rt.compileSyncVmFn(callee);
                  }
                }
                if (cj) {
                  const nsp = sp + 1, sv = rt.vmSp, sargs = site.args;
                  cur.pc = pc;
                  rt.vmSp = nsp + 1;
                  try {
                    if (capLen === 0 && restLen === 0) slots[d] = cj(rt, nextDepth, nsp);
                    else if (capLen === 0 && restLen === 1) slots[d] = cj(rt, nextDepth, nsp, slots[sargs[1]]);
                    else if (capLen === 1 && restLen === 1) slots[d] = cj(rt, nextDepth, nsp, caps[0], slots[sargs[1]]);
                    else {
                      const ca = new Array(total);
                      for (let i = 0; i < capLen; i++) ca[i] = caps[i];
                      for (let i = 0; i < restLen; i++) ca[capLen + i] = slots[sargs[1 + i]];
                      slots[d] = cj(rt, nextDepth, nsp, ...ca);
                    }
                  } finally { rt.vmSp = sv; }
                  continue;
                }
              }
              if (!callee.termsDecoded) decodeFnTerms(rt.stepDecoder, callee);
              if (callee.terms && !callee.canSuspend) {
                cur.pc = pc;
                sp++;
                if (sp > maxSp) maxSp = sp;
                depth = nextDepth;
                rt.vmSp = sp + 1;
                let nextFrame = vmStack[sp];
                const needSlots = callee.slotCount;
                if (!nextFrame) {
                  nextFrame = { fn: null, slots: makePacked(Math.max(needSlots, 32), undefined), pc: 0, guards: null, retDst: 0 };
                  vmStack[sp] = nextFrame;
                } else if (!nextFrame.slots || nextFrame.slots.length < needSlots) {
                  nextFrame.slots = makePacked(Math.max(needSlots, 32), undefined);
                }
                const cslots = nextFrame.slots, cp = callee.params, sargs = site.args;
                for (let i = 0; i < capLen; i++) cslots[cp[i]] = caps[i];
                for (let i = 0; i < restLen; i++) cslots[cp[capLen + i]] = slots[sargs[1 + i]];
                code = callee.vmCode || rt.ensureVmOps(callee);
                aux = callee.vmAux;
                big = callee.vmBig;
                vcall = callee.vmCall;
                vschema = callee.vmSchema;
                sites = callee.vmSites;
                edges = callee.edges;
                nextFrame.fn = callee;
                nextFrame.pc = callee.vmEntry;
                nextFrame.guards = null;
                nextFrame.retDst = d;
                cur = nextFrame;
                fn = callee;
                slots = cslots;
                pc = callee.vmEntry;
                continue;
              }
              cur.pc = pc;
              rt.vmSp = sp + 1;
              const cargs = new Array(total), sargs = site.args;
              for (let i = 0; i < capLen; i++) cargs[i] = caps[i];
              for (let i = 0; i < restLen; i++) cargs[capLen + i] = slots[sargs[1 + i]];
              slots[d] = rt.callSync(null, null, nextDepth, site.at, callee, cargs, total);
              continue;
            }
            case OP_RECOVER_ENTER:
              if (!cur.guards) cur.guards = [];
              cur.guards.push(sites[p >> 2].imm);
              slots[d] = unit;
              continue;
            case OP_RECOVER_EXIT:
              cur.guards.pop();
              slots[d] = unit;
              continue;
            case OP_DEFER_PUSH:
              if (!cur.guards) cur.guards = [];
              cur.guards.push({ cleanup: slots[a0] });
              slots[d] = unit;
              continue;
            case OP_DEFER_RUN: {
              const cb = cur.guards.pop().cleanup;
              let cf = cb._fn;
              if (cf === undefined) cf = cb._fn = rt.functions.get(cb.name);
              if (!cf || cf.canSuspend) throw new Error("unexpected suspending defer in runSyncVM");
              rt.scheduler.noImplicitYield++;
              const sv = rt.vmSp;
              cur.pc = pc;
              rt.vmSp = sp + 1;
              try {
                rt.callSync(null, null, depth, sites[p >> 2].at, cf, cb.captures, cb.captures.length);
              } finally {
                rt.vmSp = sv;
                rt.scheduler.noImplicitYield--;
              }
              slots[d] = unit;
              continue;
            }
            case OP_ATOMIC_NEW: slots[d] = { k: "atomic", value: slots[a0] }; continue;
            case OP_ATOMIC_LOAD: slots[d] = slots[a0].value; continue;
            case OP_ATOMIC_STORE: slots[a0].value = slots[a1]; slots[d] = unit; continue;
            case OP_ATOMIC_FETCH_ADD: {
              const va = slots[a0], old = va.value, r = old + slots[a1];
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              va.value = r;
              slots[d] = old;
              continue;
            }
            case OP_ATOMIC_CAS: {
              const va = slots[a0], old = va.value;
              if (old !== slots[a1]) slots[d] = err(old);
              else { va.value = slots[sites[p >> 2].a2]; slots[d] = ok(old); }
              continue;
            }
            default:
              cur.pc = pc;
              rt.vmSp = sp + 1;
              slots[d] = execSlowSyncOp(rt, op, sites[p >> 2], slots, a0, a1, big[p >> 2], depth);
              continue;
          }
        }
      } catch (err) {
        if (!(err instanceof Panic)) throw err;
        let fail = err;
        while (sp >= spBase) {
          const f = vmStack[sp];
          while (f.guards && f.guards.length > 0) {
            const g = f.guards.pop();
            if (!Array.isArray(g)) {
              const cb = g.cleanup;
              let cf = cb._fn;
              if (cf === undefined) cf = cb._fn = rt.functions.get(cb.name);
              if (!cf || cf.canSuspend) throw new Error("unexpected suspending defer in runSyncVM");
              rt.scheduler.noImplicitYield++;
              const sv = rt.vmSp;
              rt.vmSp = sp + 1;
              try {
                rt.callSync(null, null, depth, fail.at, cf, cb.captures, cb.captures.length);
              } catch (ce) {
                if (!(ce instanceof Panic)) throw ce;
                fail = new Panic(fail.message, fail.at, fail.suppressed.concat([[ce.message, ce.at]], ce.suppressed));
              } finally {
                rt.vmSp = sv;
                rt.scheduler.noImplicitYield--;
              }
              continue;
            }
            cur = f;
            fn = f.fn;
            code = fn.vmCode;
            aux = fn.vmAux;
            big = fn.vmBig;
            vcall = fn.vmCall;
            vschema = fn.vmSchema;
            sites = fn.vmSites;
            edges = fn.edges;
            slots = f.slots;
            slots[g[1]] = fail;
            pc = g[0] * 4;
            f.pc = pc;
            rt.vmSp = sp + 1;
            continue outer;
          }
          f.guards = null;
          sp--;
          depth--;
        }
        throw fail;
      }
    }
  } finally {
    for (let i = spBase; i <= maxSp && i < vmStack.length; i++) {
      const f = vmStack[i];
      if (f) {
        if (f.slots) f.slots.fill(undefined);
        f.guards = null;
      }
    }
    rt.vmSp = spBase;
  }
}

export function execSyncOp(rt, frame, site, scratch) {
  const slots = frame.slots;
  const sargs = site.args;
  const n = sargs.length;
  const a = n > 0 ? slots[scratch[0]] : undefined;
  const b = n > 1 ? slots[scratch[1]] : undefined;
  const c = n > 2 ? slots[scratch[2]] : undefined;
  const at = site.at;
  switch (site.opId) {
    case OP_LIT: return site.aux;
    case OP_CONST_GET: {
      const name = site.imm;
      if (rt.constants.has(name)) return rt.constants.get(name);
      return NEED_GEN;
    }
    case OP_UNARY: {
      const imm = site.imm;
      if (imm === "!") return !a;
      if (imm === "~") return ~a;
      if (imm === "-") return typeof a === "number" ? -a : intResult(at, null, -a);
      return invalid(imm);
    }
    case OP_BIN_INT_ADD:
      if (typeof a === "bigint") {
        const r = a + b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a + b;
    case OP_BIN_INT_SUB:
      if (typeof a === "bigint") {
        const r = a - b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a - b;
    case OP_BIN_INT_MUL:
      if (typeof a === "bigint") {
        const r = a * b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a * b;
    case OP_BIN_DIV:
      if (typeof a === "bigint") {
        if (b === 0n) throw new Panic("division by zero", at);
        const r = a / b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a / b;
    case OP_BIN_REM:
      if (typeof a === "bigint") {
        if (b === 0n) throw new Panic("division by zero", at);
        const r = a % b;
        if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
        return r;
      }
      return a % b;
    case OP_BIN_BIT_AND: return a & b;
    case OP_BIN_BIT_OR: return a | b;
    case OP_BIN_BIT_XOR: return a ^ b;
    case OP_BIN_SHL:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, a << b);
    case OP_BIN_SHR:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, a >> b);
    case OP_BIN_USHR:
      if (b < 0n || b > 63n) throw new Panic("shift count out of range", at);
      return BigInt.asIntN(64, BigInt.asUintN(64, a) >> b);
    case OP_BIN_SHL_K: return BigInt.asIntN(64, a << bigVal);
    case OP_BIN_SHR_K: return BigInt.asIntN(64, a >> bigVal);
    case OP_BIN_USHR_K: return BigInt.asIntN(64, BigInt.asUintN(64, a) >> bigVal);
    case OP_BIN_LT:
      if (typeof a === "bigint" || typeof a === "number") return a < b;
      return binary(at, "<", a, b);
    case OP_BIN_LE:
      if (typeof a === "bigint" || typeof a === "number") return a <= b;
      return binary(at, "<=", a, b);
    case OP_BIN_GT:
      if (typeof a === "bigint" || typeof a === "number") return a > b;
      return binary(at, ">", a, b);
    case OP_BIN_GE:
      if (typeof a === "bigint" || typeof a === "number") return a >= b;
      return binary(at, ">=", a, b);
    case OP_BIN_EQ: {
      const eq = equalSync(a, b);
      return eq === null ? NEED_GEN : eq;
    }
    case OP_BIN_NE: {
      const eq = equalSync(a, b);
      return eq === null ? NEED_GEN : !eq;
    }
    case OP_BIN_OTHER: return binary(at, site.imm, a, b);
    case OP_INT_WRAP_ADD: return BigInt.asIntN(64, a + b);
    case OP_INT_WRAP_SUB: return BigInt.asIntN(64, a - b);
    case OP_INT_WRAP_MUL: return BigInt.asIntN(64, a * b);
    case OP_INT_WRAP_SHL: return BigInt.asIntN(64, a << (b & 63n));
    case OP_INT_WRAP_SHR: return BigInt.asIntN(64, a >> (b & 63n));
    case OP_INT_WRAP_USHR: return BigInt.asIntN(64, BigInt.asUintN(64, a) >> (b & 63n));
    case OP_INT_TO_FLOAT: return Number(a);
    case OP_INT_TO_INT:
      if (!(a >= -(2 ** 63) && a < 2 ** 63)) throw new Panic("float to int out of range", at);
      return BigInt(Math.trunc(a));
    case OP_INT_TO_BITS: return floatBits64(a);
    case OP_INT_OTHER: return numberMember(at, site.imm, a, b);
    case OP_TUPLE_GET: return a.items[site.imm];
    case OP_PAYLOAD_0: if (a._wLayout !== null) materializeWasmVariant(a); return a.a0;
    case OP_PAYLOAD_1: if (a._wLayout !== null) materializeWasmVariant(a); return a.a1;
    case OP_PAYLOAD_2: if (a._wLayout !== null) materializeWasmVariant(a); return a.a2;
    case OP_PAYLOAD: return variantItem(a, site.imm);
    case OP_FIELD_LEN: return field(at, a, "len");
    case OP_STR_PUSH: pushStringFast(contents(a), b); return unit;
    case OP_STR_BYTES: return stringToBytesFast(a);
    case OP_STR_TO_STRING: return bytesToStringFast(contents(a).data);
    case OP_STR_RUNE_LEN: return BigInt(countRunes(a));
    case OP_IO_OP: {
      const args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return rt.execIoOp(frame.budget, at, site.imm, args);
    }
    case OP_CONSTRUCT: {
      const schema = site.aux;
      const nFields = schema.fields.length;
      const vals = new Array(nFields);
      for (let i = 0; i < nFields; i++) {
        vals[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      }
      return { k: schema.kind, owner: schema.name, schema, vals };
    }
    case OP_FIELD_GET: return field(at, a, site.imm);
    case OP_FIELD_SET:
      if (a.k === "class") a.vals[a.schema.indexMap.get(site.imm)] = b;
      else {
        const record = contents(a);
        const vals = record.vals.slice();
        vals[record.schema.indexMap.get(site.imm)] = b;
        a.value = { k: record.k, owner: record.owner, schema: record.schema, vals };
      }
      return unit;
    case OP_COPY: {
      const vals = a.vals.slice();
      const keys = site.imm;
      const idxMap = a.schema.indexMap;
      for (let i = 0; i < keys.length; i++) {
        const idx = i + 1;
        vals[idxMap.get(keys[i])] = slots[idx < 8 ? scratch[idx] : sargs[idx]];
      }
      return { k: a.k, owner: a.owner, schema: a.schema, vals };
    }
    case OP_VARIANT_1: return new Variant(site.vOwner, site.vTag, 1, a, undefined, undefined, null);
    case OP_VARIANT_2: return new Variant(site.vOwner, site.vTag, 2, a, b, undefined, null);
    case OP_VARIANT_3: return new Variant(site.vOwner, site.vTag, 3, a, b, c, null);
    case OP_VARIANT: {
      const rest = new Array(n - 3);
      for (let i = 3; i < n; i++) rest[i - 3] = slots[i < 8 ? scratch[i] : sargs[i]];
      return new Variant(site.vOwner, site.vTag, n, a, b, c, rest);
    }
    case OP_TAG_IS: return a.tag === site.imm;
    case OP_TUPLE_MAKE: {
      const items = new Array(n);
      for (let i = 0; i < n; i++) items[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return tuple(items);
    }
    case OP_LIST_MAKE: {
      const items = new Array(n);
      for (let i = 0; i < n; i++) items[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return list(items);
    }
    case OP_INDEX: {
      const v = contents(a);
      if (typeof b === "bigint") {
        if (v.k === "list") {
          const len = v.items.length;
          if (b < 0n || b >= len) throw new Panic("index out of bounds", at);
          return v.items[Number(b)];
        }
        const len = v.data.length;
        if (b < 0n || b >= len) throw new Panic("index out of bounds", at);
        return BigInt(v.data[Number(b)]);
      }
      if (b.k === "range") return slice(at, v, b, false);
      const i = index(at, length(v), b);
      return v.k === "list" ? v.items[i] : BigInt(v.data[i]);
    }
    case OP_COLL_NEW: return newCollection(site.ty);
    case OP_COLL_PUSH: {
      const v = contents(a);
      v.items.push(b);
      if (a.k === "mutable") ++a.version;
      return unit;
    }
    case OP_COLL_POP: return popList(a, site.discard);
    case OP_COLL_SET: {
      const v = contents(a);
      const len = v.items.length;
      if (b < 0n || b >= len) throw new Panic("index out of bounds", at);
      v.items[Number(b)] = c;
      if (a.k === "mutable") ++a.version;
      return unit;
    }
    case OP_COLL_GET_LIST: {
      const v = contents(a);
      if (v.k === "list") {
        return b >= 0n && b < v.items.length ? some(v.items[Number(b)]) : none;
      }
      return NEED_GEN;
    }
    case OP_COLL_SYNC: {
      const op = site.imm;
      if (op === "entries" || op === "snapshot" || op === "join") {
        return collectionMemberSync(at, null, op, a, b, c);
      }
      if ((op === "insert" || op === "contains" || op === "remove") && isPrimKey(b)) {
        const v = op === "contains" ? contents(a) : writableTable(a);
        const [r, changed] = tablePrimOp(v, op, b, c);
        if (changed && a.k === "mutable") ++a.version;
        return r;
      }
      if (op !== "insert" && op !== "contains" && op !== "remove" && op !== "get" && op !== "map" && op !== "for_each") {
        return stringOp(at, op, a, b, c);
      }
      return NEED_GEN;
    }
    case OP_COLL_BYTE_AT: {
      const v = contents(a);
      const len = v.k === "byte_builder" ? v.used : v.data.length;
      if (b < 0n || b >= len) throw new Panic("index out of bounds", at);
      return BigInt(v.data[Number(b)]);
    }
    case OP_COLL_LEN: return BigInt(length(contents(a)));
    case OP_COLL_PUSH_BYTE: {
      const v = contents(a);
      const bv = asByte(at, b);
      const used = v.used;
      if (used >= v.data.length) growByteBuilder(v, used + 1);
      v.data[used] = bv;
      v.used = used + 1;
      return unit;
    }
    case OP_COLL_SET_BYTE: {
      const v = contents(a);
      const bv = asByte(at, c);
      if (b < 0n || b >= v.used) throw new Panic("index out of bounds", at);
      v.data[Number(b)] = bv;
      return unit;
    }
    case OP_BUILDER_NEW: {
      const target = site.aux;
      return newBuilder(a, target);
    }
    case OP_BUILDER_FREEZE: {
      const value = contents(a);
      a.value = undefined;
      return value.k === "byte_builder" ? freezeByteBuilder(value) : value;
    }
    case OP_SLICE_BORROW: return slice(at, contents(a), b, true);
    case OP_STRING_OP:
      return stringOp(at, site.imm, a, b, c);
    case OP_CELL_NEW: return { k: "cell", value: a };
    case OP_GUARD_GET: return a.mutex.value;
    case OP_GUARD_SET: a.mutex.value = b; return unit;
    case OP_CELL_GET: return a.value;
    case OP_CELL_SET: a.value = b; return unit;
    case OP_CLOSURE_MAKE: {
      const args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return closure(site.imm, args);
    }
    case OP_CALL_DIRECT: {
      const callee = site.aux;
      if (frame.budget || !callee || callee.canSuspend || rt.syncDepth >= 160) return NEED_GEN;
      const args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return rt.callSync(frame.task, frame.budget, frame.depth + 1, at, callee, args, n);
    }
    case OP_EVIDENCE_MAKE: {
      const args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return { k: "evidence", name: site.imm, deps: args };
    }
    case OP_REF_EQ: return a === b;
    case OP_PANIC: throw new Panic(a, at);
    case OP_TRACE: if (!frame.budget) rt.trace.push(a); return unit;
    case OP_RECOVER_ENTER: frame.guards.push({ handler: site.imm }); return unit;
    case OP_RECOVER_EXIT: frame.guards.pop(); return unit;
    case OP_DEFER_PUSH: frame.guards.push({ cleanup: a }); return unit;
    case OP_ATOMIC_NEW: return { k: "atomic", value: a };
    case OP_ATOMIC_LOAD: return a.value;
    case OP_ATOMIC_STORE: a.value = b; return unit;
    case OP_ATOMIC_FETCH_ADD: {
      const old = a.value, r = old + b;
      if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", at);
      a.value = r;
      return old;
    }
    case OP_ATOMIC_CAS: {
      const old = a.value;
      if (old !== b) return err(old);
      a.value = c;
      return ok(old);
    }
    case OP_SIMD_OP: {
      const args = new Array(n);
      for (let i = 0; i < n; i++) args[i] = slots[i < 8 ? scratch[i] : sargs[i]];
      return simdOp(at, site.imm, args);
    }
    default: return NEED_GEN;
  }
}

export {
  ensureJitSlots, initSyncJitEnv, applyEdge, prepareStepDecoder, decodeFnTerms,
};
