// Keel WebAssembly host Layer B fast linear-memory WASM execution and parallel worker dispatch.
import {
  FAST_DEOPT_SENTINEL, utf8Encoder, makeRune, makePacked, unit, list, Panic,
} from "./abi.mjs";
import {
  wrapWasmEnum, materializeWasmVariantDeep, parseFastEnumSpec,
  none, some, contents, appendBytes, decodeWasmUtf8, collectionMember, reduce,
} from "./values_collections.mjs";
import { parkIo } from "./scheduler_async.mjs";

export function parseFastMetadata(rt, fn, metadata, exports, tableLen) {
  let fastExec = null;
  if (fn.fast != null) {
    if (!Array.isArray(fn.fast) || fn.fast.length !== 4) throw new Error("invalid Keel WASM metadata");
    const [ftIdx, fParams, fRet, fMut] = fn.fast;
    const fnCount = metadata.functions.length;
    const isRetEnum = typeof fRet === "string" && fRet.startsWith("E|");
    if (!Number.isInteger(ftIdx) || ftIdx < fnCount || ftIdx >= tableLen ||
        !Array.isArray(fParams) || fParams.length !== fn.params.length ||
        (!isRetEnum && fRet !== "J" && fRet !== "D" && fRet !== "B" && fRet !== "R" && fRet !== "U" && fRet !== "S") ||
        typeof fMut !== "boolean") {
      throw new Error("invalid Keel WASM fast metadata");
    }
    const getEnumLayout = spec => {
      let el = rt.fastEnumLayouts.get(spec);
      if (!el) {
        el = parseFastEnumSpec(spec, rt.schemas, rt.schemaTypes);
        rt.fastEnumLayouts.set(spec, el);
      }
      return el;
    };
    const retEnum = isRetEnum ? getEnumLayout(fRet) : null;
    const fFunc = exports.__keel_table.get(ftIdx);
    if (typeof fFunc !== "function") throw new Error("invalid Keel WASM fast table entry");
    let wasmArity = 3; // trailing (depth, arena_ptr, arena_end)
    const parsedParams = fParams.map(sp => {
      if (sp === "J") { wasmArity += 1; return { k: 0 }; }
      if (sp === "D") { wasmArity += 1; return { k: 1 }; }
      if (sp === "B") { wasmArity += 1; return { k: 2 }; }
      if (sp === "R") { wasmArity += 1; return { k: 3 }; }
      if (sp === "U") { wasmArity += 1; return { k: 4 }; }
      if (sp === "Y") { wasmArity += 2; return { k: 5 }; }
      if (sp === "LI") { wasmArity += 2; return { k: 6 }; }
      if (sp === "LF") { wasmArity += 2; return { k: 7 }; }
      if (typeof sp === "string" && sp.startsWith("LC|")) {
        const parts = sp.split("|");
        if (parts.length !== 3 || parts[1].length === 0 || parts[2].length === 0) {
          throw new Error("invalid Keel WASM LC spec");
        }
        const sc = rt.schemas.get(parts[1]);
        const fspec = parts[2];
        if (!sc || sc.kind !== "class" || sc.fields.length !== fspec.length) {
          throw new Error("invalid Keel WASM LC schema");
        }
        const st = rt.schemaTypes.get(parts[1]);
        if (rt.hasSchemaTypes) {
          if (!st || st.kind !== "class" || st.entries.length !== fspec.length) {
            throw new Error("Keel WASM LC schema type mismatch");
          }
        }
        const isF64 = new Array(fspec.length);
        let allF64 = true;
        for (let fi = 0; fi < fspec.length; fi++) {
          const ch = fspec[fi];
          if (ch !== "D" && ch !== "J") throw new Error("invalid Keel WASM LC field code");
          if (st && st.entries[fi] !== ch) throw new Error("Keel WASM LC field type mismatch");
          isF64[fi] = ch === "D";
          if (!isF64[fi]) allF64 = false;
        }
        wasmArity += 2;
        return { k: 8, owner: parts[1], fields: sc.fields, isF64, allF64 };
      }
      if (typeof sp === "string" && sp.startsWith("E|")) {
        wasmArity += 1;
        return { k: 9, enumLayout: getEnumLayout(sp) };
      }
      if (typeof sp === "string" && sp.startsWith("C|")) {
        const parts = sp.split("|");
        if (parts.length !== 3 || parts[1].length === 0 || parts[2].length === 0) {
          throw new Error("invalid Keel WASM C spec");
        }
        const sc = rt.schemas.get(parts[1]);
        const fspec = parts[2];
        if (!sc || sc.kind !== "class" || sc.fields.length !== fspec.length) {
          throw new Error("invalid Keel WASM C schema");
        }
        const st = rt.schemaTypes.get(parts[1]);
        if (!st || st.kind !== "class" || st.entries.length !== fspec.length) {
          throw new Error("missing or invalid trusted Keel WASM C schema types");
        }
        const codes = new Int32Array(fspec.length);
        for (let fi = 0; fi < fspec.length; fi++) {
          const ch = fspec[fi];
          if (st.entries[fi] !== ch) throw new Error("Keel WASM C field type mismatch");
          if (ch === "J") codes[fi] = 0;
          else if (ch === "D") codes[fi] = 1;
          else if (ch === "B") codes[fi] = 2;
          else if (ch === "Y") codes[fi] = 3;
          else throw new Error("invalid Keel WASM C field code: " + ch);
        }
        wasmArity += 1;
        return { k: 10, owner: parts[1], codes };
      }
      if (sp === "SB") {
        wasmArity += 1;
        return { k: 11 };
      }
      if (sp === "S") {
        wasmArity += 2;
        return { k: 12 };
      }
      if (sp === "MLI" || sp === "MLF") {
        wasmArity += 1;
        return { k: sp === "MLF" ? 14 : 13, isF64: sp === "MLF" };
      }
      throw new Error("invalid Keel WASM fast param spec: " + sp);
    });
    if (fFunc.length !== wasmArity) throw new Error("invalid Keel WASM fast table arity");
    const isFastYJ = parsedParams.length === 1 && parsedParams[0].k === 5 &&
      fRet === "J" && fFunc.length === 5;
    const isFastYJJ = parsedParams.length === 2 && parsedParams[0].k === 5 &&
      parsedParams[1].k === 0 && fRet === "J" && fFunc.length === 6;
    const isFastYJJJ = parsedParams.length === 3 && parsedParams[0].k === 5 &&
      parsedParams[1].k === 0 && parsedParams[2].k === 0 && fRet === "J" && fFunc.length === 7;
    const isFastYJJJJ = parsedParams.length === 4 && parsedParams[0].k === 5 &&
      parsedParams[1].k === 0 && parsedParams[2].k === 0 && parsedParams[3].k === 0 && fRet === "J" && fFunc.length === 8;
    const isFastC1YJ = parsedParams.length === 1 && parsedParams[0].k === 10 &&
      parsedParams[0].codes.length === 2 && parsedParams[0].codes[0] === 3 && parsedParams[0].codes[1] === 0 &&
      retEnum === null && (fRet === "U" || fRet === "J" || fRet === "S");
    const isFastJ1J = parsedParams.length === 1 && parsedParams[0].k === 0 && retEnum === null && fRet === "J";
    const isFastJ2J = parsedParams.length === 2 && parsedParams[0].k === 0 && parsedParams[1].k === 0 &&
      retEnum === null && fRet === "J";
    fastExec = {
      fn: fFunc, tableIdx: ftIdx, params: parsedParams, ret: fRet, retEnum, mutates: fMut, wasmArity,
      isFastC1YJ,
      isFastYJ,
      isFastYJJ,
      isFastYJJJ,
      isFastYJJJJ, c1Owner: isFastC1YJ ? parsedParams[0].owner : null, isFastJ1J, isFastJ2J,
      argBuf: makePacked(wasmArity, 0), wbItems: [], wbPtr: [], wbIsF64: [], wbAllF64: [],
      wbClasses: [], wbClassPtrs: [], wbClassCodes: [],
      wbSbs: [], wbSbPtrs: [], wbSbInitUsed: [],
      wbMls: [], wbMlPtrs: [], wbMlIsF64: [],
    };
  }
  return fastExec;
}

export function refreshFastViews(rt) {
  const buf = rt.memory.buffer;
  rt.fastBuf = buf;
  rt.fastEnd = buf.byteLength;
  rt.fastU8 = new Uint8Array(buf);
  rt.fastI32 = new Int32Array(buf);
  rt.fastI64 = new BigInt64Array(buf);
  rt.fastF64 = new Float64Array(buf);
  rt.scratchBuffer = buf;
  rt.scratch = new Int32Array(buf, 0, 8);
}

export function ensureFastMem(rt, minBytes) {
  if (!rt.fastReady) {
    const targetPages = Math.max(256, Math.ceil((minBytes + 65535) / 65536));
    try {
      rt.memory.grow(targetPages);
      rt.fastEnd = rt.memory.buffer.byteLength;
      rt.fastReady = true;
    } catch {
      return false;
    }
  } else if (rt.fastBase + minBytes > rt.fastEnd) {
    const needPages = Math.ceil((rt.fastBase + minBytes - rt.fastEnd) / 65536) + 64;
    try {
      rt.memory.grow(needPages);
      rt.fastEnd = rt.memory.buffer.byteLength;
    } catch {
      return false;
    }
  }
  if (rt.fastBuf !== rt.memory.buffer) refreshFastViews(rt);
  return true;
}

export function compactFastArena(rt) {
  const handles = rt.liveEnumHandles;
  if (handles.length > 0) {
    for (let i = 0; i < handles.length; i++) {
      const v = handles[i].deref();
      if (v !== undefined && v._wPtr !== 0) materializeWasmVariantDeep(v);
    }
    handles.length = 0;
  }
  const cbs = rt.cachedBytes;
  if (cbs.length > 0) {
    for (let i = 0; i < cbs.length; i++) {
      const b = cbs[i].deref();
      if (b !== undefined) { b._wPtr = 0; b._wRt = null; }
    }
    cbs.length = 0;
  }
  const cmls = rt.cachedMutLists;
  if (cmls.length > 0) {
    for (let i = 0; i < cmls.length; i++) {
      const m = cmls[i].deref();
      if (m !== undefined) {
        if (m._wRt === rt) {
          m._wPtr = 0;
          m._wCap = 0;
          m._wLen = 0;
          m._wVer = -1;
          m._wRt = null;
        }
        if (m._wTracked === rt) m._wTracked = null;
      }
    }
    cmls.length = 0;
  }
  rt.fastBase = rt.fastInitBase;
}

function copyMutListToMem(rt, items, len, ptr, isF64) {
  const off = ptr >> 3;
  if (isF64) {
    const f64 = rt.fastF64;
    for (let j = 0; j < len; j++) {
      const v = items[j];
      if (typeof v !== "number") return false;
      f64[off + j] = v;
    }
  } else {
    const i64 = rt.fastI64;
    for (let j = 0; j < len; j++) {
      const v = items[j];
      if (typeof v !== "bigint") return false;
      i64[off + j] = v;
    }
  }
  return true;
}

function preCacheMutList(rt, a, items, len, isF64) {
  const canReuse = a._wRt === rt && a._wPtr !== 0 && a._wCap >= len;
  const cap = canReuse ? a._wCap : (len >= 16 && len < 20971520 ? len + Math.min(Math.max(16, len >>> 2), 4096) : 0);
  const canAlloc = !canReuse && cap > 0 && typeof WeakRef !== "undefined" &&
    rt.fastBase + cap * 8 + 65536 < 160 * 1024 * 1024;
  if (canReuse || canAlloc) {
    const ptr = canReuse ? a._wPtr : rt.fastBase;
    if (canReuse) a._wVer = -1;
    if (!copyMutListToMem(rt, items, len, ptr, isF64)) return false;
    if (canAlloc) rt.fastBase = ptr + cap * 8;
    a._wRt = rt;
    a._wPtr = ptr;
    a._wCap = cap;
    a._wLen = len;
    a._wVer = a.version;
    a._wIsF64 = isF64;
    if (a._wTracked !== rt) {
      a._wTracked = rt;
      rt.cachedMutLists.push(new WeakRef(a));
    }
  } else if (a._wRt === rt && a._wPtr !== 0) {
    a._wPtr = 0; a._wCap = 0; a._wLen = 0; a._wVer = -1;
  }
  return true;
}

function clearFastWb(rt, fe, wbCount, wbClassCount, wbSbCount, wbMlCount, invalidateMls) {
  for (let wi = 0; wi < wbCount; wi++) fe.wbItems[wi] = null;
  for (let wi = 0; wi < wbClassCount; wi++) fe.wbClasses[wi] = null;
  for (let wi = 0; wi < wbSbCount; wi++) fe.wbSbs[wi] = null;
  for (let wi = 0; wi < wbMlCount; wi++) {
    const ma = fe.wbMls[wi];
    fe.wbMls[wi] = null;
    if (invalidateMls && ma && ma._wRt === rt) {
      ma._wPtr = 0;
      ma._wLen = 0;
      ma._wCap = 0;
      ma._wVer = -1;
    }
  }
}

export function tryCallFast(rt, fe, args, depth) {
  if (rt.fastActive) return FAST_DEOPT_SENTINEL;
  if (fe.isFastJ1J) return callFastJ1J(rt, fe, args[0], depth);
  if (fe.isFastJ2J) return callFastJ2J(rt, fe, args[0], args[1], depth);
  if ((fe.isFastYJJJJ || fe.isFastYJJJ || fe.isFastYJJ || fe.isFastYJ) &&
      rt.fastReady && rt.fastBuf.byteLength !== 0 && rt.fastBase + 65600 <= rt.fastEnd) {
    const b0 = args[0];
    if (b0 && b0.k === "bytes" && b0._wPtr !== 0 && b0._wRt === rt) {
      const i32 = rt.fastI32;
      i32[7] = 0;
      rt.fastActive = true;
      let raw;
      try {
        if (fe.isFastYJJJJ) {
          const a1 = args[1], a2 = args[2], a3 = args[3];
          if (typeof a1 !== "bigint" || typeof a2 !== "bigint" || typeof a3 !== "bigint") return FAST_DEOPT_SENTINEL;
          raw = fe.fn(b0._wPtr, b0.data.length, a1, a2, a3, depth, rt.fastBase, rt.fastEnd);
        } else if (fe.isFastYJJJ) {
          const a1 = args[1], a2 = args[2];
          if (typeof a1 !== "bigint" || typeof a2 !== "bigint") return FAST_DEOPT_SENTINEL;
          raw = fe.fn(b0._wPtr, b0.data.length, a1, a2, depth, rt.fastBase, rt.fastEnd);
        } else if (fe.isFastYJJ) {
          const a1 = args[1];
          if (typeof a1 !== "bigint") return FAST_DEOPT_SENTINEL;
          raw = fe.fn(b0._wPtr, b0.data.length, a1, depth, rt.fastBase, rt.fastEnd);
        } else {
          raw = fe.fn(b0._wPtr, b0.data.length, depth, rt.fastBase, rt.fastEnd);
        }
      } finally {
        rt.fastActive = false;
      }
      if (rt.fastBuf.byteLength === 0) refreshFastViews(rt);
      if (rt.fastI32[7] === 0) return raw;
      rt.fastI32[7] = 0;
      return FAST_DEOPT_SENTINEL;
    }
  }
  // Monomorphic fast path for 1-arg C|Owner|YJ (e.g. skip_ws, parse_int_val, parse_str).
  if (fe.isFastC1YJ && rt.fastReady && rt.fastBuf.byteLength !== 0 && rt.fastBase + 65600 <= rt.fastEnd) {
    const a0 = args[0];
    if (a0 && a0.k === "class" && a0.owner === fe.c1Owner) {
      const vals = a0.vals;
      if (vals.length === 2) {
        const b0 = vals[0];
        const v1 = vals[1];
        if (b0 && b0.k === "bytes" && b0._wPtr !== 0 && b0._wRt === rt && typeof v1 === "bigint") {
          const cur = rt.fastBase;
          const i32 = rt.fastI32;
          const i64 = rt.fastI64;
          const off32 = cur >> 2;
          i32[off32] = b0._wPtr;
          i32[off32 + 1] = b0.data.length;
          i64[(cur + 8) >> 3] = v1;
          i32[7] = 0;
          rt.fastActive = true;
          let raw;
          try {
            raw = fe.fn(cur, depth, cur + 16, rt.fastEnd);
          } finally {
            rt.fastActive = false;
          }
          if (i32[7] === 0) {
            if (fe.mutates) vals[1] = i64[(cur + 8) >> 3];
            if (fe.ret === "U") return unit;
            if (fe.ret === "J") return raw;
            const sLen = i32[4] >>> 0;
            if (sLen === 0) return "";
            const sPtr = raw >>> 0;
            if (sPtr < rt.fastInitBase || sPtr + sLen > rt.fastBuf.byteLength) {
              throw new Error("Keel WASM string return out of memory bounds");
            }
            return decodeWasmUtf8(rt.fastU8, sPtr, sLen);
          }
          i32[7] = 0;
          return FAST_DEOPT_SENTINEL;
        }
      }
    }
  }
  if (rt.fastBase > 180 * 1024 * 1024) compactFastArena(rt);
  const ps = fe.params;
  let extraBytes = 64;
  let needPreCache = false;
  let seenObjs = null;
  let prevLcItems = null;
  let prevClassObj = null;
  for (let i = 0; i < ps.length; i++) {
    const p = ps[i];
    if (p.k === 0) {
      if (typeof args[i] !== "bigint") return FAST_DEOPT_SENTINEL;
    } else if (p.k === 1) {
      if (typeof args[i] !== "number") return FAST_DEOPT_SENTINEL;
    } else if (p.k === 2) {
      if (typeof args[i] !== "boolean") return FAST_DEOPT_SENTINEL;
    } else if (p.k === 3) {
      const a = args[i];
      if (!a || a.k !== "rune") return FAST_DEOPT_SENTINEL;
    } else if (p.k === 5) {
      const a = args[i];
      if (!a || a.k !== "bytes" || !(a.data instanceof Uint8Array)) return FAST_DEOPT_SENTINEL;
      if (a._wPtr === 0 || a._wRt !== rt) {
        extraBytes += ((a.data.length + 7) & ~7);
        if (a.data.length >= 64) needPreCache = true;
      }
    } else if (p.k === 6 || p.k === 7) {
      const a = args[i];
      if (!a || a.k !== "list") return FAST_DEOPT_SENTINEL;
      const items = a.items;
      const wantTy = p.k === 6 ? "bigint" : "number";
      for (let j = 0; j < items.length; j++) {
        if (typeof items[j] !== wantTy) return FAST_DEOPT_SENTINEL;
      }
      extraBytes += items.length * 8;
    } else if (p.k === 8) {
      const a = args[i];
      if (!a || a.k !== "list") return FAST_DEOPT_SENTINEL;
      const items = a.items;
      const isF64 = p.isF64;
      const nf = isF64.length;
      for (let j = 0; j < items.length; j++) {
        const elem = items[j];
        if (!elem || elem.k !== "class" || elem.owner !== p.owner || elem.vals.length !== nf) {
          return FAST_DEOPT_SENTINEL;
        }
        const vals = elem.vals;
        for (let k = 0; k < nf; k++) {
          if (typeof vals[k] !== (isF64[k] ? "number" : "bigint")) return FAST_DEOPT_SENTINEL;
        }
      }
      if (fe.mutates) {
        if (!seenObjs && !prevLcItems && !prevClassObj && items.length <= 16) {
          for (let j = 1; j < items.length; j++) {
            const x = items[j];
            for (let k = 0; k < j; k++) {
              if (items[k] === x) return FAST_DEOPT_SENTINEL;
            }
          }
          prevLcItems = items;
        } else if (items.length > 0) {
          if (!seenObjs) {
            seenObjs = new Set();
            if (prevClassObj) { seenObjs.add(prevClassObj); prevClassObj = null; }
            if (prevLcItems) {
              for (let j = 0; j < prevLcItems.length; j++) seenObjs.add(prevLcItems[j]);
              prevLcItems = null;
            }
          }
          for (let j = 0; j < items.length; j++) {
            if (seenObjs.has(items[j])) return FAST_DEOPT_SENTINEL;
            seenObjs.add(items[j]);
          }
        }
      }
      extraBytes += items.length * nf * 8;
    } else if (p.k === 9) {
      const a = args[i];
      if (!a || a._wPtr === 0 || a._wRt !== rt || a.owner !== p.enumLayout.owner) {
        return FAST_DEOPT_SENTINEL;
      }
    } else if (p.k === 10) {
      const a = args[i];
      if (!a || a.k !== "class" || a.owner !== p.owner) return FAST_DEOPT_SENTINEL;
      const codes = p.codes, vals = a.vals;
      if (!Array.isArray(vals) || vals.length !== codes.length) return FAST_DEOPT_SENTINEL;
      if (fe.mutates) {
        if (!seenObjs && !prevLcItems) {
          if (prevClassObj === null) {
            prevClassObj = a;
          } else if (prevClassObj === a) {
            return FAST_DEOPT_SENTINEL;
          } else {
            seenObjs = new Set([prevClassObj, a]);
            prevClassObj = null;
          }
        } else {
          if (!seenObjs) {
            seenObjs = new Set();
            if (prevClassObj) { seenObjs.add(prevClassObj); prevClassObj = null; }
            if (prevLcItems) {
              for (let j = 0; j < prevLcItems.length; j++) seenObjs.add(prevLcItems[j]);
              prevLcItems = null;
            }
          }
          if (seenObjs.has(a)) return FAST_DEOPT_SENTINEL;
          seenObjs.add(a);
        }
      }
      extraBytes += codes.length * 8;
      for (let k = 0; k < codes.length; k++) {
        const c = codes[k];
        const v = vals[k];
        if (c === 0) { if (typeof v !== "bigint") return FAST_DEOPT_SENTINEL; }
        else if (c === 1) { if (typeof v !== "number") return FAST_DEOPT_SENTINEL; }
        else if (c === 2) { if (typeof v !== "boolean") return FAST_DEOPT_SENTINEL; }
        else {
          if (!v || v.k !== "bytes" || !(v.data instanceof Uint8Array)) return FAST_DEOPT_SENTINEL;
          if (v._wPtr === 0 || v._wRt !== rt) {
            extraBytes += ((v.data.length + 7) & ~7);
            if (v.data.length >= 64) needPreCache = true;
          }
        }
      }
    } else if (p.k === 11) {
      const a = args[i];
      if (!a || a.k !== "builder" || !a.value || a.value.k !== "byte_builder") return FAST_DEOPT_SENTINEL;
      extraBytes += 16 + ((a.value.used + 7) & ~7);
    } else if (p.k === 12) {
      const a = args[i];
      if (typeof a !== "string") return FAST_DEOPT_SENTINEL;
      extraBytes += ((a.length * 3 + 7) & ~7);
    } else if (p.k === 13 || p.k === 14) {
      const a = args[i];
      if (!a || a.k !== "mutable" || !a.value || a.value.k !== "list") return FAST_DEOPT_SENTINEL;
      const len = a.value.items.length;
      if (a._wRt === rt && a._wPtr !== 0 && a._wVer === a.version && a._wIsF64 === p.isF64 && a._wLen === len) {
        extraBytes += 24;
      } else if (a._wRt === rt && a._wPtr !== 0 && a._wCap >= len) {
        needPreCache = true;
        extraBytes += 24;
      } else {
        if (len >= 16 || (a._wRt === rt && a._wPtr !== 0)) needPreCache = true;
        const cap = len >= 16 && len < 20971520 ? len + Math.min(Math.max(16, len >>> 2), 4096) : len;
        extraBytes += 24 + cap * 8;
      }
    }
  }
  const wantHeadroom = fe.retEnum !== null ? 4194304 : 65536;
  const needTotal = extraBytes + wantHeadroom;
  if (!rt.fastReady || rt.fastBase + needTotal > rt.fastEnd || rt.fastBuf.byteLength === 0) {
    if (!ensureFastMem(rt, needTotal)) {
      if (fe.retEnum === null || !ensureFastMem(rt, extraBytes + 65536)) return FAST_DEOPT_SENTINEL;
    }
  }
  // Pre-cache immutable Bytes >= 64 bytes and MutList[Int|Float] >= 16 elements at persistent fastBase.
  const u8 = rt.fastU8;
  if (needPreCache) {
    for (let i = 0; i < ps.length; i++) {
      const p = ps[i];
      if (p.k === 5) {
        const b = args[i];
        if (b._wPtr === 0 || b._wRt !== rt) {
          const raw = b.data;
          if (raw.length >= 64 && rt.fastBase + raw.length + 65536 < 160 * 1024 * 1024) {
            const ptr = rt.fastBase;
            u8.set(raw, ptr);
            rt.fastBase = (ptr + raw.length + 7) & ~7;
            b._wPtr = ptr;
            b._wRt = rt;
            if (typeof WeakRef !== "undefined") rt.cachedBytes.push(new WeakRef(b));
          }
        }
      } else if (p.k === 10) {
        const codes = p.codes, vals = args[i].vals;
        for (let k = 0; k < codes.length; k++) {
          if (codes[k] === 3) {
            const b = vals[k];
            if (b._wPtr === 0 || b._wRt !== rt) {
              const raw = b.data;
              if (raw.length >= 64 && rt.fastBase + raw.length + 65536 < 160 * 1024 * 1024) {
                const ptr = rt.fastBase;
                u8.set(raw, ptr);
                rt.fastBase = (ptr + raw.length + 7) & ~7;
                b._wPtr = ptr;
                b._wRt = rt;
                if (typeof WeakRef !== "undefined") rt.cachedBytes.push(new WeakRef(b));
              }
            }
          }
        }
      } else if (p.k === 13 || p.k === 14) {
        const a = args[i];
        const items = a.value.items;
        const len = items.length;
        if (!(a._wRt === rt && a._wPtr !== 0 && a._wVer === a.version && a._wIsF64 === p.isF64 && a._wLen === len)) {
          if (!preCacheMutList(rt, a, items, len, p.isF64)) return FAST_DEOPT_SENTINEL;
        }
      }
    }
  }
  let cur = rt.fastBase;
  const wasmArgs = fe.argBuf;
  let ai = 0;
  let wbCount = 0;
  let wbClassCount = 0;
  let wbSbCount = 0;
  let wbMlCount = 0;
  let mlDescMap = null;
  const i32 = rt.fastI32;
  const i64 = rt.fastI64;
  const f64 = rt.fastF64;
  for (let i = 0; i < ps.length; i++) {
    const p = ps[i];
    const a = args[i];
    switch (p.k) {
      case 0: wasmArgs[ai++] = a; break;
      case 1: wasmArgs[ai++] = a; break;
      case 2: wasmArgs[ai++] = a ? 1 : 0; break;
      case 3: wasmArgs[ai++] = a.value; break;
      case 4: wasmArgs[ai++] = 0; break;
      case 5: {
        const raw = a.data;
        let ptr;
        if (a._wPtr !== 0 && a._wRt === rt) {
          ptr = a._wPtr;
        } else {
          ptr = cur;
          u8.set(raw, ptr);
          cur = (ptr + raw.length + 7) & ~7;
        }
        wasmArgs[ai++] = ptr;
        wasmArgs[ai++] = raw.length;
        break;
      }
      case 6: {
        const items = a.items;
        const ptr = cur;
        let off = ptr >> 3;
        for (let j = 0; j < items.length; j++) i64[off + j] = items[j];
        cur = ptr + items.length * 8;
        wasmArgs[ai++] = ptr;
        wasmArgs[ai++] = items.length;
        break;
      }
      case 7: {
        const items = a.items;
        const ptr = cur;
        let off = ptr >> 3;
        for (let j = 0; j < items.length; j++) f64[off + j] = items[j];
        cur = ptr + items.length * 8;
        wasmArgs[ai++] = ptr;
        wasmArgs[ai++] = items.length;
        break;
      }
      case 8: {
        const items = a.items;
        const isF64 = p.isF64;
        const nf = isF64.length;
        const ptr = cur;
        let off = ptr >> 3;
        if (p.allF64) {
          for (let j = 0; j < items.length; j++) {
            const vals = items[j].vals;
            for (let k = 0; k < nf; k++) f64[off++] = vals[k];
          }
        } else {
          for (let j = 0; j < items.length; j++) {
            const vals = items[j].vals;
            for (let k = 0; k < nf; k++) {
              if (isF64[k]) f64[off++] = vals[k];
              else i64[off++] = vals[k];
            }
          }
        }
        cur = ptr + items.length * nf * 8;
        wasmArgs[ai++] = ptr;
        wasmArgs[ai++] = items.length;
        if (fe.mutates) {
          fe.wbItems[wbCount] = items;
          fe.wbPtr[wbCount] = ptr;
          fe.wbIsF64[wbCount] = isF64;
          fe.wbAllF64[wbCount] = p.allF64;
          wbCount++;
        }
        break;
      }
      case 9: wasmArgs[ai++] = a._wPtr; break;
      case 10: {
        const codes = p.codes, vals = a.vals, nf = codes.length;
        const ptr = cur;
        cur = ptr + nf * 8;
        for (let k = 0; k < nf; k++) {
          const c = codes[k];
          const fOff = ptr + k * 8;
          if (c === 0) i64[fOff >> 3] = vals[k];
          else if (c === 1) f64[fOff >> 3] = vals[k];
          else if (c === 2) i32[fOff >> 2] = vals[k] ? 1 : 0;
          else {
            const b = vals[k];
            const raw = b.data;
            let bPtr;
            if (b._wPtr !== 0 && b._wRt === rt) {
              bPtr = b._wPtr;
            } else {
              bPtr = cur;
              u8.set(raw, bPtr);
              cur = (bPtr + raw.length + 7) & ~7;
            }
            i32[fOff >> 2] = bPtr;
            i32[(fOff >> 2) + 1] = raw.length;
          }
        }
        wasmArgs[ai++] = ptr;
        if (fe.mutates) {
          fe.wbClasses[wbClassCount] = a;
          fe.wbClassPtrs[wbClassCount] = ptr;
          fe.wbClassCodes[wbClassCount] = codes;
          wbClassCount++;
        }
        break;
      }
      case 11: {
        const bb = a.value;
        const dPtr = cur;
        cur = dPtr + 16;
        if (bb.used === 0) {
          i32[dPtr >> 2] = 0;
          i32[(dPtr >> 2) + 1] = 0;
          i32[(dPtr >> 2) + 2] = 0;
        } else {
          const bCap = Math.max(64, (bb.used + 7) & ~7);
          const bPtr = cur;
          u8.set(bb.data.subarray(0, bb.used), bPtr);
          cur = bPtr + bCap;
          i32[dPtr >> 2] = bPtr;
          i32[(dPtr >> 2) + 1] = bb.used;
          i32[(dPtr >> 2) + 2] = bCap;
        }
        wasmArgs[ai++] = dPtr;
        fe.wbSbs[wbSbCount] = bb;
        fe.wbSbPtrs[wbSbCount] = dPtr;
        fe.wbSbInitUsed[wbSbCount] = bb.used;
        wbSbCount++;
        break;
      }
      case 12: {
        const slen = a.length;
        if (slen === 0) {
          wasmArgs[ai++] = 0;
          wasmArgs[ai++] = 0;
        } else {
          const ptr = cur;
          let ascii = slen <= 256;
          if (ascii) {
            for (let j = 0; j < slen; j++) {
              const ch = a.charCodeAt(j);
              if (ch >= 0x80) { ascii = false; break; }
              u8[ptr + j] = ch;
            }
          }
          if (ascii) {
            cur = (ptr + slen + 7) & ~7;
            wasmArgs[ai++] = ptr;
            wasmArgs[ai++] = slen;
          } else {
            const enc = utf8Encoder.encode(a);
            u8.set(enc, ptr);
            cur = (ptr + enc.length + 7) & ~7;
            wasmArgs[ai++] = ptr;
            wasmArgs[ai++] = enc.length;
          }
        }
        break;
      }
      case 13:
      case 14: {
        let priorIdx = -1;
        if (wbMlCount > 0) {
          if (mlDescMap !== null) {
            const found = mlDescMap.get(a);
            if (found !== undefined) priorIdx = found;
          } else {
            for (let k = 0; k < wbMlCount; k++) {
              if (fe.wbMls[k] === a) { priorIdx = k; break; }
            }
          }
        }
        if (priorIdx >= 0) {
          if (fe.wbMlIsF64[priorIdx] !== p.isF64) {
            clearFastWb(rt, fe, wbCount, wbClassCount, wbSbCount, wbMlCount, false);
            return FAST_DEOPT_SENTINEL;
          }
          wasmArgs[ai++] = fe.wbMlPtrs[priorIdx];
          break;
        }
        const items = a.value.items;
        const len = items.length;
        cur = (cur + 7) & ~7;
        const dPtr = cur;
        cur = dPtr + 16;
        if (a._wRt === rt && a._wPtr !== 0 && a._wVer === a.version && a._wIsF64 === p.isF64 && a._wLen === len) {
          i32[dPtr >> 2] = a._wPtr;
          i32[(dPtr >> 2) + 1] = len;
          i32[(dPtr >> 2) + 2] = a._wCap;
          i32[(dPtr >> 2) + 3] = 0;
        } else if (len === 0) {
          i32[dPtr >> 2] = 0;
          i32[(dPtr >> 2) + 1] = 0;
          i32[(dPtr >> 2) + 2] = 0;
          i32[(dPtr >> 2) + 3] = 0;
        } else {
          const bPtr = cur;
          if (!copyMutListToMem(rt, items, len, bPtr, p.isF64)) {
            clearFastWb(rt, fe, wbCount, wbClassCount, wbSbCount, wbMlCount, false);
            return FAST_DEOPT_SENTINEL;
          }
          cur = bPtr + len * 8;
          i32[dPtr >> 2] = bPtr;
          i32[(dPtr >> 2) + 1] = len;
          i32[(dPtr >> 2) + 2] = len;
          i32[(dPtr >> 2) + 3] = 0;
        }
        if (mlDescMap !== null) {
          mlDescMap.set(a, wbMlCount);
        } else if (wbMlCount === 4) {
          mlDescMap = new Map();
          for (let k = 0; k < 4; k++) mlDescMap.set(fe.wbMls[k], k);
          mlDescMap.set(a, 4);
        }
        wasmArgs[ai++] = dPtr;
        fe.wbMls[wbMlCount] = a;
        fe.wbMlPtrs[wbMlCount] = dPtr;
        fe.wbMlIsF64[wbMlCount] = p.isF64;
        wbMlCount++;
        break;
      }
    }
  }
  const arenaPtr = (cur + 7) & ~7;
  wasmArgs[ai++] = depth;
  wasmArgs[ai++] = arenaPtr;
  wasmArgs[ai++] = rt.fastEnd;
  const ffn = fe.fn;
  rt.fastI32[7] = 0;
  rt.fastActive = true;
  let raw;
  let fastOk = false;
  try {
    switch (ai) {
      case 3: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2]); break;
      case 4: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3]); break;
      case 5: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4]); break;
      case 6: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5]); break;
      case 7: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6]); break;
      case 8: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6], wasmArgs[7]); break;
      case 9: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6], wasmArgs[7], wasmArgs[8]); break;
      default: raw = ffn(...wasmArgs); break;
    }
    if (rt.fastBuf.byteLength === 0) refreshFastViews(rt);
    if (rt.fastI32[7] === 2 && fe.retEnum !== null && wbCount === 0 && wbClassCount === 0 && wbSbCount === 0 && wbMlCount === 0) {
      rt.fastI32[7] = 0;
      if (ensureFastMem(rt, (rt.fastEnd - rt.fastBase) + 16777216)) {
        wasmArgs[ai - 1] = rt.fastEnd;
        switch (ai) {
          case 3: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2]); break;
          case 4: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3]); break;
          case 5: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4]); break;
          case 6: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5]); break;
          case 7: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6]); break;
          case 8: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6], wasmArgs[7]); break;
          case 9: raw = ffn(wasmArgs[0], wasmArgs[1], wasmArgs[2], wasmArgs[3], wasmArgs[4], wasmArgs[5], wasmArgs[6], wasmArgs[7], wasmArgs[8]); break;
          default: raw = ffn(...wasmArgs); break;
        }
        if (rt.fastBuf.byteLength === 0) refreshFastViews(rt);
      } else {
        rt.fastI32[7] = 1;
      }
    }
    fastOk = rt.fastI32[7] === 0;
  } finally {
    rt.fastActive = false;
    if (!fastOk && (wbCount | wbClassCount | wbSbCount | wbMlCount) !== 0) {
      clearFastWb(rt, fe, wbCount, wbClassCount, wbSbCount, wbMlCount, true);
    }
  }
  if (!fastOk) {
    rt.fastI32[7] = 0;
    return FAST_DEOPT_SENTINEL;
  }
  const wi32 = rt.fastI32;
  const wf64 = rt.fastF64;
  const wi64 = rt.fastI64;
  const wu8 = rt.fastU8;
  for (let wi = 0; wi < wbCount; wi++) {
    const items = fe.wbItems[wi];
    const ptr = fe.wbPtr[wi];
    const isF64 = fe.wbIsF64[wi];
    const allF64 = fe.wbAllF64[wi];
    fe.wbItems[wi] = null;
    const nf = isF64.length;
    let off = ptr >> 3;
    if (allF64) {
      for (let j = 0; j < items.length; j++) {
        const vals = items[j].vals;
        for (let k = 0; k < nf; k++) vals[k] = wf64[off++];
      }
    } else {
      for (let j = 0; j < items.length; j++) {
        const vals = items[j].vals;
        for (let k = 0; k < nf; k++) {
          vals[k] = isF64[k] ? wf64[off++] : wi64[off++];
        }
      }
    }
  }
  for (let wi = 0; wi < wbClassCount; wi++) {
    const obj = fe.wbClasses[wi];
    const ptr = fe.wbClassPtrs[wi];
    const codes = fe.wbClassCodes[wi];
    fe.wbClasses[wi] = null;
    const vals = obj.vals;
    for (let k = 0; k < codes.length; k++) {
      const c = codes[k];
      const fOff = ptr + k * 8;
      if (c === 0) vals[k] = wi64[fOff >> 3];
      else if (c === 1) vals[k] = wf64[fOff >> 3];
      else if (c === 2) vals[k] = wi32[fOff >> 2] !== 0;
    }
  }
  for (let wi = 0; wi < wbSbCount; wi++) {
    const bb = fe.wbSbs[wi];
    const dPtr = fe.wbSbPtrs[wi];
    const initUsed = fe.wbSbInitUsed[wi];
    fe.wbSbs[wi] = null;
    const outPtr = wi32[dPtr >> 2] >>> 0;
    const outUsed = wi32[(dPtr >> 2) + 1] >>> 0;
    if (outUsed > initUsed) {
      appendBytes(bb, wu8.subarray(outPtr + initUsed, outPtr + outUsed));
    }
  }
  for (let wi = 0; wi < wbMlCount; wi++) {
    const ma = fe.wbMls[wi];
    const dPtr = fe.wbMlPtrs[wi];
    const isF64 = fe.wbMlIsF64[wi];
    fe.wbMls[wi] = null;
    if (wi32[(dPtr >> 2) + 3] === 0) continue;
    const outPtr = wi32[dPtr >> 2] >>> 0;
    const outLen = wi32[(dPtr >> 2) + 1] >>> 0;
    const outCap = wi32[(dPtr >> 2) + 2] >>> 0;
    if (outLen > 0 && ((outPtr & 7) !== 0 || outPtr < rt.fastInitBase || outPtr + outLen * 8 > rt.fastBuf.byteLength)) {
      throw new Error("Keel WASM MutList return out of memory bounds");
    }
    const items = ma.value.items;
    items.length = outLen;
    if (outLen > 0) {
      const off = outPtr >> 3;
      if (isF64) {
        for (let j = 0; j < outLen; j++) items[j] = wf64[off + j];
      } else {
        for (let j = 0; j < outLen; j++) items[j] = wi64[off + j];
      }
    }
    const nv = ++ma.version;
    if (ma._wRt === rt && ma._wPtr !== 0) {
      if (outPtr === ma._wPtr && outCap === ma._wCap && outLen <= outCap) {
        ma._wLen = outLen;
        ma._wVer = nv;
      } else {
        ma._wPtr = 0;
        ma._wLen = 0;
        ma._wCap = 0;
        ma._wVer = -1;
      }
    }
  }
  if (fe.retEnum !== null) {
    rt.fastBase = (wi32[6] + 7) & ~7;
    return wrapWasmEnum(rt, fe.retEnum, raw >>> 0, true);
  }
  switch (fe.ret) {
    case "J": return raw;
    case "D": return raw;
    case "B": return raw !== 0;
    case "R": return makeRune(raw);
    case "U": return unit;
    case "S": {
      const sLen = wi32[4] >>> 0;
      if (sLen === 0) return "";
      const sPtr = raw >>> 0;
      if (sPtr < rt.fastInitBase || sPtr + sLen > rt.fastBuf.byteLength) {
        throw new Error("Keel WASM string return out of memory bounds");
      }
      return decodeWasmUtf8(wu8, sPtr, sLen);
    }
    default: return FAST_DEOPT_SENTINEL;
  }
}

function prepFastC1YJ(rt, fe, obj) {
  if (rt.fastActive || !rt.fastReady || rt.fastBuf.byteLength === 0 || rt.fastBase + 65600 > rt.fastEnd) {
    return null;
  }
  if (!obj) return null;
  const sc = obj.schema;
  if (sc === undefined || sc !== fe._c1Schema) {
    if (obj.k !== "class" || obj.owner !== fe.c1Owner || obj.vals.length !== 2) return null;
    fe._c1Schema = sc;
  }
  const vals = obj.vals;
  const b0 = vals[0], v1 = vals[1];
  if (!b0 || b0._wPtr === 0 || b0._wRt !== rt || b0.k !== "bytes" || typeof v1 !== "bigint") {
    return null;
  }
  const fcur = rt.fastBase, fi32 = rt.fastI32, o32 = fcur >> 2;
  fi32[o32] = b0._wPtr;
  fi32[o32 + 1] = b0.data.length;
  rt.fastI64[(fcur + 8) >> 3] = v1;
  fi32[7] = 0;
  return vals;
}

export function callFastC1YJ_U(rt, fe, obj, depth) {
  const vals = prepFastC1YJ(rt, fe, obj);
  if (vals === null) return FAST_DEOPT_SENTINEL;
  const fcur = rt.fastBase;
  rt.fastActive = true;
  try { fe.fn(fcur, depth, fcur + 16, rt.fastEnd); }
  finally { rt.fastActive = false; }
  if (rt.fastI32[7] !== 0) { rt.fastI32[7] = 0; return FAST_DEOPT_SENTINEL; }
  if (fe.mutates) vals[1] = rt.fastI64[(fcur + 8) >> 3];
  return unit;
}

export function callFastC1YJ_J(rt, fe, obj, depth) {
  const vals = prepFastC1YJ(rt, fe, obj);
  if (vals === null) return FAST_DEOPT_SENTINEL;
  const fcur = rt.fastBase;
  rt.fastActive = true;
  let fraw;
  try { fraw = fe.fn(fcur, depth, fcur + 16, rt.fastEnd); }
  finally { rt.fastActive = false; }
  if (rt.fastI32[7] !== 0) { rt.fastI32[7] = 0; return FAST_DEOPT_SENTINEL; }
  if (fe.mutates) vals[1] = rt.fastI64[(fcur + 8) >> 3];
  return fraw;
}

export function callFastC1YJ_S(rt, fe, obj, depth) {
  const vals = prepFastC1YJ(rt, fe, obj);
  if (vals === null) return FAST_DEOPT_SENTINEL;
  const fcur = rt.fastBase;
  rt.fastActive = true;
  let fraw;
  try { fraw = fe.fn(fcur, depth, fcur + 16, rt.fastEnd); }
  finally { rt.fastActive = false; }
  const fi32 = rt.fastI32;
  if (fi32[7] !== 0) { fi32[7] = 0; return FAST_DEOPT_SENTINEL; }
  if (fe.mutates) vals[1] = rt.fastI64[(fcur + 8) >> 3];
  const sLen = fi32[4] >>> 0;
  if (sLen === 0) return "";
  const sPtr = fraw >>> 0;
  if (sPtr < rt.fastInitBase || sPtr + sLen > rt.fastBuf.byteLength) {
    throw new Error("Keel WASM string return out of memory bounds");
  }
  return decodeWasmUtf8(rt.fastU8, sPtr, sLen);
}

export function callFastC1YJ(rt, fe, obj, depth) {
  if (fe.ret === "U") return callFastC1YJ_U(rt, fe, obj, depth);
  if (fe.ret === "J") return callFastC1YJ_J(rt, fe, obj, depth);
  return callFastC1YJ_S(rt, fe, obj, depth);
}

export function callFastJ1J(rt, fe, a0, depth) {
  if (rt.fastActive || typeof a0 !== "bigint") return FAST_DEOPT_SENTINEL;
  if (rt.fastBase > 180 * 1024 * 1024) compactFastArena(rt);
  if (!rt.fastReady || rt.fastBuf.byteLength === 0 || rt.fastBase + 65600 > rt.fastEnd) {
    if (!ensureFastMem(rt, 65600)) return FAST_DEOPT_SENTINEL;
  }
  const fcur = (rt.fastBase + 7) & ~7;
  rt.fastI32[7] = 0;
  rt.fastActive = true;
  let raw;
  try {
    raw = fe.fn(a0, depth, fcur, rt.fastEnd);
  } finally {
    rt.fastActive = false;
  }
  if (rt.fastBuf.byteLength === 0) refreshFastViews(rt);
  if (rt.fastI32[7] !== 0) {
    rt.fastI32[7] = 0;
    return FAST_DEOPT_SENTINEL;
  }
  return raw;
}

export function callFastJ2J(rt, fe, a0, a1, depth) {
  if (rt.fastActive || typeof a0 !== "bigint" || typeof a1 !== "bigint") return FAST_DEOPT_SENTINEL;
  if (rt.fastBase > 180 * 1024 * 1024) compactFastArena(rt);
  if (!rt.fastReady || rt.fastBuf.byteLength === 0 || rt.fastBase + 65600 > rt.fastEnd) {
    if (!ensureFastMem(rt, 65600)) return FAST_DEOPT_SENTINEL;
  }
  const fcur = (rt.fastBase + 7) & ~7;
  rt.fastI32[7] = 0;
  rt.fastActive = true;
  let raw;
  try {
    raw = fe.fn(a0, a1, depth, fcur, rt.fastEnd);
  } finally {
    rt.fastActive = false;
  }
  if (rt.fastBuf.byteLength === 0) refreshFastViews(rt);
  if (rt.fastI32[7] !== 0) {
    rt.fastI32[7] = 0;
    return FAST_DEOPT_SENTINEL;
  }
  return raw;
}

export function tryCallFastFromSlots(rt, fe, slots, sargs, offset, nargs, depth) {
  let fastArgs = rt.fastSlotArgs;
  if (!fastArgs || fastArgs.length < nargs) {
    fastArgs = new Array(Math.max(8, nargs));
    rt.fastSlotArgs = fastArgs;
  }
  for (let i = 0; i < nargs; i++) fastArgs[i] = slots[sargs[offset + i]];
  return tryCallFast(rt, fe, fastArgs, depth);
}

export function tryCallFastWithPrefix(rt, fe, prefix, slots, sargs, offset, restLen, depth) {
  const plen = prefix.length;
  const total = plen + restLen;
  let fastArgs = rt.fastSlotArgs;
  if (!fastArgs || fastArgs.length < total) {
    fastArgs = new Array(Math.max(8, total));
    rt.fastSlotArgs = fastArgs;
  }
  for (let i = 0; i < plen; i++) fastArgs[i] = prefix[i];
  for (let i = 0; i < restLen; i++) fastArgs[plen + i] = slots[sargs[offset + i]];
  return tryCallFast(rt, fe, fastArgs, depth);
}

export function* execParMap(rt, f, at, call, recv, cb) {
  const v = contents(recv);
  const items = v.items;
  const len = items.length;
  if (len === 0) return list([]);
  if (!f.budget) {
    const callee = rt.functions.get(cb.name);
    // Multi-core worker_threads fast path for pure Int -> Int Layer B kernels!
    if (rt.allowAsyncIo && rt.parWorkers && rt.parWorkers.length > 0 && len >= 16 &&
        cb.captures.length === 0 && callee && callee.fastExec &&
        !callee.fastExec.mutates && callee.fastExec.ret === "J" &&
        callee.fastExec.params.length === 1 && callee.fastExec.params[0].k === 0 &&
        typeof items[0] === "bigint") {
      let allBig = true;
      for (let i = 1; i < len; i++) {
        if (typeof items[i] !== "bigint") { allBig = false; break; }
      }
      if (allBig) {
        const byteLen = len * 8;
        if (!rt.parInSab || rt.parInSab.byteLength < byteLen) {
          rt.parInSab = new SharedArrayBuffer(Math.max(byteLen, 65536));
          rt.parOutSab = new SharedArrayBuffer(Math.max(byteLen, 65536));
        }
        const inI64 = new BigInt64Array(rt.parInSab, 0, len);
        const outI64 = new BigInt64Array(rt.parOutSab, 0, len);
        for (let i = 0; i < len; i++) inI64[i] = items[i];
        const workers = rt.parWorkers;
        const nW = Math.min(workers.length, len);
        const chunk = Math.ceil(len / nW);
        const jobId = rt.parJobId++;
        const tableIdx = callee.fastExec.tableIdx;
        const deopted = yield parkIo(wake => {
          let pending = 0;
          let anyDeopt = false;
          let settled = false;
          const handlers = [];
          const cleanup = () => {
            rt.parActiveJobs.delete(failJob);
            for (const [w, onMsg] of handlers) w.off("message", onMsg);
          };
          const finish = val => {
            if (settled) return;
            settled = true;
            cleanup();
            wake(val);
          };
          const failJob = () => finish(true);
          rt.parActiveJobs.add(failJob);
          for (let wi = 0; wi < nW; wi++) {
            const start = wi * chunk;
            const end = Math.min(len, start + chunk);
            if (start >= end) continue;
            pending++;
            const w = workers[wi];
            const onMsg = msg => {
              if (!msg || msg.id !== jobId) return;
              w.off("message", onMsg);
              if (msg.deopt || msg.error) anyDeopt = true;
              if (--pending === 0) finish(anyDeopt);
            };
            handlers.push([w, onMsg]);
            w.on("message", onMsg);
            try {
              w.postMessage({ id: jobId, mode: "map_i64", tableIdx, inSab: rt.parInSab, outSab: rt.parOutSab, start, end });
            } catch (err) {
              rt._onParWorkerFail(w, err);
              return cleanup;
            }
          }
          if (pending === 0) finish(false);
          return cleanup;
        });
        if (!deopted) {
          const out = new Array(len);
          for (let i = 0; i < len; i++) out[i] = outI64[i];
          return list(out);
        }
      }
    }
    // Fast synchronous sequential path when callback cannot suspend (zero generator yields!).
    if (callee && !callee.canSuspend) {
      const caps = cb.captures;
      const capLen = caps.length;
      const callArgs = new Array(capLen + 1);
      for (let i = 0; i < capLen; i++) callArgs[i] = caps[i];
      const out = new Array(len);
      const fe = callee.fastExec;
      const useFast = fe && rt.maxDepth > 260 && (f.depth + 1) < 256;
      for (let i = 0; i < len; i++) {
        const before = recv.version;
        callArgs[capLen] = items[i];
        let val;
        if (useFast) {
          val = tryCallFast(rt, fe, callArgs, f.depth + 1);
          if (val === FAST_DEOPT_SENTINEL) val = rt.callSync(f.task, null, f.depth + 1, at, callee, callArgs, capLen + 1);
        } else {
          val = rt.callSync(f.task, null, f.depth + 1, at, callee, callArgs, capLen + 1);
        }
        if (recv.version !== before) throw new Panic("collection modified during iteration", at);
        out[i] = val;
      }
      return list(out);
    }
  }
  return yield* collectionMember(at, call, "map", [recv, cb]);
}

export function* execParReduce(rt, f, at, call, recv, cb) {
  const items = recv.items;
  const len = items.length;
  if (len === 0) return none;
  if (len === 1) return some(items[0]);
  if (!f.budget) {
    const callee = rt.functions.get(cb.name);
    if (callee && !callee.canSuspend) {
      const caps = cb.captures;
      const capLen = caps.length;
      const callArgs = new Array(capLen + 2);
      for (let i = 0; i < capLen; i++) callArgs[i] = caps[i];
      const redSync = (start, count) => {
        if (count === 1) return items[start];
        const half = count >> 1;
        const left = redSync(start, half);
        const right = redSync(start + half, count - half);
        callArgs[capLen] = left;
        callArgs[capLen + 1] = right;
        return rt.callSync(f.task, null, f.depth + 1, at, callee, callArgs, capLen + 2);
      };
      return some(redSync(0, len));
    }
  }
  return some(yield* reduce(call, items, cb, 0, len));
}
