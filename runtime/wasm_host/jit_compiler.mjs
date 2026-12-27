// Keel WebAssembly host site/reachability compilation, bytecode optimization, sync/async JIT, and async VM.
import {
  FAST_DEOPT_SENTINEL, I64_MAX, I64_MIN, makePacked,
  unit, list, closure, Panic,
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
  OP_GUARD_GET, OP_GUARD_SET, OP_ASYNC_AWAIT,
  OP_CHAN_NEW, OP_CHAN_SEND, OP_CHAN_RECV, OP_CHAN_CLOSE,
  OP_ATOMIC_NEW, OP_ATOMIC_FETCH_ADD, OP_ATOMIC_LOAD, OP_ATOMIC_STORE, OP_ATOMIC_CAS,
  OP_MUTEX_NEW, OP_MUTEX_WITH_LOCK,
  OP_DEFER_RUN, OP_ASYNC_SPAWN, OP_ASYNC_SCOPE,
  OP_BIN_SHL_K, OP_BIN_SHR_K, OP_BIN_USHR_K,
  CELL_FWD_MODE, TERM_GOTO, TERM_BRANCH, TERM_SWITCH, TERM_RETURN,
} from "./abi.mjs";
import {
  Variant, materializeWasmVariant, variant0, variantItem, none, some, ok, err,
  literal, scalarString, binary,
  newBuilder, contents, equalSync, fieldOther, field,
  growByteBuilder, freezeByteBuilder,
  countRunes, stringByteView, byteViewAt, popList,
} from "./values_collections.mjs";
import { Fifo, park, yieldTurn } from "./scheduler_async.mjs";
import { initSyncJitEnv, applyEdge, decodeFnTerms } from "./jit_vm.mjs";

export function compileSites(rt) {
  const eqHashCallees = [];
  const witnessMap = new Map();
  for (const fn of rt.functions.values()) {
    const dot = fn.name.lastIndexOf(".");
    if (dot >= 0) {
      const m = fn.name.slice(dot + 1);
      let arr = witnessMap.get(m);
      if (!arr) { arr = []; witnessMap.set(m, arr); }
      arr.push(fn);
      if (m === "eq" || m === "hash") eqHashCallees.push(fn);
    }
  }
  rt.eqHashCallees = eqHashCallees;
  rt.witnessMap = witnessMap;

  for (const fn of rt.functions.values()) {
    let maySuspend = false;
    let nonEffSuspend = false;
    const directCallees = [];
    const fnClosureTargets = [];
    let maxSlot = -1;
    for (let i = 0; i < fn.params.length; i++) {
      if (fn.params[i] > maxSlot) maxSlot = fn.params[i];
    }
    for (let ei = 0; ei < fn.edges.length; ei++) {
      const [dst, src] = fn.edges[ei];
      for (let j = 0; j < dst.length; j++) if (dst[j] > maxSlot) maxSlot = dst[j];
      for (let j = 0; j < src.length; j++) if (src[j] > maxSlot) maxSlot = src[j];
    }
    for (const site of fn.sites) {
      if (!site) continue;
      if (site.dst > maxSlot) maxSlot = site.dst;
      for (let ai = 0; ai < site.args.length; ai++) {
        if (site.args[ai] > maxSlot) maxSlot = site.args[ai];
      }
      const { op, imm, ty } = site;
      switch (op) {
        case "Literal":
          site.opId = OP_LIT;
          site.aux = literal(imm);
          break;
        case "Const_get":
          site.opId = OP_CONST_GET;
          break;
        case "Unary":
          site.opId = OP_UNARY;
          break;
        case "Binary":
          if (imm === "+") site.opId = OP_BIN_INT_ADD;
          else if (imm === "-") site.opId = OP_BIN_INT_SUB;
          else if (imm === "*") site.opId = OP_BIN_INT_MUL;
          else if (imm === "/") site.opId = OP_BIN_DIV;
          else if (imm === "%") site.opId = OP_BIN_REM;
          else if (imm === "&") site.opId = OP_BIN_BIT_AND;
          else if (imm === "|") site.opId = OP_BIN_BIT_OR;
          else if (imm === "^") site.opId = OP_BIN_BIT_XOR;
          else if (imm === "<<") site.opId = OP_BIN_SHL;
          else if (imm === ">>") site.opId = OP_BIN_SHR;
          else if (imm === ">>>") site.opId = OP_BIN_USHR;
          else if (imm === "<") site.opId = OP_BIN_LT;
          else if (imm === "<=") site.opId = OP_BIN_LE;
          else if (imm === ">") site.opId = OP_BIN_GT;
          else if (imm === ">=") site.opId = OP_BIN_GE;
          else if (imm === "==") { site.opId = OP_BIN_EQ; fn.usesEqHash = true; }
          else if (imm === "!=") { site.opId = OP_BIN_NE; fn.usesEqHash = true; }
          else site.opId = OP_BIN_OTHER;
          break;
        case "Int_op":
          if (imm === "wrapping_add") site.opId = OP_INT_WRAP_ADD;
          else if (imm === "wrapping_sub") site.opId = OP_INT_WRAP_SUB;
          else if (imm === "wrapping_mul") site.opId = OP_INT_WRAP_MUL;
          else if (imm === "wrapping_shl") site.opId = OP_INT_WRAP_SHL;
          else if (imm === "wrapping_shr") site.opId = OP_INT_WRAP_SHR;
          else if (imm === "wrapping_ushr") site.opId = OP_INT_WRAP_USHR;
          else if (imm === "to_float") site.opId = OP_INT_TO_FLOAT;
          else if (imm === "to_int") site.opId = OP_INT_TO_INT;
          else if (imm === "to_bits") site.opId = OP_INT_TO_BITS;
          else site.opId = OP_INT_OTHER;
          break;
        case "Tuple_make": site.opId = OP_TUPLE_MAKE; break;
        case "Tuple_get": site.opId = OP_TUPLE_GET; break;
        case "Payload":
          site.opId = imm === 0 ? OP_PAYLOAD_0 : imm === 1 ? OP_PAYLOAD_1 : imm === 2 ? OP_PAYLOAD_2 : OP_PAYLOAD;
          break;
        case "Construct":
          site.opId = OP_CONSTRUCT;
          site.aux = rt.schemas.get(imm);
          break;
        case "Field_get": site.opId = imm === "len" ? OP_FIELD_LEN : OP_FIELD_GET; break;
        case "Field_set": site.opId = OP_FIELD_SET; break;
        case "Copy": site.opId = OP_COPY; break;
        case "Variant":
          if (site.argc === 0) {
            site.opId = OP_LIT;
            site.aux = variant0(imm[0], imm[1]);
          } else if (site.argc === 1) {
            site.opId = OP_VARIANT_1;
            site.vOwner = imm[0];
            site.vTag = imm[1];
          } else if (site.argc === 2) {
            site.opId = OP_VARIANT_2;
            site.vOwner = imm[0];
            site.vTag = imm[1];
          } else if (site.argc === 3) {
            site.opId = OP_VARIANT_3;
            site.vOwner = imm[0];
            site.vTag = imm[1];
          } else {
            site.opId = OP_VARIANT;
            site.vOwner = imm[0];
            site.vTag = imm[1];
          }
          break;
        case "Tag_is": site.opId = OP_TAG_IS; break;
        case "List_make": site.opId = OP_LIST_MAKE; break;
        case "Index": site.opId = OP_INDEX; break;
        case "Collection_new": site.opId = OP_COLL_NEW; break;
        case "Collection_op": case "Builder_op":
          if (imm === "push") site.opId = OP_COLL_PUSH;
          else if (imm === "pop") site.opId = OP_COLL_POP;
          else if (imm === "set") site.opId = OP_COLL_SET;
          else if (imm === "byte_at") site.opId = OP_COLL_BYTE_AT;
          else if (imm === "len") site.opId = OP_COLL_LEN;
          else if (imm === "push_byte") site.opId = OP_COLL_PUSH_BYTE;
          else if (imm === "push_string") site.opId = OP_STR_PUSH;
          else if (imm === "set_byte") site.opId = OP_COLL_SET_BYTE;
          else if (imm === "get") { site.opId = OP_COLL_GET_LIST; fn.usesEqHash = true; }
          else if (imm === "insert" || imm === "remove" || imm === "contains") {
            site.opId = OP_COLL_SYNC;
            fn.usesEqHash = true;
          } else if (imm === "map" || imm === "for_each") {
            site.opId = OP_COLL_SYNC;
            fn.usesClosures = true;
          } else {
            site.opId = OP_COLL_SYNC;
          }
          break;
        case "Builder_new":
          site.opId = OP_BUILDER_NEW;
          site.aux = ty.slice("Scoped_mut:".length);
          break;
        case "Builder_freeze": site.opId = OP_BUILDER_FREEZE; break;
        case "Slice_borrow": site.opId = OP_SLICE_BORROW; break;
        case "String_op": case "Slice_op":
          if (imm === "byte_at") site.opId = OP_COLL_BYTE_AT;
          else if (imm === "push_string") site.opId = OP_STR_PUSH;
          else if (imm === "bytes" || imm === "from_string") site.opId = OP_STR_BYTES;
          else if (imm === "to_string") site.opId = OP_STR_TO_STRING;
          else site.opId = OP_STRING_OP;
          break;
        case "Io_op": site.opId = OP_IO_OP; break;
        case "Cell_new": site.opId = OP_CELL_NEW; break;
        // Guard access cannot suspend. A with_lock callback using only
        // get/set and synchronous calls can execute as one sync VM frame.
        case "Mutex_op":
          if (imm === "get") site.opId = OP_GUARD_GET;
          else if (imm === "set") site.opId = OP_GUARD_SET;
          else {
            if (imm === "new") site.opId = OP_MUTEX_NEW;
            else if (imm === "with_lock") site.opId = OP_MUTEX_WITH_LOCK;
            maySuspend = true;
          }
          break;
        case "Async_await":
          site.opId = OP_ASYNC_AWAIT;
          maySuspend = true;
          break;
        case "Channel_op":
          if (imm === "send") site.opId = OP_CHAN_SEND;
          else if (imm === "recv") site.opId = OP_CHAN_RECV;
          else if (imm === "close") site.opId = OP_CHAN_CLOSE;
          else if (imm === "new") site.opId = OP_CHAN_NEW;
          maySuspend = true;
          break;
        case "Atomic_op":
          if (imm === "fetch_add") site.opId = OP_ATOMIC_FETCH_ADD;
          else if (imm === "load") site.opId = OP_ATOMIC_LOAD;
          else if (imm === "store") site.opId = OP_ATOMIC_STORE;
          else if (imm === "new") site.opId = OP_ATOMIC_NEW;
          else if (imm === "compare_exchange") site.opId = OP_ATOMIC_CAS;
          else maySuspend = true;
          break;
        case "Cell_get": site.opId = OP_CELL_GET; break;
        case "Cell_set": site.opId = OP_CELL_SET; break;
        case "Closure_make": {
          site.opId = OP_CLOSURE_MAKE;
          const ct = rt.functions.get(imm);
          if (!ct) fn.hasUnknownClosure = true;
          else fnClosureTargets.push(ct);
          break;
        }
        case "Call_direct": {
          site.opId = OP_CALL_DIRECT;
          const target = rt.functions.get(imm);
          site.aux = target ?? null;
          if (target) directCallees.push(target);
          else maySuspend = true;
          break;
        }
        case "Call_indirect":
          site.opId = OP_CALL_INDIRECT;
          fn.usesClosures = true;
          break;
        case "Evidence_make": site.opId = OP_EVIDENCE_MAKE; break;
        case "Call_witness": {
          site.opId = OP_CALL_WITNESS;
          const impls = witnessMap.get(imm);
          if (impls) {
            for (let wi = 0; wi < impls.length; wi++) directCallees.push(impls[wi]);
          }
          if (imm === "eq" || imm === "hash") fn.usesEqHash = true;
          break;
        }
        case "Ref_eq": site.opId = OP_REF_EQ; break;
        case "Panic": site.opId = OP_PANIC; break;
        case "Trace": site.opId = OP_TRACE; break;
        case "Recover_enter":
          site.opId = OP_RECOVER_ENTER;
          if (Array.isArray(imm) && imm[1] > maxSlot) maxSlot = imm[1];
          break;
        case "Recover_exit": site.opId = OP_RECOVER_EXIT; break;
        case "Simd_op": site.opId = OP_SIMD_OP; break;
        case "Defer_push":
          site.opId = OP_DEFER_PUSH;
          fn.usesClosures = true;
          break;
        case "Defer_run":
          site.opId = OP_DEFER_RUN;
          fn.usesClosures = true;
          break;
        case "Async_spawn":
          site.opId = OP_ASYNC_SPAWN;
          maySuspend = true;
          nonEffSuspend = true;
          break;
        case "Async_scope":
          site.opId = OP_ASYNC_SCOPE;
          maySuspend = true;
          nonEffSuspend = true;
          break;
        case "Eff_prompt":
          fn.localHasEffPrompt = true;
          maySuspend = true;
          nonEffSuspend = true;
          break;
        case "Eff_perform":
          fn.localHasEffPerform = true;
          maySuspend = true;
          break;
        default:
          maySuspend = true;
          nonEffSuspend = true;
          break;
      }
    }
    if (fn.terms) {
      for (let ti = 0; ti < fn.terms.length; ti++) {
        const t = fn.terms[ti];
        if (t && t.slot !== undefined && t.slot > maxSlot) maxSlot = t.slot;
      }
    }
    fn.slotCount = maxSlot + 1;
    fn.localCanSuspend = maySuspend;
    fn.localOnlyEffPerform = fn.localHasEffPerform && !nonEffSuspend;
    fn.canSuspend = maySuspend;
    fn.mayEffPrompt = fn.localHasEffPrompt;
    fn.mayEffPerform = fn.localHasEffPerform;
    fn.mayEff = fn.localHasEffPrompt || fn.localHasEffPerform;
    fn.directCallees = directCallees;
    fn.closureTargets = fnClosureTargets;
  }
  // Conservative default until finalizeReachability(roots) narrows to reachable subgraph.
  finalizeReachability(rt, null);
}

export function finalizeReachability(rt, rootNames) {
  let reach;
  if (rootNames === null) {
    reach = Array.from(rt.functions.values());
  } else {
    const seen = new Set();
    const q = [];
    const enqueue = fn => {
      if (fn && !seen.has(fn)) { seen.add(fn); q.push(fn); }
    };
    for (let i = 0; i < rootNames.length; i++) enqueue(rt.functions.get(rootNames[i]));
    for (const initFn of rt.initializers.values()) enqueue(rt.functions.get(initFn));
    let addedEqHash = false;
    for (let qi = 0; qi < q.length; qi++) {
      const fn = q[qi];
      for (let i = 0; i < fn.directCallees.length; i++) enqueue(fn.directCallees[i]);
      for (let i = 0; i < fn.closureTargets.length; i++) enqueue(fn.closureTargets[i]);
      if (fn.usesEqHash && !addedEqHash) {
        addedEqHash = true;
        for (let i = 0; i < rt.eqHashCallees.length; i++) enqueue(rt.eqHashCallees[i]);
      }
    }
    reach = q;
  }
  const reachSet = new Set(reach);
  const closureTargets = [];
  let hasUnknownClosure = false;
  for (let i = 0; i < reach.length; i++) {
    const fn = reach[i];
    fn.canSuspend = fn.localCanSuspend;
    fn.mayEffPrompt = fn.localHasEffPrompt;
    fn.mayEffPerform = fn.localHasEffPerform;
    fn.mayEff = fn.localHasEffPrompt || fn.localHasEffPerform;
    if (fn.hasUnknownClosure) hasUnknownClosure = true;
    for (let j = 0; j < fn.closureTargets.length; j++) closureTargets.push(fn.closureTargets[j]);
  }
  let changed = true;
  while (changed) {
    changed = false;
    let anyEqHashSuspends = false;
    let anyEqHashEffPrompt = false;
    for (let i = 0; i < rt.eqHashCallees.length; i++) {
      const eh = rt.eqHashCallees[i];
      if (reachSet.has(eh)) {
        if (eh.canSuspend) anyEqHashSuspends = true;
        if (eh.mayEffPrompt) anyEqHashEffPrompt = true;
      }
    }
    let anyClosureSuspends = hasUnknownClosure;
    let anyClosureEffPrompt = hasUnknownClosure;
    for (let i = 0; i < closureTargets.length; i++) {
      const ct = closureTargets[i];
      if (ct.canSuspend && !(ct.localOnlyEffPerform && !ct.mayEffPrompt)) anyClosureSuspends = true;
      if (ct.mayEffPrompt) anyClosureEffPrompt = true;
    }
    for (let i = 0; i < reach.length; i++) {
      const fn = reach[i];
      if (!fn.canSuspend) {
        if ((fn.usesEqHash && anyEqHashSuspends) || (fn.usesClosures && anyClosureSuspends)) {
          fn.canSuspend = true;
          changed = true;
        } else {
          for (let ci = 0; ci < fn.directCallees.length; ci++) {
            if (fn.directCallees[ci].canSuspend) {
              fn.canSuspend = true;
              changed = true;
              break;
            }
          }
        }
      }
      if (!fn.mayEffPerform) {
        for (let ci = 0; ci < fn.directCallees.length; ci++) {
          if (fn.directCallees[ci].mayEffPerform) {
            fn.mayEffPerform = true;
            fn.localOnlyEffPerform = false;
            changed = true;
            break;
          }
        }
      }
      if (!fn.mayEffPrompt) {
        if ((fn.usesEqHash && anyEqHashEffPrompt) || (fn.usesClosures && anyClosureEffPrompt)) {
          fn.mayEffPrompt = true;
          fn.mayEff = true;
          changed = true;
        } else {
          for (let ci = 0; ci < fn.directCallees.length; ci++) {
            if (fn.directCallees[ci].mayEffPrompt) {
              fn.mayEffPrompt = true;
              fn.mayEff = true;
              changed = true;
              break;
            }
          }
        }
      }
    }
  }
  // Decode step terminators ONLY for reachable functions & reset vmCode so call specializations update.
  for (let i = 0; i < reach.length; i++) {
    const fn = reach[i];
    if (rootNames !== null && !fn.termsDecoded) decodeFnTerms(rt.stepDecoder, fn);
    fn.vmCode = null;
    fn.vmAux = null;
    fn.vmBig = null;
    fn.vmSites = null;
  }
}

export function ensureVmOps(rt, fn) {
  if (fn.vmCode !== null) return fn.vmCode;
  if (!fn.termsDecoded) decodeFnTerms(rt.stepDecoder, fn);
  const sites = fn.sites;
  const terms = fn.terms;
  const n = sites.length;
  const slotCount = fn.slotCount;

  let hasRecover = false;
  const isTarget = new Uint8Array(n);
  isTarget[fn.entry] = 1;
  const edgeWritten = new Uint8Array(slotCount);
  for (let i = 0; i < fn.params.length; i++) edgeWritten[fn.params[i]] = 1;
  for (let ei = 0; ei < fn.edges.length; ei++) {
    const dst = fn.edges[ei][0];
    for (let j = 0; j < dst.length; j++) edgeWritten[dst[j]] = 1;
  }
  const useCount = new Int32Array(slotCount);
  // Non-negative counts become -1 only for proven non-escaping byte views.
  const byteReads = new Int32Array(slotCount);
  const cellCand = new Uint8Array(slotCount);
  const cellBad = new Uint8Array(slotCount);
  const litDefCount = new Int32Array(slotCount);
  const litBigInt = new Array(slotCount);

  for (let pc = 0; pc < n; pc++) {
    const s = sites[pc];
    if (s === null) {
      const t = terms[pc];
      if (t.k === TERM_GOTO) { isTarget[t.target] = 1; }
      else if (t.k === TERM_BRANCH) {
        useCount[t.slot]++; cellBad[t.slot] = 1;
        isTarget[t.yesTarget] = 1; isTarget[t.noTarget] = 1;
      } else if (t.k === TERM_SWITCH) {
        useCount[t.slot]++; cellBad[t.slot] = 1;
        isTarget[t.otherTarget] = 1;
        for (let ci = 0; ci < t.cases.length; ci += 3) isTarget[t.cases[ci + 2]] = 1;
      } else if (t.k === TERM_RETURN) {
        useCount[t.slot]++; cellBad[t.slot] = 1;
      }
      continue;
    }
    if (s.opId === OP_RECOVER_ENTER || s.opId === OP_RECOVER_EXIT ||
        s.opId === OP_DEFER_PUSH || s.opId === OP_DEFER_RUN) {
      hasRecover = true;
      if (s.opId === OP_RECOVER_ENTER && Array.isArray(s.imm)) {
        if (s.imm[0] >= 0 && s.imm[0] < n) isTarget[s.imm[0]] = 1;
        if (s.imm[1] >= 0 && s.imm[1] < slotCount) {
          edgeWritten[s.imm[1]] = 1;
          cellBad[s.imm[1]] = 1;
        }
      }
    }
    if (s.opId === OP_CELL_NEW) cellCand[s.dst] = 1;
    if (s.opId === OP_LIT && typeof s.aux === "bigint" && !edgeWritten[s.dst]) {
      litDefCount[s.dst]++;
      litBigInt[s.dst] = s.aux;
    } else {
      litDefCount[s.dst] = 2;
    }
    if (s.opId === OP_FIELD_LEN || s.opId === OP_COLL_LEN || s.opId === OP_COLL_BYTE_AT ||
        (s.opId === OP_INDEX && s.ty === "Int")) {
      byteReads[s.a0]++;
    }
    const sargs = s.args;
    for (let ai = 0; ai < sargs.length; ai++) {
      const arg = sargs[ai];
      useCount[arg]++;
      if (!((s.opId === OP_CELL_GET || s.opId === OP_CELL_SET) && ai === 0)) {
        cellBad[arg] = 1;
      }
    }
  }
  for (let ei = 0; ei < fn.edges.length; ei++) {
    const src = fn.edges[ei][1];
    for (let j = 0; j < src.length; j++) { useCount[src[j]]++; cellBad[src[j]] = 1; }
  }
  const promoCell = new Uint8Array(slotCount);
  if (!hasRecover) {
    for (let s = 0; s < slotCount; s++) {
      if (cellCand[s] && !cellBad[s] && !edgeWritten[s]) promoCell[s] = 1;
    }
  }
  const isConstBig = s => s >= 0 && litDefCount[s] === 1 && !edgeWritten[s];

  // Uses include returns, control-flow edges and every argument position.
  // A byte view must never reach a call, a slice or an escaping value.
  if (!hasRecover) {
    for (const site of sites) {
      if (site?.opId === OP_STR_BYTES && !edgeWritten[site.dst] &&
          byteReads[site.dst] > 0 && byteReads[site.dst] === useCount[site.dst]) {
        byteReads[site.dst] = -1;
      }
    }
  }
  const rawOp = new Int32Array(n);
  const rawD = new Int32Array(n);
  const rawA = new Int32Array(n);
  const rawB = new Int32Array(n);
  const rawAux = makePacked(n, null);
  const rawBig = makePacked(n, 0n);
  const rawSite = makePacked(n, null);
  const dead = new Uint8Array(n);

  for (let pc = 0; pc < n; pc++) {
    const s = sites[pc];
    rawSite[pc] = s;
    if (s === null) {
      const t = terms[pc];
      if (t.k === TERM_GOTO) {
        rawOp[pc] = OP_TERM_GOTO; rawD[pc] = t.target; rawA[pc] = t.edge;
      } else if (t.k === TERM_BRANCH) {
        rawOp[pc] = OP_TERM_BRANCH; rawD[pc] = t.yesTarget; rawA[pc] = t.slot; rawB[pc] = t.noTarget;
        rawAux[pc] = (t.yesEdge >= 0 || t.noEdge >= 0) ? [t.yesEdge, t.noEdge] : null;
      } else if (t.k === TERM_SWITCH) {
        rawOp[pc] = OP_TERM_SWITCH; rawD[pc] = t.otherTarget; rawA[pc] = t.slot; rawB[pc] = t.otherEdge;
        rawAux[pc] = t.cases.slice();
      } else if (t.k === TERM_RETURN) {
        rawOp[pc] = OP_TERM_RETURN; rawA[pc] = t.slot;
      } else {
        rawOp[pc] = OP_TERM_UNREACHABLE;
      }
      continue;
    }
    let opId = s.opId;
    let d = s.dst, a0 = s.a0, a1 = s.a1;
    let aux = s;
    let big = 0n;
    if (opId === OP_COLL_POP) s.discard = !hasRecover && useCount[d] === 0;
    if (opId === OP_STR_BYTES && byteReads[d] === -1) {
      opId = OP_STR_BYTE_VIEW;
    } else if (byteReads[a0] === -1 && (opId === OP_COLL_BYTE_AT || opId === OP_INDEX)) {
      opId = OP_BYTE_VIEW_AT;
    } else if (byteReads[a0] === -1 && (opId === OP_FIELD_LEN || opId === OP_COLL_LEN)) {
      opId = OP_BYTE_VIEW_LEN;
    } else if (opId === OP_LIT) {
      aux = s.aux;
    } else if (opId === OP_CELL_NEW && promoCell[s.dst]) {
      opId = OP_LOCAL_CELL_NEW;
    } else if (opId === OP_CELL_GET && promoCell[s.a0]) {
      opId = OP_LOCAL_CELL_GET;
    } else if (opId === OP_CELL_SET && promoCell[s.a0]) {
      opId = OP_LOCAL_CELL_SET;
    } else if (opId === OP_RECOVER_ENTER) {
      a0 = s.imm[0];
      a1 = s.imm[1];
    } else if (opId === OP_PAYLOAD || opId === OP_TUPLE_GET) {
      a1 = s.imm;
    } else if (opId === OP_TAG_IS) {
      aux = s.imm;
    } else if (opId === OP_VARIANT_1 || opId === OP_VARIANT_2 || opId === OP_VARIANT_3) {
      aux = { owner: s.vOwner, tag: s.vTag, a2: s.a2 };
    } else if (opId === OP_COLL_SYNC && s.imm === "insert") {
      opId = OP_COLL_INSERT_PRIM;
      s.discard = !hasRecover && useCount[d] === 0;
      aux = s;
    } else if (opId === OP_COLL_SYNC && s.imm === "remove") {
      s.discard = !hasRecover && useCount[d] === 0;
    } else if (opId === OP_CALL_DIRECT && s.aux && s.argc === s.aux.params.length) {
      const callee = s.aux;
      if (callee.fastExec) {
        opId = OP_CALL_DIRECT_FAST;
        aux = s;
      } else {
        if (!callee.termsDecoded) decodeFnTerms(rt.stepDecoder, callee);
        if (!callee.canSuspend && callee.terms !== null) {
          opId = OP_CALL_DIRECT_VM;
          const cp = callee.params;
          aux = {
            callee, argc: s.argc, args: s.args, a2: s.a2, at: s.at,
            cparams: cp, p0: cp.length > 0 ? cp[0] : -1, p1: cp.length > 1 ? cp[1] : -1, p2: cp.length > 2 ? cp[2] : -1,
          };
        }
      }
    } else if (s.argc === 2 && isConstBig(s.a1)) {
      const k = litBigInt[s.a1];
      if (opId === OP_BIN_INT_ADD) { opId = OP_BIN_INT_ADD_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_INT_SUB) { opId = OP_BIN_INT_SUB_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_BIT_AND) { opId = OP_BIN_BIT_AND_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_BIT_XOR) { opId = OP_BIN_BIT_XOR_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_LT) { opId = OP_BIN_LT_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_LE) { opId = OP_BIN_LE_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_GT) { opId = OP_BIN_GT_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_GE) { opId = OP_BIN_GE_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_EQ) { opId = OP_BIN_EQ_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_NE) { opId = OP_BIN_NE_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_INT_WRAP_ADD) { opId = OP_INT_WRAP_ADD_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_INT_WRAP_SUB) { opId = OP_INT_WRAP_SUB_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_INT_WRAP_MUL) { opId = OP_INT_WRAP_MUL_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_SHL && k >= 0n && k <= 63n) { opId = OP_BIN_SHL_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_SHR && k >= 0n && k <= 63n) { opId = OP_BIN_SHR_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_BIN_USHR && k >= 0n && k <= 63n) { opId = OP_BIN_USHR_K; big = k; useCount[s.a1]--; }
      else if (opId === OP_COLL_PUSH_BYTE && k >= 0n && k <= 255n) {
        opId = OP_COLL_PUSH_BYTE_K; a1 = Number(k); useCount[s.a1]--;
      }
    }
    rawOp[pc] = opId; rawD[pc] = d; rawA[pc] = a0; rawB[pc] = a1; rawAux[pc] = aux; rawBig[pc] = big;
  }

  if (!hasRecover) {
    // Eliminate dead OP_LITs first so fusion passes see adjacent live ops across folded immediates.
    // Also eliminate dead OP_LITs at jump targets by propagating isTarget to the next instruction
    // (pcMap[pc] naturally maps to the next live instruction in the same basic block).
    for (let pc = 0; pc < n; pc++) {
      if (!dead[pc] && rawOp[pc] === OP_LIT && useCount[rawD[pc]] === 0) {
        if (!isTarget[pc]) {
          dead[pc] = 1;
        } else if (pc + 1 < n) {
          dead[pc] = 1;
          isTarget[pc + 1] = 1;
        }
      }
    }
    const nextLiveSameBlock = i => {
      while (i < n && dead[i]) {
        if (isTarget[i]) return n;
        i++;
      }
      return (i < n && !isTarget[i]) ? i : n;
    };
    for (let pc = 0; pc + 1 < n; pc++) {
      if (dead[pc]) continue;
      const p1 = nextLiveSameBlock(pc + 1);
      if (p1 >= n) continue;
      // Fuse String_op("runes") followed by .len into OP_STR_RUNE_LEN (zero List[Rune] alloc!).
      if (rawOp[pc] === OP_STRING_OP && rawSite[pc] && rawSite[pc].imm === "runes" &&
          (rawOp[p1] === OP_FIELD_LEN || rawOp[p1] === OP_COLL_LEN) &&
          rawA[p1] === rawD[pc] && useCount[rawD[pc]] === 1) {
        rawOp[pc] = OP_STR_RUNE_LEN;
        rawD[pc] = rawD[p1];
        dead[p1] = 1;
        continue;
      }
      // Fuse Evidence_make("$Show") + Call_witness("show") -> OP_SHOW_SCALAR
      if (rawOp[pc] === OP_EVIDENCE_MAKE && rawOp[p1] === OP_CALL_WITNESS &&
          rawSite[pc] && rawSite[p1] && rawSite[p1].imm === "show" &&
          rawA[p1] === rawD[pc] && useCount[rawD[pc]] === 1 &&
          !rt.functions.has(rawSite[pc].imm + ".show")) {
        rawOp[pc] = OP_SHOW_SCALAR;
        rawD[pc] = rawD[p1];
        rawA[pc] = rawB[p1];
        dead[p1] = 1;
        continue;
      }
      // Fuse 1-element List_make([s]) + Collection_op("join") -> copy s
      if (rawOp[pc] === OP_LIST_MAKE && rawOp[p1] === OP_COLL_SYNC &&
          rawSite[pc] && rawSite[pc].argc === 1 && rawSite[p1] && rawSite[p1].imm === "join" &&
          rawA[p1] === rawD[pc] && useCount[rawD[pc]] === 1) {
        rawOp[pc] = OP_LOCAL_CELL_GET;
        rawD[pc] = rawD[p1];
        dead[p1] = 1;
        continue;
      }
      if (rawOp[p1] === OP_LIT && !isTarget[p1]) {
        const p2 = nextLiveSameBlock(p1 + 1);
        if (p2 < n && rawOp[p2] === OP_TERM_BRANCH && rawA[p2] === rawD[pc] && useCount[rawD[pc]] === 1 &&
            rawD[p1] !== rawD[pc] && rawD[p1] !== rawA[pc] && rawD[p1] !== rawB[pc]) {
          const cmpOp = rawOp[pc];
          if (cmpOp === OP_BIN_LT || cmpOp === OP_BIN_LE_K || cmpOp === OP_BIN_LT_K || cmpOp === OP_BIN_GT_K || cmpOp === OP_BIN_EQ_K || cmpOp === OP_TAG_IS) {
            // Swap side-effect-free OP_LIT ahead of compare so compare + branch fuse!
            const lD = rawD[p1], lA = rawA[p1], lB = rawB[p1], lAux = rawAux[p1], lBig = rawBig[p1], lSite = rawSite[p1];
            rawOp[p1] = rawOp[pc]; rawD[p1] = rawD[pc]; rawA[p1] = rawA[pc]; rawB[p1] = rawB[pc];
            rawAux[p1] = rawAux[pc]; rawBig[p1] = rawBig[pc]; rawSite[p1] = rawSite[pc];
            rawOp[pc] = OP_LIT; rawD[pc] = lD; rawA[pc] = lA; rawB[pc] = lB;
            rawAux[pc] = lAux; rawBig[pc] = lBig; rawSite[pc] = lSite;
            continue;
          }
        }
      }
      if (rawOp[p1] !== OP_TERM_BRANCH) continue;
      const dst = rawD[pc];
      if (rawA[p1] !== dst || useCount[dst] !== 1) continue;
      const op = rawOp[pc];
      const eb = rawAux[p1];
      if (eb === null) {
        if (op === OP_BIN_LE_K) rawOp[pc] = OP_BR_LE_K;
        else if (op === OP_BIN_LT_K) rawOp[pc] = OP_BR_LT_K;
        else if (op === OP_BIN_GT_K) rawOp[pc] = OP_BR_GT_K;
        else if (op === OP_BIN_EQ_K) rawOp[pc] = OP_BR_EQ_K;
        else if (op === OP_TAG_IS) rawOp[pc] = OP_BR_TAG;
        else if (op === OP_BIN_LT) {
          rawOp[pc] = OP_BR_LT;
          rawAux[pc] = [rawD[p1], rawB[p1]];
          dead[p1] = 1;
          continue;
        } else continue;
        rawD[pc] = rawD[p1];
        rawB[pc] = rawB[p1];
        dead[p1] = 1;
      } else if (op === OP_BIN_EQ_K) {
        rawOp[pc] = OP_BR_EQ_K_EDGE;
        rawD[pc] = rawD[p1];
        rawB[pc] = rawB[p1];
        rawAux[pc] = eb;
        dead[p1] = 1;
      } else if (op === OP_BIN_LT) {
        rawOp[pc] = OP_BR_LT_EDGE;
        rawAux[pc] = [rawD[p1], rawB[p1], eb[0], eb[1]];
        dead[p1] = 1;
      }
    }
    for (let pc = 0; pc + 2 < n; pc++) {
      // Fuse LOCAL_CELL_GET(cell) + BIN_INT_ADD_K(k) + LOCAL_CELL_SET(cell) -> OP_LOCAL_CELL_ADD_K
      if (dead[pc] || rawOp[pc] !== OP_LOCAL_CELL_GET) continue;
      const p1 = nextLiveSameBlock(pc + 1);
      if (p1 >= n || rawOp[p1] !== OP_BIN_INT_ADD_K) continue;
      const p2 = nextLiveSameBlock(p1 + 1);
      if (p2 >= n || rawOp[p2] !== OP_LOCAL_CELL_SET) continue;
      if (rawA[p1] === rawD[pc] && useCount[rawD[pc]] === 1 &&
          rawA[p2] === rawA[pc] && rawB[p2] === rawD[p1] && useCount[rawD[p1]] === 1) {
        rawOp[pc] = OP_LOCAL_CELL_ADD_K;
        rawD[pc] = rawD[p2];
        rawBig[pc] = rawBig[p1];
        rawSite[pc] = rawSite[p1];
        dead[p1] = 1;
        dead[p2] = 1;
      }
    }
    // Forward single-use LOCAL_CELL_GET(cell) directly into the immediately following live op (sync VM only).
    if (!fn.canSuspend) for (let pc = n - 2; pc >= 0; pc--) {
      if (dead[pc] || rawOp[pc] !== OP_LOCAL_CELL_GET) continue;
      const tmp = rawD[pc];
      if (useCount[tmp] !== 1) continue;
      const p1 = nextLiveSameBlock(pc + 1);
      if (p1 >= n) continue;
      const mode = CELL_FWD_MODE[rawOp[p1]];
      if (!mode) continue;
      const cell = rawA[pc];
      if (mode === 1) {
        if (rawA[p1] === tmp) { rawA[p1] = cell; dead[pc] = 1; }
      } else if (mode === 2) {
        if (rawA[p1] === tmp) { rawA[p1] = cell; dead[pc] = 1; }
        else if (rawB[p1] === tmp) { rawB[p1] = cell; dead[pc] = 1; }
      } else {
        const argc = rawAux[p1].argc;
        if (argc === 1 && rawA[p1] === tmp) { rawA[p1] = cell; dead[pc] = 1; }
        else if (argc === 2) {
          if (rawA[p1] === tmp) { rawA[p1] = cell; dead[pc] = 1; }
          else if (rawB[p1] === tmp) { rawB[p1] = cell; dead[pc] = 1; }
        }
      }
    }
    // Eliminate fallthrough no-edge GOTOs pointing directly to the next live instruction!
    for (let pc = 0; pc < n; pc++) {
      if (!dead[pc] && rawOp[pc] === OP_TERM_GOTO && rawA[pc] < 0) {
        let nxt = pc + 1;
        while (nxt < n && dead[nxt]) nxt++;
        if (rawD[pc] === nxt) dead[pc] = 1;
      }
    }
  }

  const pcMap = new Int32Array(n);
  let outLen = 0;
  if (hasRecover) {
    for (let pc = 0; pc < n; pc++) pcMap[pc] = pc * 4;
    outLen = n;
  } else {
    for (let pc = 0; pc < n; pc++) {
      pcMap[pc] = outLen * 4;
      if (!dead[pc]) outLen++;
    }
  }
  const resolveT = t => {
    if (hasRecover) return pcMap[t];
    let cur = t;
    for (let step = 0; step < 8; step++) {
      if (cur < n && !dead[cur] && rawOp[cur] === OP_TERM_GOTO && rawA[cur] < 0 && rawD[cur] !== cur) {
        cur = rawD[cur];
      } else break;
    }
    return pcMap[cur];
  };

  const code = new Int32Array(outLen * 4);
  const auxArr = makePacked(outLen, null);
  const bigArr = makePacked(outLen, 0n);
  const callArr = makePacked(outLen, null);
  const schemaArr = makePacked(outLen, null);
  const siteArr = makePacked(outLen, null);
  let idx = 0;
  for (let pc = 0; pc < n; pc++) {
    if (!hasRecover && dead[pc]) continue;
    const op = rawOp[pc];
    let d = rawD[pc], a = rawA[pc], b = rawB[pc], ax = rawAux[pc];
    if (op === OP_TERM_GOTO) d = resolveT(d);
    else if (op === OP_TERM_BRANCH || op === OP_BR_LE_K || op === OP_BR_LT_K || op === OP_BR_GT_K || op === OP_BR_EQ_K || op === OP_BR_EQ_K_EDGE || op === OP_BR_TAG) {
      d = resolveT(d); b = resolveT(b);
    } else if (op === OP_BR_LT) {
      ax = [resolveT(ax[0]), resolveT(ax[1])];
    } else if (op === OP_BR_LT_EDGE) {
      ax = [resolveT(ax[0]), resolveT(ax[1]), ax[2], ax[3]];
    } else if (op === OP_TERM_SWITCH) {
      d = resolveT(d);
      for (let ci = 0; ci < ax.length; ci += 3) ax[ci + 2] = resolveT(ax[ci + 2]);
    } else if (op === OP_RECOVER_ENTER) {
      a = pcMap[a];
    }
    if (op === OP_FIELD_GET) { b = -1; ax = null; }
    const p = idx * 4;
    code[p] = op; code[p + 1] = d; code[p + 2] = a; code[p + 3] = b;
    if (op === OP_CALL_DIRECT_VM) {
      callArr[idx] = ax;
    } else {
      auxArr[idx] = ax;
    }
    bigArr[idx] = rawBig[pc];
    siteArr[idx] = rawSite[pc];
    idx++;
  }
  let chanAwait = null;
  if (fn.canSuspend) {
    let hasChan = false;
    for (let cp = 0; cp + 7 < code.length; cp += 4) {
      const cop = code[cp];
      if ((cop === OP_CHAN_SEND || cop === OP_CHAN_RECV) &&
          code[cp + 4] === OP_ASYNC_AWAIT && code[cp + 6] === code[cp + 1] &&
          code[cp + 5] >= 0 && code[cp + 5] < fn.slotCount) {
        hasChan = true;
        break;
      }
    }
    if (hasChan) {
      const tgts = new Set();
      tgts.add(pcMap[fn.entry]);
      for (let tp = 0; tp < code.length; tp += 4) {
        const top = code[tp], td = code[tp + 1], ta1 = code[tp + 3], tq = tp >> 2;
        if (top === OP_TERM_GOTO) tgts.add(td);
        else if (top === OP_TERM_BRANCH || top === OP_BR_LE_K || top === OP_BR_LT_K ||
                 top === OP_BR_GT_K || top === OP_BR_EQ_K || top === OP_BR_EQ_K_EDGE ||
                 top === OP_BR_TAG) { tgts.add(td); tgts.add(ta1); }
        else if (top === OP_BR_LT || top === OP_BR_LT_EDGE) {
          const ts = auxArr[tq];
          tgts.add(ts[0]); tgts.add(ts[1]);
        } else if (top === OP_TERM_SWITCH) {
          const cs = auxArr[tq];
          for (let ci = 0; ci < cs.length; ci += 3) tgts.add(cs[ci + 2]);
          tgts.add(td);
        } else if (top === OP_RECOVER_ENTER) {
          tgts.add(code[tp + 2]);
        }
      }
      chanAwait = new Uint8Array(code.length >> 2);
      for (let cp = 0; cp + 7 < code.length; cp += 4) {
        const cop = code[cp];
        if ((cop === OP_CHAN_SEND || cop === OP_CHAN_RECV) &&
            !tgts.has(cp + 4) && code[cp + 4] === OP_ASYNC_AWAIT &&
            code[cp + 6] === code[cp + 1] &&
            code[cp + 5] >= 0 && code[cp + 5] < fn.slotCount) {
          chanAwait[cp >> 2] = 1;
        }
      }
    }
  }
  let hasLoop = false;
  for (let lp = 0; lp < code.length; lp += 4) {
    const lop = code[lp], ld = code[lp + 1], la1 = code[lp + 3], lq = lp >> 2;
    if (lop === OP_TERM_GOTO) { if (ld <= lp) { hasLoop = true; break; } }
    else if (lop === OP_TERM_BRANCH || lop === OP_BR_LE_K || lop === OP_BR_LT_K ||
             lop === OP_BR_GT_K || lop === OP_BR_EQ_K || lop === OP_BR_EQ_K_EDGE ||
             lop === OP_BR_TAG) { if (ld <= lp || la1 <= lp) { hasLoop = true; break; } }
    else if (lop === OP_BR_LT || lop === OP_BR_LT_EDGE) {
      const ts = auxArr[lq];
      if (ts[0] <= lp || ts[1] <= lp) { hasLoop = true; break; }
    } else if (lop === OP_TERM_SWITCH) {
      if (ld <= lp) { hasLoop = true; break; }
      const cs = auxArr[lq];
      for (let ci = 0; ci < cs.length; ci += 3) {
        if (cs[ci + 2] <= lp) { hasLoop = true; break; }
      }
      if (hasLoop) break;
    }
  }
  fn.hasLoop = hasLoop;
  fn.vmCode = code;
  fn.vmChanAwait = chanAwait;
  fn.vmAux = auxArr;
  fn.vmBig = bigArr;
  fn.vmCall = callArr;
  fn.vmSchema = schemaArr;
  fn.vmSites = siteArr;
  fn.vmEntry = pcMap[fn.entry];
  return code;
}

export function compileSyncVmFn(rt, fn) {
  try {
    return buildSyncVmFn(rt, fn);
  } catch (_err) {
    fn._jit = null;
    return null;
  }
}

export function buildSyncVmFn(rt, fn) {
  // Startup-only kill switch: checked when compiling (cached _jit is not re-checked on hot calls).
  if (typeof process !== "undefined" && process.env && process.env.KEEL_WASM_NO_JIT === "1") { fn._jit = null; return null; }
  if (fn.canSuspend) { fn._jit = null; return null; }
  const syncJitEnv = initSyncJitEnv();
  const code = fn.vmCode || ensureVmOps(rt, fn);
  const aux = fn.vmAux, big = fn.vmBig, vcall = fn.vmCall, sites = fn.vmSites, edges = fn.edges;
  const len = code.length;
  if (len === 0 || len > 16384 || (len & 3) !== 0) { fn._jit = null; return null; }
  const slotCount = fn.slotCount;
  if (!Number.isInteger(slotCount) || slotCount < 0 || slotCount > 4096) { fn._jit = null; return null; }
  const params = fn.params;
  const paramSet = new Set();
  for (let i = 0; i < params.length; i++) {
    const ps = params[i];
    if (!Number.isInteger(ps) || ps < 0 || ps >= slotCount || paramSet.has(ps)) { fn._jit = null; return null; }
    paramSet.add(ps);
  }
  const validTarget = (t) => Number.isInteger(t) && t >= 0 && t < len && (t & 3) === 0;
  const targets = new Set();
  if (!validTarget(fn.vmEntry)) { fn._jit = null; return null; }
  targets.add(fn.vmEntry);
  let needsDispatch = fn.vmEntry !== 0;
  let hasGuards = false;
  const recoverSlots = new Set();
  for (let p = 0; p < len; p += 4) {
    const op = code[p], d = code[p + 1], a0 = code[p + 2], a1 = code[p + 3], q = p >> 2;
    if (op === OP_RECOVER_ENTER) {
      if (!validTarget(a0) || !Number.isInteger(a1) || a1 < 0 || a1 >= slotCount) {
        fn._jit = null;
        return null;
      }
      targets.add(a0);
      recoverSlots.add(a1);
      hasGuards = true;
      needsDispatch = true;
    } else if (op === OP_RECOVER_EXIT || op === OP_DEFER_PUSH || op === OP_DEFER_RUN) {
      hasGuards = true;
    } else if (op === OP_TERM_GOTO) {
      if (!validTarget(d)) { fn._jit = null; return null; }
      targets.add(d);
      if (d !== p + 4) needsDispatch = true;
    } else if (op === OP_TERM_BRANCH || op === OP_BR_LE_K || op === OP_BR_LT_K || op === OP_BR_GT_K ||
               op === OP_BR_EQ_K || op === OP_BR_EQ_K_EDGE || op === OP_BR_TAG) {
      if (!validTarget(d) || !validTarget(a1)) { fn._jit = null; return null; }
      targets.add(d); targets.add(a1); needsDispatch = true;
    } else if (op === OP_BR_LT || op === OP_BR_LT_EDGE) {
      const ts = aux[q];
      if (!validTarget(ts[0]) || !validTarget(ts[1])) { fn._jit = null; return null; }
      targets.add(ts[0]); targets.add(ts[1]); needsDispatch = true;
    } else if (op === OP_TERM_SWITCH) {
      const cs = aux[q];
      for (let ci = 0; ci < cs.length; ci += 3) {
        if (!validTarget(cs[ci + 2])) { fn._jit = null; return null; }
        targets.add(cs[ci + 2]);
      }
      if (!validTarget(d)) { fn._jit = null; return null; }
      targets.add(d); needsDispatch = true;
    }
  }
  const usedSlots = new Set(paramSet);
  const R = (idx) => {
    if (!Number.isInteger(idx) || idx < 0 || idx >= slotCount) throw new Error("invalid slot index");
    usedSlots.add(idx);
    return `r${idx}`;
  };
  let edgeCopies = 0;
  const MAX_JIT_EDGE_COPIES = 16384;
  const emitEdge = (edgeIdx) => {
    if (edgeIdx < 0) return "";
    const pair = edges[edgeIdx];
    const dst = pair[0], src = pair[1], n = dst.length;
    if (n === 0) return "";
    edgeCopies += n;
    if (edgeCopies > MAX_JIT_EDGE_COPIES) throw new Error("JIT edge expansion budget exceeded");
    if (n === 1) return `${R(dst[0])}=${R(src[0])};`;
    let tmp = "", assign = "";
    for (let i = 0; i < n; i++) {
      tmp += (i === 0 ? "const " : ",") + `_t${i}=${R(src[i])}`;
      assign += `${R(dst[i])}=_t${i};`;
    }
    return `{${tmp};${assign}}`;
  };
  const needBig = (qi) => {
    if (!big || typeof big[qi] !== "bigint") throw new Error("missing bigint immediate");
    return `(${big[qi].toString()}n)`;
  };
  let needsSlowSlots = false;
  const emitSlow = (op, q, d, a0, a1, unboxOpt = false) => {
    needsSlowSlots = true;
    const site = sites[q];
    const sync = new Set();
    const addOpnd = (k) => { if (Number.isInteger(k) && k >= 0 && k < slotCount) sync.add(k); };
    addOpnd(a0);
    addOpnd(a1);
    if (site) {
      addOpnd(site.a2);
      if (site.args) {
        for (let i = 0; i < site.args.length; i++) addOpnd(site.args[i]);
      }
    }
    let prep = `if(!_s)_s=E.ensureJitSlots(rt,sp,${slotCount});`;
    for (const k of sync) prep += `_s[${k}]=${R(k)};`;
    const callExpr = `E.callSlowOp(rt,sp,${op},sites[${q}],_s,${a0},${a1},big[${q}],depth)`;
    if (unboxOpt) return `{${prep}const _opt=${callExpr};${R(d)}=_opt.tag==="Some"?_opt.a0:undefined;}`;
    return `{${prep}${R(d)}=${callExpr};}`;
  };
  // Sync JIT Option SROA + unboxed Byte SMI + single-def BigInt tracking (zero extra pass).
  const unboxedOpt = new Set();
  const unboxedByte = new Set();
  const knownBig = new Uint8Array(slotCount);
  const knownByte = new Uint8Array(slotCount);
  if (!hasGuards) {
    const defCnt = new Int32Array(slotCount);
    const badOpt = new Uint8Array(slotCount);
    const badByte = new Uint8Array(slotCount);
    const hasTag = new Uint8Array(slotCount);
    for (const ps of paramSet) { badOpt[ps] = 1; badByte[ps] = 1; }
    for (let ei = 0; ei < edges.length; ei++) {
      const dst = edges[ei][0], src = edges[ei][1];
      for (let j = 0; j < dst.length; j++) if (dst[j] < slotCount) { badOpt[dst[j]] = 1; badByte[dst[j]] = 1; defCnt[dst[j]] += 2; }
      for (let j = 0; j < src.length; j++) if (src[j] < slotCount) { badOpt[src[j]] = 1; badByte[src[j]] = 1; }
    }
    const markBad = (k) => { if (k >= 0 && k < slotCount) badOpt[k] = 1; };
    const markBadB = (k) => { if (k >= 0 && k < slotCount) badByte[k] = 1; };
    const isSafeBigK = (v) => v >= -9007199254740991n && v <= 9007199254740991n;
    for (let p = 0; p < len; p += 4) {
      const op = code[p], d = code[p + 1], a0 = code[p + 2], a1 = code[p + 3], q = p >> 2;
      if (op === OP_TERM_GOTO || op === OP_TERM_UNREACHABLE) continue;
      if (op === OP_BR_LE_K || op === OP_BR_LT_K || op === OP_BR_GT_K || op === OP_BR_EQ_K) {
        markBad(a0);
        if (!isSafeBigK(big[q])) markBadB(a0);
        continue;
      }
      if (op === OP_TERM_BRANCH || op === OP_TERM_RETURN || op === OP_TERM_SWITCH || op === OP_BR_EQ_K_EDGE) {
        markBad(a0); markBadB(a0); continue;
      }
      if (op === OP_BR_LT || op === OP_BR_LT_EDGE) { markBad(a0); markBad(a1); markBadB(a0); markBadB(a1); continue; }
      if (op === OP_BR_TAG) {
        markBadB(a0);
        if (aux[q] === "Some" || aux[q] === "None") { if (a0 >= 0 && a0 < slotCount) hasTag[a0] = 1; }
        else markBad(a0);
        continue;
      }
      const site = sites[q];
      if (d >= 0 && d < slotCount) {
        defCnt[d]++;
        const isCand = op === OP_COLL_GET_LIST || op === OP_COLL_POP ||
          (op === OP_COLL_SYNC && site && site.imm === "remove");
        if (!isCand) badOpt[d] = 1;
        if (op === OP_BYTE_VIEW_AT || op === OP_COLL_BYTE_AT) { knownByte[d] = 1; knownBig[d] = 1; }
        else {
          badByte[d] = 1;
          if (op === OP_FIELD_LEN || op === OP_COLL_LEN || op === OP_BYTE_VIEW_LEN || op === OP_STR_RUNE_LEN ||
              op === OP_BIN_INT_ADD_K || op === OP_BIN_INT_SUB_K || op === OP_INT_WRAP_ADD_K ||
              op === OP_INT_WRAP_SUB_K || op === OP_INT_WRAP_MUL_K || op === OP_INT_WRAP_ADD ||
              op === OP_INT_WRAP_SUB || op === OP_INT_WRAP_MUL || op === OP_BIN_SHL_K || op === OP_BIN_SHR_K ||
              op === OP_BIN_USHR_K || (op === OP_LIT && typeof aux[q] === "bigint")) { knownBig[d] = 1; }
        }
      }
      if (op === OP_LOCAL_CELL_SET || op === OP_LOCAL_CELL_ADD_K) {
        if (a0 >= 0 && a0 < slotCount) { defCnt[a0]++; badOpt[a0] = 1; badByte[a0] = 1; }
      }
      if (op === OP_PAYLOAD_0) { markBadB(a0); continue; }
      if (op === OP_TAG_IS && site && (site.imm === "Some" || site.imm === "None")) {
        markBadB(a0);
        if (a0 >= 0 && a0 < slotCount) hasTag[a0] = 1;
        continue;
      }
      if (op === OP_COLL_PUSH_BYTE) { markBad(a0); markBad(a1); markBadB(a0); continue; }
      if (op === OP_BIN_EQ_K || op === OP_BIN_NE_K || op === OP_BIN_LT_K || op === OP_BIN_LE_K || op === OP_BIN_GT_K || op === OP_BIN_GE_K) {
        markBad(a0);
        if (!isSafeBigK(big[q])) markBadB(a0);
        continue;
      }
      if (site && site.args) { for (let ai = 0; ai < site.args.length; ai++) { markBad(site.args[ai]); markBadB(site.args[ai]); } }
      if (site && Number.isInteger(site.a2)) markBadB(site.a2);
      if (op !== OP_LIT && op !== OP_CONST_GET && op !== OP_COLL_NEW && op !== OP_IO_OP &&
          !(op === OP_BUILDER_NEW && (!site || site.argc === 0))) {
        markBad(a0); markBadB(a0);
        if (op !== OP_TUPLE_GET && op !== OP_PAYLOAD && op !== OP_COLL_PUSH_BYTE_K &&
            op !== OP_BIN_INT_ADD_K && op !== OP_BIN_INT_SUB_K && op !== OP_BIN_BIT_AND_K &&
            op !== OP_BIN_BIT_XOR_K && op !== OP_BIN_LT_K && op !== OP_BIN_LE_K &&
            op !== OP_BIN_GT_K && op !== OP_BIN_GE_K && op !== OP_BIN_EQ_K && op !== OP_BIN_NE_K &&
            op !== OP_INT_WRAP_ADD_K && op !== OP_INT_WRAP_SUB_K && op !== OP_INT_WRAP_MUL_K &&
            op !== OP_BIN_SHL_K && op !== OP_BIN_SHR_K && op !== OP_BIN_USHR_K &&
            op !== OP_LOCAL_CELL_ADD_K && op !== OP_FIELD_GET && op !== OP_FIELD_LEN &&
            op !== OP_COLL_LEN && op !== OP_STR_RUNE_LEN && op !== OP_BYTE_VIEW_LEN &&
            op !== OP_STR_BYTES && op !== OP_STR_TO_STRING && op !== OP_STR_BYTE_VIEW &&
            op !== OP_SHOW_SCALAR && op !== OP_LOCAL_CELL_GET && op !== OP_LOCAL_CELL_NEW &&
            op !== OP_COLL_POP) { markBad(a1); markBadB(a1); }
      }
    }
    for (let s = 0; s < slotCount; s++) {
      if (defCnt[s] !== 1 || paramSet.has(s)) { knownBig[s] = 0; knownByte[s] = 0; }
      else {
        if (!badOpt[s] && hasTag[s]) unboxedOpt.add(s);
        if (!badByte[s] && knownByte[s]) { unboxedByte.add(s); knownBig[s] = 0; }
      }
    }
  }
  const emitBranch = (condExpr, yesT, noT, nextP) => {
    if (noT === nextP) return `if(${condExpr}){pc=${yesT};continue L;}`;
    if (yesT === nextP) return `if(!(${condExpr})){pc=${noT};continue L;}`;
    if (curCasePc >= 0 && yesT === curCasePc) return `if(${condExpr}){pc=${yesT};continue L;}pc=${noT};continue L;`;
    if (curCasePc >= 0 && noT === curCasePc) return `if(!(${condExpr})){pc=${noT};continue L;}pc=${yesT};continue L;`;
    return `pc=${condExpr}?${yesT}:${noT};continue L;`;
  };
  const emitLtBranch = (qi, la0, la1, yesT, noT, nextP) => {
    if (knownBig[la0] || knownBig[la1]) return emitBranch(`${R(la0)}<${R(la1)}`, yesT, noT, nextP);
    const cond = `((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va<vb:E.binary(sites[${qi}].at,"<",va,vb))`;
    return `{const va=${R(la0)},vb=${R(la1)};${emitBranch(cond, yesT, noT, nextP)}}`;
  };
  const relExpr = (q, d, a0, a1, opSym) =>
    (knownBig[a0] || knownBig[a1])
      ? `${R(d)}=${R(a0)}${opSym}${R(a1)};`
      : `{const va=${R(a0)},vb=${R(a1)};${R(d)}=((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va${opSym}vb:E.binary(sites[${q}].at,${JSON.stringify(opSym)},va,vb));}`;
  const emitSimpleTail = (targetPc, nextP, lim) => {
    if (lim < 0 || targetPc < 0 || targetPc >= len) return null;
    let cur = targetPc, out = "";
    for (let step = 0; step < 4 && cur < len; step++) {
      const cop = code[cur], cd = code[cur + 1], ca0 = code[cur + 2], ca1 = code[cur + 3], cq = cur >> 2;
      if (cop === OP_INT_WRAP_ADD_K) { out += `${R(cd)}=BigInt.asIntN(64,${R(ca0)}+${needBig(cq)});`; cur += 4; }
      else if (cop === OP_BIN_INT_ADD_K) { out += `{const r=${R(ca0)}+${needBig(cq)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${cq}].at);${R(cd)}=r;}`; cur += 4; }
      else if (cop === OP_LOCAL_CELL_SET) { out += `${R(ca0)}=${R(ca1)};${R(cd)}=E.unit;`; cur += 4; }
      else if (cop === OP_LOCAL_CELL_ADD_K) { out += `{const r=${R(ca0)}+${needBig(cq)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${cq}].at);${R(ca0)}=r;${R(cd)}=E.unit;}`; cur += 4; }
      else if (cop === OP_COLL_PUSH_BYTE && knownByte[ca1]) { out += `{const va=${R(ca0)},v=va.k==="builder"?va.value:E.contents(va),u=v.used;if(u>=v.data.length)E.growByteBuilder(v,u+1);v.data[u]=${unboxedByte.has(ca1) ? R(ca1) : `Number(${R(ca1)})`};v.used=u+1;${R(cd)}=E.unit;}`; cur += 4; }
      else if (cop === OP_TERM_RETURN) { return out + `return ${R(ca0)};`; }
      else if (cop === OP_TERM_GOTO && ca0 < 0 && cd !== cur) {
        if (lim === 0) return out + (cd === nextP ? "" : `pc=${cd};continue L;`);
        const sub = emitSimpleTail(cd, nextP, lim - 1);
        return out + (sub !== null ? sub : (cd === nextP ? "" : `pc=${cd};continue L;`));
      } else if (cop === OP_BR_LT) {
        const ts = aux[cq];
        return out + emitLtBranch(cq, ca0, ca1, ts[0], ts[1], nextP);
      } else if (cop === OP_BR_LT_K || cop === OP_BR_LE_K || cop === OP_BR_GT_K) {
        const sym = cop === OP_BR_LT_K ? "<" : cop === OP_BR_LE_K ? "<=" : ">";
        const rhs = unboxedByte.has(ca0) ? Number(big[cq]) : needBig(cq);
        return out + emitBranch(`${R(ca0)}${sym}${rhs}`, cd, ca1, nextP);
      } else {
        return null;
      }
    }
    return null;
  };
  const decls = [];
  const body = [];
  let inCase = !needsDispatch;
  let curCasePc = -1, curCaseStart = -1;
  const finishCase = () => {
    if (curCasePc < 0 || curCaseStart < 0) return;
    const needle = `pc=${curCasePc};continue L;`;
    let found = false;
    for (let bi = curCaseStart; bi < body.length; bi++) {
      if (body[bi].includes(needle)) { found = true; break; }
    }
    if (found) {
      const repl = `continue _L${curCasePc};`;
      body[curCaseStart - 1] += `_L${curCasePc}:for(;;){`;
      for (let bi = curCaseStart; bi < body.length; bi++) {
        if (body[bi].includes(needle)) body[bi] = body[bi].replaceAll(needle, repl);
      }
      body.push(`break _L${curCasePc};}`);
    }
    curCasePc = -1; curCaseStart = -1;
  };
  if (hasGuards) {
    body.push(`const _g=[];`);
    if (recoverSlots.size > 0) {
      body.push(`let pc=${fn.vmEntry};O:for(;;){try{L:for(;;)switch(pc){`);
    } else if (needsDispatch) {
      body.push(`try{let pc=${fn.vmEntry};L:for(;;)switch(pc){`);
    } else {
      body.push(`try{`);
    }
  } else if (needsDispatch) {
    body.push(`let pc=${fn.vmEntry};L:for(;;)switch(pc){`);
  }
  for (let p = 0; p < len; p += 4) {
    const op = code[p], d = code[p + 1], a0 = code[p + 2], a1 = code[p + 3], q = p >> 2;
    if (needsDispatch && targets.has(p)) {
      finishCase();
      inCase = true;
      body.push(`case ${p}:`);
      curCasePc = p;
      curCaseStart = body.length;
    } else if (!inCase) {
      continue;
    }
    switch (op) {
      case OP_TERM_GOTO: {
        const e = emitEdge(a0);
        if (d === p + 4) { body.push(e); break; }
        const inl = emitSimpleTail(d, p + 4, 1);
        body.push(e + (inl !== null ? inl : `pc=${d};continue L;`));
        if (needsDispatch) inCase = false;
        break;
      }
      case OP_TERM_BRANCH: {
        const eb = aux[q];
        const e0 = eb !== null && eb[0] >= 0 ? emitEdge(eb[0]) : "";
        const e1 = eb !== null && eb[1] >= 0 ? emitEdge(eb[1]) : "";
        if (!e0 && !e1) body.push(emitBranch(R(a0), d, a1, p + 4));
        else body.push(`if(${R(a0)}){${e0}${d === p + 4 ? "" : `pc=${d};continue L;`}}else{${e1}${a1 === p + 4 ? "" : `pc=${a1};continue L;`}}`);
        break;
      }
      case OP_BR_LE_K: body.push(emitBranch(`${R(a0)}<=${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)}`, d, a1, p + 4)); break;
      case OP_BR_LT_K: body.push(emitBranch(`${R(a0)}<${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)}`, d, a1, p + 4)); break;
      case OP_BR_GT_K: body.push(emitBranch(`${R(a0)}>${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)}`, d, a1, p + 4)); break;
      case OP_BR_EQ_K: {
        // Collapse chains of OP_BR_EQ_K on the same register into a single JS switch.
        const isUb = unboxedByte.has(a0);
        const firstK = big[q];
        const cases = [[firstK, d]];
        const seenK = new Set([firstK]);
        let cur = a1;
        while (cur >= 0 && cur < len && code[cur] === OP_BR_EQ_K && code[cur + 2] === a0 && cases.length < 32) {
          const ck = big[cur >> 2];
          if (seenK.has(ck)) break;
          seenK.add(ck);
          cases.push([ck, code[cur + 1]]);
          cur = code[cur + 3];
        }
        if (cases.length >= 2) {
          let sw = `switch(${R(a0)}){`;
          for (let ci = 0; ci < cases.length; ci++) {
            const ct = cases[ci][1];
            const kv = isUb ? `${Number(cases[ci][0])}` : `${cases[ci][0].toString()}n`;
            sw += `case ${kv}:${ct === p + 4 ? "break;" : `pc=${ct};continue L;`}`;
          }
          const defInl = cur === p + 4 ? "break;" : (emitSimpleTail(cur, -1, 2) ?? `pc=${cur};continue L;`);
          sw += `default:${defInl}}`;
          body.push(sw);
        } else {
          body.push(emitBranch(`${R(a0)}===${isUb ? Number(firstK) : needBig(q)}`, d, a1, p + 4));
        }
        break;
      }
      case OP_BR_EQ_K_EDGE: { const eb = aux[q]; body.push(`if(${R(a0)}===${needBig(q)}){${emitEdge(eb[0])}${d === p + 4 ? "" : `pc=${d};continue L;`}}else{${emitEdge(eb[1])}${a1 === p + 4 ? "" : `pc=${a1};continue L;`}}`); break; }
      case OP_BR_LT: {
        const ts = aux[q];
        body.push(emitLtBranch(q, a0, a1, ts[0], ts[1], p + 4));
        break;
      }
      case OP_BR_LT_EDGE: { const ts = aux[q]; body.push(`{const va=${R(a0)},vb=${R(a1)};if((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va<vb:E.binary(sites[${q}].at,"<",va,vb)){${emitEdge(ts[2])}${ts[0] === p + 4 ? "" : `pc=${ts[0]};continue L;`}}else{${emitEdge(ts[3])}${ts[1] === p + 4 ? "" : `pc=${ts[1]};continue L;`}}}`); break; }
      case OP_BR_TAG: {
        if (unboxedOpt.has(a0)) {
          const tag = aux[q];
          let noT = a1;
          // Short-circuit redundant complementary None/Some check on unboxed Option!
          if (noT >= 0 && noT < len && code[noT] === OP_BR_TAG && code[noT + 2] === a0 &&
              aux[noT >> 2] === (tag === "Some" ? "None" : "Some")) {
            noT = code[noT + 1];
          }
          const cond = tag === "Some" ? `${R(a0)}!==undefined` : `${R(a0)}===undefined`;
          body.push(emitBranch(cond, d, noT, p + 4));
        } else {
          const firstT = aux[q];
          const cases = [[firstT, d]];
          const seenT = new Set([firstT]);
          let cur = a1;
          while (cur >= 0 && cur < len && code[cur] === OP_BR_TAG && code[cur + 2] === a0 && cases.length < 32) {
            const ct = aux[cur >> 2];
            if (seenT.has(ct)) break;
            seenT.add(ct);
            cases.push([ct, code[cur + 1]]);
            cur = code[cur + 3];
          }
          if (cases.length >= 2) {
            let sw = `switch(${R(a0)}.tag){`;
            for (let ci = 0; ci < cases.length; ci++) {
              const tgt = cases[ci][1];
              sw += `case ${JSON.stringify(cases[ci][0])}:${tgt === p + 4 ? "break;" : `pc=${tgt};continue L;`}`;
            }
            sw += `default:${cur === p + 4 ? "break;" : `pc=${cur};continue L;`}}`;
            body.push(sw);
          } else {
            body.push(emitBranch(`${R(a0)}.tag===${JSON.stringify(firstT)}`, d, a1, p + 4));
          }
        }
        break;
      }
      case OP_TERM_SWITCH: { const cs = aux[q]; let sw = `switch(${R(a0)}.tag){`; for (let ci = 0; ci < cs.length; ci += 3) { sw += `case ${JSON.stringify(cs[ci])}:${emitEdge(cs[ci + 1])}pc=${cs[ci + 2]};continue L;`; } sw += `default:${emitEdge(a1)}pc=${d};continue L;}`; body.push(sw); if (needsDispatch) inCase = false; break; }
      case OP_TERM_RETURN: body.push(`return ${R(a0)};`); if (needsDispatch) inCase = false; break;
      case OP_TERM_UNREACHABLE: body.push(`throw new Error("unreachable verified IR");`); if (needsDispatch) inCase = false; break;
      case OP_LIT: {
        const lv = aux[q];
        if (typeof lv === "bigint") body.push(`${R(d)}=${lv.toString()}n;`);
        else if (typeof lv === "boolean") body.push(`${R(d)}=${lv};`);
        else if (typeof lv === "number" && Number.isFinite(lv) && !Object.is(lv, -0)) body.push(`${R(d)}=${lv};`);
        else if (typeof lv === "string" && lv.length <= 64) body.push(`${R(d)}=${JSON.stringify(lv)};`);
        else if (lv === unit) body.push(`${R(d)}=E.unit;`);
        else body.push(`${R(d)}=aux[${q}];`);
        break;
      }
      case OP_CONST_GET: {
        const cname = JSON.stringify(sites[q].imm);
        body.push(`{const _cv=rt.constants.get(${cname});if(_cv!==undefined)${R(d)}=_cv;else${emitSlow(op, q, d, a0, a1)}}`);
        break;
      }
      case OP_LOCAL_CELL_NEW:
      case OP_LOCAL_CELL_GET: body.push(`${R(d)}=${R(a0)};`); break;
      case OP_LOCAL_CELL_SET: body.push(`${R(a0)}=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_GUARD_GET: body.push(`${R(d)}=${R(a0)}.mutex.value;`); break;
      case OP_GUARD_SET: body.push(`${R(a0)}.mutex.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_ATOMIC_NEW: body.push(`${R(d)}={k:"atomic",value:${R(a0)}};`); break;
      case OP_ATOMIC_LOAD: body.push(`${R(d)}=${R(a0)}.value;`); break;
      case OP_ATOMIC_STORE: body.push(`${R(a0)}.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_ATOMIC_FETCH_ADD: body.push(`{const va=${R(a0)},old=va.value,r=old+${R(a1)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);va.value=r;${R(d)}=old;}`); break;
      case OP_ATOMIC_CAS: body.push(`{const va=${R(a0)},old=va.value;if(old!==${R(a1)})${R(d)}=E.err(old);else{va.value=${R(sites[q].a2)};${R(d)}=E.ok(old);}}`); break;
      case OP_LOCAL_CELL_ADD_K: body.push(`{const r=${R(a0)}+${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(a0)}=r;${R(d)}=E.unit;}`); break;
      case OP_PAYLOAD_0:
        if (unboxedOpt.has(a0)) body.push(`${R(d)}=${R(a0)};`);
        else body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a0;}`);
        break;
      case OP_PAYLOAD_1: body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a1;}`); break;
      case OP_PAYLOAD_2: body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a2;}`); break;
      case OP_TUPLE_GET: body.push(`${R(d)}=${R(a0)}.items[${a1}];`); break;
      case OP_BIN_INT_ADD: body.push(`{const va=${R(a0)},vb=${R(a1)};if(typeof va==="bigint"){const r=va+vb;if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}else ${R(d)}=va+vb;}`); break;
      case OP_BIN_INT_SUB: body.push(`{const va=${R(a0)},vb=${R(a1)};if(typeof va==="bigint"){const r=va-vb;if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}else ${R(d)}=va-vb;}`); break;
      case OP_BIN_DIV: body.push(`{const _a=${R(a0)},_b=${R(a1)};if(typeof _a==="bigint"){if(_b===0n)throw new E.Panic("division by zero",sites[${q}].at);const _r=_a/_b;if(_r<E.I64_MIN||_r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=_r;}else ${R(d)}=_a/_b;}`); break;
      case OP_BIN_INT_ADD_K: body.push(`{const r=${R(a0)}+${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}`); break;
      case OP_BIN_INT_SUB_K: body.push(`{const r=${R(a0)}-${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}`); break;
      case OP_BIN_EQ_K: body.push(`${R(d)}=${R(a0)}===${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_NE_K: body.push(`${R(d)}=${R(a0)}!==${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_LT_K: body.push(`${R(d)}=${R(a0)}<${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_LE_K: body.push(`${R(d)}=${R(a0)}<=${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_GT_K: body.push(`${R(d)}=${R(a0)}>${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_GE_K: body.push(`${R(d)}=${R(a0)}>=${unboxedByte.has(a0) ? Number(big[q]) : needBig(q)};`); break;
      case OP_BIN_LT: body.push(relExpr(q, d, a0, a1, "<")); break;
      case OP_BIN_LE: body.push(relExpr(q, d, a0, a1, "<=")); break;
      case OP_BIN_GT: body.push(relExpr(q, d, a0, a1, ">")); break;
      case OP_BIN_GE: body.push(relExpr(q, d, a0, a1, ">=")); break;
      case OP_BIN_BIT_AND: body.push(`${R(d)}=${R(a0)}&${R(a1)};`); break;
      case OP_BIN_BIT_OR: body.push(`${R(d)}=${R(a0)}|${R(a1)};`); break;
      case OP_BIN_BIT_XOR: body.push(`${R(d)}=${R(a0)}^${R(a1)};`); break;
      case OP_BIN_BIT_AND_K: body.push(`${R(d)}=${R(a0)}&${needBig(q)};`); break;
      case OP_BIN_BIT_XOR_K: body.push(`${R(d)}=${R(a0)}^${needBig(q)};`); break;
      case OP_BIN_SHL_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}<<${needBig(q)});`); break;
      case OP_BIN_SHR_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}>>${needBig(q)});`); break;
      case OP_BIN_USHR_K: body.push(`${R(d)}=BigInt.asIntN(64,BigInt.asUintN(64,${R(a0)})>>${needBig(q)});`); break;
      case OP_BIN_EQ: body.push(`{const _eq=E.equalSync(${R(a0)},${R(a1)});if(_eq!==null)${R(d)}=_eq;else${emitSlow(op, q, d, a0, a1)}}`); break;
      case OP_BIN_NE: body.push(`{const _eq=E.equalSync(${R(a0)},${R(a1)});if(_eq!==null)${R(d)}=!_eq;else${emitSlow(op, q, d, a0, a1)}}`); break;
      case OP_INT_WRAP_ADD_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}+${needBig(q)});`); break;
      case OP_INT_WRAP_SUB_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}-${needBig(q)});`); break;
      case OP_INT_WRAP_MUL_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}*${needBig(q)});`); break;
      case OP_INT_WRAP_ADD: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}+${R(a1)});`); break;
      case OP_INT_WRAP_SUB: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}-${R(a1)});`); break;
      case OP_INT_WRAP_MUL: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}*${R(a1)});`); break;
      case OP_INT_WRAP_SHL: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}<<(${R(a1)}&63n));`); break;
      case OP_INT_WRAP_SHR: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}>>(${R(a1)}&63n));`); break;
      case OP_INT_WRAP_USHR: body.push(`${R(d)}=BigInt.asIntN(64,BigInt.asUintN(64,${R(a0)})>>(${R(a1)}&63n));`); break;
      case OP_INT_TO_FLOAT: body.push(`${R(d)}=Number(${R(a0)});`); break;
      case OP_BIN_SHL: body.push(`{const vb=${R(a1)};if(vb<0n||vb>63n)throw new E.Panic("shift count out of range",sites[${q}].at);${R(d)}=BigInt.asIntN(64,${R(a0)}<<vb);}`); break;
      case OP_BIN_SHR: body.push(`{const vb=${R(a1)};if(vb<0n||vb>63n)throw new E.Panic("shift count out of range",sites[${q}].at);${R(d)}=BigInt.asIntN(64,${R(a0)}>>vb);}`); break;
      case OP_BIN_USHR: body.push(`{const vb=${R(a1)};if(vb<0n||vb>63n)throw new E.Panic("shift count out of range",sites[${q}].at);${R(d)}=BigInt.asIntN(64,BigInt.asUintN(64,${R(a0)})>>vb);}`); break;
      case OP_CELL_NEW: body.push(`${R(d)}={k:"cell",value:${R(a0)}};`); break;
      case OP_CELL_GET: body.push(`${R(d)}=${R(a0)}.value;`); break;
      case OP_CELL_SET: body.push(`${R(a0)}.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_TUPLE_MAKE: { const elems = Array.from(sites[q].args, (sl) => R(sl)).join(","); body.push(`${R(d)}=E.tuple([${elems}]);`); break; }
      case OP_CONSTRUCT: { const elems = Array.from(sites[q].args, (sl) => R(sl)).join(","); body.push(`{const sc=sites[${q}].aux;${R(d)}={k:sc.kind,owner:sc.name,schema:sc,vals:[${elems}]};}`); break; }
      case OP_SLICE_BORROW: body.push(`${R(d)}=E.slice(sites[${q}].at,E.contents(${R(a0)}),${R(a1)},true);`); break;
      case OP_STRING_OP: {
        const sop = sites[q].imm;
        if (sop === "concat") body.push(`${R(d)}=${R(a0)}+${R(a1)};`);
        else if (sop === "push_slice") body.push(`{E.appendBytes(E.contents(${R(a0)}),${R(a1)}.data);${R(d)}=E.unit;}`);
        else if (sop === "write_int") body.push(`{const _h=${R(a0)};_h.value=E.fnvTagInt64(_h.value,3,${R(a1)});${R(d)}=E.unit;}`);
        else if (sop === "write_bytes") body.push(`{const _h=${R(a0)};_h.value=E.writeData(_h.value,0x42,${R(a1)}.data);${R(d)}=E.unit;}`);
        else body.push(emitSlow(op, q, d, a0, a1));
        break;
      }
      case OP_VARIANT_1: { const vi = aux[q]; body.push(`${R(d)}=new E.Variant(${JSON.stringify(vi.owner)},${JSON.stringify(vi.tag)},1,${R(a0)},undefined,undefined,null);`); break; }
      case OP_VARIANT_2: { const vi = aux[q]; body.push(`${R(d)}=new E.Variant(${JSON.stringify(vi.owner)},${JSON.stringify(vi.tag)},2,${R(a0)},${R(a1)},undefined,null);`); break; }
      case OP_VARIANT_3: { const vi = aux[q]; body.push(`${R(d)}=new E.Variant(${JSON.stringify(vi.owner)},${JSON.stringify(vi.tag)},3,${R(a0)},${R(a1)},${R(vi.a2)},null);`); break; }
      case OP_BUILDER_NEW: { const site = sites[q]; body.push(`${R(d)}=E.newBuilder(${site.argc > 0 ? R(a0) : "undefined"},sites[${q}].aux);`); break; }
      case OP_BUILDER_FREEZE: body.push(`{const ba=${R(a0)},bv=ba.k==="builder"&&ba.value!==undefined?ba.value:E.contents(ba);ba.value=undefined;${R(d)}=bv.k==="byte_builder"?E.freezeByteBuilder(bv):bv;}`); break;
      case OP_STR_BYTES: body.push(`${R(d)}=E.stringToBytesFast(${R(a0)});`); break;
      case OP_STR_TO_STRING: body.push(`${R(d)}=E.bytesToStringFast(E.contents(${R(a0)}).data);`); break;
      case OP_STR_BYTE_VIEW: body.push(`${R(d)}=E.stringByteView(${R(a0)});`); break;
      case OP_BYTE_VIEW_LEN: body.push(`{const _n=${R(a0)}.length;${R(d)}=_n<256?E.BYTE_BIG[_n]:BigInt(_n);}`); break;
      case OP_BYTE_VIEW_AT: body.push(`{const _v=${R(a0)},_i=${R(a1)};if(_i<0n||_i>=_v.length)throw new E.Panic("index out of bounds",sites[${q}].at);const _bv=typeof _v==="string"?_v.charCodeAt(Number(_i)):_v[Number(_i)];${R(d)}=${unboxedByte.has(d) ? "_bv" : "E.BYTE_BIG[_bv]"};}`); break;
      case OP_STR_RUNE_LEN: body.push(`{const _n=E.countRunes(${R(a0)});${R(d)}=_n<256?E.BYTE_BIG[_n]:BigInt(_n);}`); break;
      case OP_SHOW_SCALAR: body.push(`{const sv=${R(a0)};${R(d)}=typeof sv==="bigint"?sv.toString():E.scalarString(sv);}`); break;
      case OP_COLL_NEW: body.push(`${R(d)}=E.newCollection(sites[${q}].ty);`); break;
      case OP_COLL_LEN: body.push(`{const _n=E.length(E.contents(${R(a0)}));${R(d)}=_n<256?E.BYTE_BIG[_n]:BigInt(_n);}`); break;
      case OP_COLL_POP:
        if (unboxedOpt.has(d)) {
          body.push(`{const va=${R(a0)},_it=(va.k==="mutable"||va.k==="builder"?va.value:va).items;if(_it.length){${R(d)}=_it.pop();if(va.k==="mutable")++va.version;}else ${R(d)}=undefined;}`);
        } else {
          body.push(`${R(d)}=E.popList(${R(a0)},sites[${q}].discard);`);
        }
        break;
      case OP_COLL_PUSH: body.push(`{const va=${R(a0)};(va.k==="builder"||va.k==="mutable"?va.value:va).items.push(${R(a1)});if(va.k==="mutable")++va.version;${R(d)}=E.unit;}`); break;
      case OP_COLL_PUSH_BYTE:
        if (knownByte[a1]) {
          body.push(`{const va=${R(a0)},v=va.k==="builder"?va.value:E.contents(va),u=v.used;if(u>=v.data.length)E.growByteBuilder(v,u+1);v.data[u]=${unboxedByte.has(a1) ? R(a1) : `Number(${R(a1)})`};v.used=u+1;${R(d)}=E.unit;}`);
        } else {
          body.push(`{const va=${R(a0)},vb=${R(a1)},v=va.k==="builder"?va.value:E.contents(va);if(vb<0n||vb>255n)throw new E.Panic("byte out of range",sites[${q}].at);const u=v.used;if(u>=v.data.length)E.growByteBuilder(v,u+1);v.data[u]=Number(vb);v.used=u+1;${R(d)}=E.unit;}`);
        }
        break;
      case OP_COLL_PUSH_BYTE_K: body.push(`{const va=${R(a0)},v=va.k==="builder"?va.value:E.contents(va),u=v.used;if(u>=v.data.length)E.growByteBuilder(v,u+1);v.data[u]=${a1};v.used=u+1;${R(d)}=E.unit;}`); break;
      case OP_STR_PUSH: body.push(`{const va=${R(a0)};E.pushStringFast(va.k==="builder"?va.value:E.contents(va),${R(a1)});${R(d)}=E.unit;}`); break;
      case OP_COLL_BYTE_AT: body.push(`{const va=${R(a0)},vb=${R(a1)},v=va.k==="bytes"?va:E.contents(va),ln=v.k==="byte_builder"?v.used:v.data.length;if(vb<0n||vb>=ln)throw new E.Panic("index out of bounds",sites[${q}].at);const _bv=v.data[Number(vb)];${R(d)}=${unboxedByte.has(d) ? "_bv" : "E.BYTE_BIG[_bv]"};}`); break;
      case OP_COLL_GET_LIST:
        if (unboxedOpt.has(d)) {
          body.push(`{const va=${R(a0)},vb=${R(a1)},v=va.k==="mutable"?va.value:(va.k==="list"||va.k==="map"?va:E.contents(va));if(v.k==="list")${R(d)}=vb>=0n&&vb<v.items.length?v.items[Number(vb)]:undefined;else{const _tb=typeof vb;${R(d)}=(_tb==="string"||_tb==="bigint"||_tb==="boolean")?(v.ordered===null&&v._base===null?v.prim.get(vb):E.tablePrimGetUnboxed(v,vb)):E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"get",va,vb,undefined,false,true);}}`);
        } else {
          body.push(`{const va=${R(a0)},vb=${R(a1)},v=va.k==="mutable"?va.value:(va.k==="list"||va.k==="map"?va:E.contents(va));if(v.k==="list")${R(d)}=vb>=0n&&vb<v.items.length?E.some(v.items[Number(vb)]):E.none;else{const _tb=typeof vb;${R(d)}=(_tb==="string"||_tb==="bigint"||_tb==="boolean")?E.tablePrimGetFromContents(v,vb):E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"get",va,vb,undefined,false,false);}}`);
        }
        break;
      case OP_COLL_INSERT_PRIM: {
        const site = sites[q];
        const valExpr = site.argc > 2 ? R(site.a2) : "undefined";
        const disc = !!site.discard;
        if (disc && site.argc === 3) {
          body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;if(_tb==="string"||_tb==="bigint"||_tb==="boolean"){const _v=va.value;if(_v!==undefined&&!_v.shared&&_v.ordered===null&&_v._base===null&&_v.k==="map"){_v.prim.set(vb,${valExpr});_v._entries=null;if(va.k==="mutable")++va.version;${R(d)}=E.unit;}else ${R(d)}=E.tablePrimInsertDirect(va,vb,${valExpr},true);}else ${R(d)}=E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"insert",va,vb,${valExpr},true,false);}`);
        } else if (disc && site.argc === 2) {
          body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;if(_tb==="string"||_tb==="bigint"||_tb==="boolean"){const _v=va.value;if(_v!==undefined&&!_v.shared&&_v.ordered===null&&_v._base===null&&_v.k==="set"){if(!_v.prim.has(vb)){_v.prim.set(vb,E.unit);_v._entries=null;if(va.k==="mutable")++va.version;}${R(d)}=E.unit;}else ${R(d)}=E.tablePrimInsertDirect(va,vb,undefined,true);}else ${R(d)}=E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"insert",va,vb,undefined,true,false);}`);
        } else {
          body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;${R(d)}=(_tb==="string"||_tb==="bigint"||_tb==="boolean")?E.tablePrimInsertDirect(va,vb,${valExpr},${disc}):E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"insert",va,vb,${valExpr},${disc},false);}`);
        }
        break;
      }
      case OP_COLL_SYNC: {
        const site = sites[q], sop = site.imm;
        if (sop === "entries") body.push(`{const va=${R(a0)};${R(d)}=E.tableEntries(va.k==="map"?va:va.k==="mutable"?va.value:E.contents(va));}`);
        else if (sop === "snapshot") body.push(`{const va=${R(a0)},v=va.k==="mutable"?va.value:E.contents(va);${R(d)}=v.k==="list"?E.list(v.items.slice()):E.snapshotTable(v);}`);
        else if (sop === "join") body.push(`${R(d)}=E.contents(${R(a0)}).items.join(${R(a1)});`);
        else if (sop === "remove") {
          if (unboxedOpt.has(d)) {
            body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;if(_tb==="string"||_tb==="bigint"||_tb==="boolean"){const _v=va.value;if(_v!==undefined&&!_v.shared&&_v.ordered===null&&_v._base===null&&_v.k==="map"){const _old=_v.prim.get(vb);if(_old!==undefined){_v.prim.delete(vb);_v._entries=null;if(va.k==="mutable")++va.version;}${R(d)}=_old;}else ${R(d)}=E.tablePrimRemoveUnboxed(va,vb);}else ${R(d)}=E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"remove",va,vb,undefined,false,true);}`);
          } else {
            body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;${R(d)}=(_tb==="string"||_tb==="bigint"||_tb==="boolean")?E.tablePrimRemoveDirect(va,vb,${!!site.discard}):E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"remove",va,vb,undefined,${!!site.discard},false);}`);
          }
        } else if (sop === "contains") {
          body.push(`{const va=${R(a0)},vb=${R(a1)},_tb=typeof vb;if(_tb==="string"||_tb==="bigint"||_tb==="boolean"){const _v=va.k==="mutable"?va.value:(va.k==="map"||va.k==="set"?va:E.contents(va));${R(d)}=_v.prim.has(vb)||(_v._base!==null&&_v._base.prim.has(vb));}else ${R(d)}=E.tableNonPrimOp(rt,sp,depth,sites[${q}].at,"contains",va,vb,undefined,false,false);}`);
        } else body.push(emitSlow(op, q, d, a0, a1));
        break;
      }
      case OP_FIELD_LEN: body.push(`{const va=${R(a0)},k=va.k;let nl;if(k==="bytes")nl=va.data.length;else if(k==="list")nl=va.items.length;else if(k==="map"||k==="set")nl=va.ordered===null?(va._base===null?va.prim.size:va._size):va.ordered.size;else{${R(d)}=E.field(sites[${q}].at,va,"len");nl=-1;}if(nl>=0)${R(d)}=nl<256?E.BYTE_BIG[nl]:BigInt(nl);}`); break;
      case OP_FIELD_GET: decls.push(`let _sc${q}=null,_si${q}=0;`); body.push(`{const va=${R(a0)};if(va.schema===_sc${q}&&_sc${q}!==null)${R(d)}=va.vals[_si${q}];else{const st=sites[${q}],v=(va.k==="class"||va.k==="record")?va:E.contents(va);if(v.k==="class"||v.k==="record"){const ix=v.schema.indexMap.get(st.imm);if(va===v){_sc${q}=v.schema;_si${q}=ix;}${R(d)}=v.vals[ix];}else ${R(d)}=E.fieldOther(st.at,v,st.imm);}}`); break;
      case OP_FIELD_SET: decls.push(`let _fc${q}=null,_fi${q}=0;`); body.push(`{const va=${R(a0)},vb=${R(a1)};if(va.k==="class"){if(va.schema!==_fc${q}){_fi${q}=va.schema.indexMap.get(sites[${q}].imm);_fc${q}=va.schema;}va.vals[_fi${q}]=vb;}else{const rec=E.contents(va),ix=rec.schema.indexMap.get(sites[${q}].imm),vs=rec.vals.slice();vs[ix]=vb;va.value={k:rec.k,owner:rec.owner,schema:rec.schema,vals:vs};}${R(d)}=E.unit;}`); break;
      case OP_CALL_DIRECT_FAST: {
        const site = sites[q], n = site.argc, fe = site.aux.fastExec;
        const argArr = n > 0 ? Array.from({ length: n }, (_, i) => R(site.args[i])).join(",") : "";
        decls.push(`const _cl${q}=sites[${q}].aux,_fe${q}=_cl${q}.fastExec;`);
        if (fe.isFastJ1J) {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const _fr=(rt.maxDepth>260&&nd<256)?E.callFastJ1J(rt,_fe${q},${R(a0)},nd):E.FAST_DEOPT_SENTINEL;${R(d)}=_fr!==E.FAST_DEOPT_SENTINEL?_fr:E.callSyncFallback(rt,sp,nd,sites[${q}].at,_cl${q},[${R(a0)}],1);}`);
        } else if (fe.isFastJ2J) {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const _fr=(rt.maxDepth>260&&nd<256)?E.callFastJ2J(rt,_fe${q},${R(a0)},${R(a1)},nd):E.FAST_DEOPT_SENTINEL;${R(d)}=_fr!==E.FAST_DEOPT_SENTINEL?_fr:E.callSyncFallback(rt,sp,nd,sites[${q}].at,_cl${q},[${R(a0)},${R(a1)}],2);}`);
        } else if (fe.isFastC1YJ) {
          const fnName = fe.ret === "U" ? "callFastC1YJ_U" : fe.ret === "J" ? "callFastC1YJ_J" : "callFastC1YJ_S";
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);let _fr=(rt.maxDepth>260&&nd<256)?E.${fnName}(rt,_fe${q},${R(a0)},nd):E.FAST_DEOPT_SENTINEL;if(_fr===E.FAST_DEOPT_SENTINEL&&rt.maxDepth>260&&nd<256)_fr=E.tryCallFast(rt,_fe${q},[${argArr}],nd);${R(d)}=_fr!==E.FAST_DEOPT_SENTINEL?_fr:E.callSyncFallback(rt,sp,nd,sites[${q}].at,_cl${q},[${argArr}],${n});}`);
        } else {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const _fr=(rt.maxDepth>260&&nd<256)?E.tryCallFast(rt,_fe${q},[${argArr}],nd):E.FAST_DEOPT_SENTINEL;${R(d)}=_fr!==E.FAST_DEOPT_SENTINEL?_fr:E.callSyncFallback(rt,sp,nd,sites[${q}].at,_cl${q},[${argArr}],${n});}`);
        }
        break;
      }
      case OP_CALL_DIRECT_VM: {
        const ci = vcall[q], n = ci.argc, sargs = ci.args;
        const passArgs = n > 0 ? Array.from({ length: n }, (_, i) => i === 0 ? R(a0) : i === 1 ? R(a1) : i === 2 ? R(ci.a2) : R(sargs[i])).join(",") : "";
        const callSuffix = n > 0 ? `,${passArgs}` : "";
        if (ci.callee === fn) {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",vcall[${q}].at);${R(d)}=nd<128?_self(rt,nd,sp+1${callSuffix}):E.callVmFallback(rt,sp,nd,vcall[${q}].at,fn,[${passArgs}],${n});}`);
        } else {
          decls.push(`const _cl${q}=vcall[${q}].callee;`);
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",vcall[${q}].at);let cj=nd<128?_cl${q}._jit:null;if(nd<128&&cj===undefined){if(!_cl${q}.vmCode)rt.ensureVmOps(_cl${q});if((_cl${q}._jitCalls=(_cl${q}._jitCalls||0)+1)>=(_cl${q}.hasLoop?1:32))cj=rt.compileSyncVmFn(_cl${q});}${R(d)}=cj?cj(rt,nd,sp+1${callSuffix}):E.callVmFallback(rt,sp,nd,vcall[${q}].at,_cl${q},[${passArgs}],${n});}`);
        }
        break;
      }
      case OP_TAG_IS:
        if (unboxedOpt.has(a0)) body.push(`${R(d)}=${R(a0)}${sites[q].imm === "Some" ? "!==undefined" : "===undefined"};`);
        else body.push(`${R(d)}=${R(a0)}.tag===${JSON.stringify(sites[q].imm)};`);
        break;
      case OP_UNARY: { const imm = sites[q].imm; if (imm === "!") body.push(`${R(d)}=!${R(a0)};`); else if (imm === "~") body.push(`${R(d)}=~${R(a0)};`); else body.push(emitSlow(op, q, d, a0, a1)); break; }
      case OP_BIN_OTHER: { const imm = sites[q].imm; if (imm === "&&") body.push(`${R(d)}=${R(a0)}&&${R(a1)};`); else if (imm === "||") body.push(`${R(d)}=${R(a0)}||${R(a1)};`); else if (imm === "*" || imm === "+" || imm === "-" || imm === "&" || imm === "|" || imm === "^" || imm === "%") { body.push(`${R(d)}=E.binary(sites[${q}].at,${JSON.stringify(imm)},${R(a0)},${R(a1)});`); } else { body.push(emitSlow(op, q, d, a0, a1)); } break; }
      case OP_INDEX:
        body.push(`{const _va=${R(a0)},_v=_va.k==="list"||_va.k==="bytes"?_va:E.contents(_va),_b=${R(a1)};if(typeof _b==="bigint"&&_v.k==="list"){if(_b<0n||_b>=_v.items.length)throw new E.Panic("index out of bounds",sites[${q}].at);${R(d)}=_v.items[Number(_b)];}else if(typeof _b==="bigint"&&_v.k==="bytes"){if(_b<0n||_b>=_v.data.length)throw new E.Panic("index out of bounds",sites[${q}].at);${R(d)}=E.BYTE_BIG[_v.data[Number(_b)]];}else${emitSlow(op, q, d, a0, a1)}}`);
        break;
      case OP_LIST_MAKE: { const elems = Array.from(sites[q].args, (sl) => R(sl)).join(","); body.push(`${R(d)}=E.list([${elems}]);`); break; }
      case OP_CLOSURE_MAKE: { const caps = Array.from(sites[q].args, (sl) => R(sl)).join(","); body.push(`${R(d)}=E.closure(sites[${q}].imm,[${caps}]);`); break; }
      case OP_BIN_REM: body.push(`{const _a=${R(a0)},_b=${R(a1)};if(typeof _a==="bigint"){if(_b===0n)throw new E.Panic("division by zero",sites[${q}].at);const _r=_a%_b;if(_r<E.I64_MIN||_r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=_r;}else ${R(d)}=_a%_b;}`); break;
      case OP_BIN_INT_MUL: body.push(`{const _a=${R(a0)},_b=${R(a1)};if(typeof _a==="bigint"){const _r=_a*_b;if(_r<E.I64_MIN||_r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=_r;}else ${R(d)}=_a*_b;}`); break;
      case OP_RECOVER_ENTER:
        decls.push(`const _rh${q}={k:"recover",pc:${a0},slot:${a1}};`);
        R(a1);
        body.push(`_g.push(_rh${q});${R(d)}=E.unit;`);
        break;
      case OP_RECOVER_EXIT: body.push(`_g.pop();${R(d)}=E.unit;`); break;
      case OP_DEFER_PUSH: body.push(`_g.push(${R(a0)});${R(d)}=E.unit;`); break;
      case OP_DEFER_RUN:
        body.push(`{const _cb=_g.pop();let _cf=_cb._fn;if(_cf===undefined)_cf=_cb._fn=rt.functions.get(_cb.name);if(!_cf||_cf.canSuspend)throw new Error("unexpected suspending defer in sync JIT");rt.scheduler.noImplicitYield++;const _caps=_cb.captures,_cln=_caps.length;try{let _cj=depth<128?_cf._jit:null;if(depth<128&&_cj===undefined){if(!_cf.vmCode)rt.ensureVmOps(_cf);if((_cf._jitCalls=(_cf._jitCalls||0)+1)>=(_cf.hasLoop?1:32))_cj=rt.compileSyncVmFn(_cf);}if(_cj){if(_cln===0)_cj(rt,depth,sp+1);else if(_cln===1)_cj(rt,depth,sp+1,_caps[0]);else if(_cln===2)_cj(rt,depth,sp+1,_caps[0],_caps[1]);else _cj(rt,depth,sp+1,..._caps);}else E.callSyncFallback(rt,sp,depth,sites[${q}].at,_cf,_caps,_cln);}finally{rt.scheduler.noImplicitYield--;}${R(d)}=E.unit;}`);
        break;
      case OP_CALL_INDIRECT: {
        const site = sites[q], sargs = site.args, restLen = site.argc - 1;
        const restList = [];
        for (let i = 0; i < restLen; i++) restList.push(R(sargs[1 + i]));
        const restComma = restLen > 0 ? `,${restList.join(",")}` : "";
        const copyCa = restList.map((expr, i) => `ca[cln+${i}]=${expr};`).join("");
        const directFast = restLen === 1
          ? `if(cln===0&&fe.isFastJ1J){const _fr=E.callFastJ1J(rt,fe,${restList[0]},nd);if(_fr!==E.FAST_DEOPT_SENTINEL){${R(d)}=_fr;_done=true;}}else `
          : (restLen === 2
            ? `if(cln===0&&fe.isFastJ2J){const _fr=E.callFastJ2J(rt,fe,${restList[0]},${restList[1]},nd);if(_fr!==E.FAST_DEOPT_SENTINEL){${R(d)}=_fr;_done=true;}}else `
            : "");
        body.push(`{const st=sites[${q}],va=${R(a0)};let cl=va._fn;if(cl===undefined){cl=rt.functions.get(va.name);if(!cl)E.diagnostic("E_RUNTIME","unknown function "+va.name,"call",st.at);va._fn=cl;}if(cl.mayEffPerform)throw new E.Panic("missing lexical effect handler",st.at);const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",st.at);const caps=va.captures,cln=caps.length,tot=cln+${restLen};if(tot!==cl.params.length)E.diagnostic("E_RUNTIME","wrong number of arguments for "+va.name,"call",st.at);let _done=false;if(cl.fastExec&&rt.maxDepth>260&&nd<256){const fe=cl.fastExec;${directFast}{const ca=new Array(tot);for(let i=0;i<cln;i++)ca[i]=caps[i];${copyCa}const _fr=E.tryCallFast(rt,fe,ca,nd);if(_fr!==E.FAST_DEOPT_SENTINEL){${R(d)}=_fr;_done=true;}}}if(!_done&&!cl.canSuspend&&nd<128){let cj=cl._jit;if(cj===undefined){if(!cl.vmCode)rt.ensureVmOps(cl);if((cl._jitCalls=(cl._jitCalls||0)+1)>=(cl.hasLoop?1:32))cj=rt.compileSyncVmFn(cl);}if(cj){if(cln===0)${R(d)}=cj(rt,nd,sp+1${restComma});else if(cln===1)${R(d)}=cj(rt,nd,sp+1,caps[0]${restComma});else if(cln===2)${R(d)}=cj(rt,nd,sp+1,caps[0],caps[1]${restComma});else ${R(d)}=cj(rt,nd,sp+1,...caps${restComma});_done=true;}}if(!_done){const ca=new Array(tot);for(let i=0;i<cln;i++)ca[i]=caps[i];${copyCa}${R(d)}=E.callSyncFallback(rt,sp,nd,st.at,cl,ca,tot);}}`);
        break;
      }
      default: body.push(emitSlow(op, q, d, a0, a1)); break;
    }
  }
  finishCase();
  if (needsDispatch) body.push(`default:throw new Error("invalid compiled VM program counter");}`);
  else body.push(`throw new Error("compiled VM fell off end");`);
  if (hasGuards) {
    let recBranch = "";
    if (recoverSlots.size > 0) {
      const rSlots = Array.from(recoverSlots);
      const assignRec = rSlots.length === 1
        ? `${R(rSlots[0])}=_fail;`
        : rSlots.map((s, idx) => `${idx === 0 ? "if" : "else if"}(_gi.slot===${s})${R(s)}=_fail;`).join("");
      recBranch = `if(_gi.k==="recover"){${assignRec}pc=_gi.pc;_fail=null;continue O;}`;
    }
    const closeOuter = recoverSlots.size > 0 ? "}" : "";
    body.push(`}catch(_e){if(!(_e instanceof E.Panic))throw _e;let _fail=_e;while(_g.length>0){const _gi=_g.pop();${recBranch}let _cf=_gi._fn;if(_cf===undefined)_cf=_gi._fn=rt.functions.get(_gi.name);if(!_cf||_cf.canSuspend)throw new Error("unexpected suspending defer in sync JIT");rt.scheduler.noImplicitYield++;try{E.callSyncFallback(rt,sp,depth,_fail.at,_cf,_gi.captures,_gi.captures.length);}catch(_ce){if(!(_ce instanceof E.Panic))throw _ce;_fail=new E.Panic(_fail.message,_fail.at,_fail.suppressed.concat([[_ce.message,_ce.at]],_ce.suppressed));}finally{rt.scheduler.noImplicitYield--;}}throw _fail;}${closeOuter}`);
  }
  const paramNames = Array.from(params, (ps) => `r${ps}`);
  const localNames = [];
  for (const k of usedSlots) {
    if (!paramSet.has(k)) localNames.push(`r${k}`);
  }
  const localDecl = (localNames.length ? `let ${localNames.join(",")};` : "") + (needsSlowSlots ? "let _s=null;" : "");
  const sig = paramNames.length ? `rt,depth,sp,${paramNames.join(",")}` : "rt,depth,sp";
  const srcCode = `"use strict";const aux=fn.vmAux,big=fn.vmBig,sites=fn.vmSites,vcall=fn.vmCall;${decls.join("")}return function _self(${sig}){${localDecl}${body.join("")}};`;
  const compiled = new Function("E", "fn", srcCode)(syncJitEnv, fn);
  fn._jit = compiled;
  return compiled;
}

export function compileAsyncVmFn(rt, fn) {
  try {
    return buildAsyncVmFn(rt, fn);
  } catch (_err) {
    fn._asyncJit = null;
    return null;
  }
}

export function buildAsyncVmFn(rt, fn) {
  if (typeof process !== "undefined" && process.env && process.env.KEEL_WASM_NO_JIT === "1") { fn._asyncJit = null; return null; }
  const syncJitEnv = initSyncJitEnv();
  const code = fn.vmCode || ensureVmOps(rt, fn);
  const aux = fn.vmAux, big = fn.vmBig, vcall = fn.vmCall, sites = fn.vmSites, edges = fn.edges;
  const len = code.length;
  if (len === 0 || len > 16384 || (len & 3) !== 0) { fn._asyncJit = null; return null; }
  const slotCount = fn.slotCount;
  if (!Number.isInteger(slotCount) || slotCount < 0 || slotCount > 4096) { fn._asyncJit = null; return null; }
  const params = fn.params;
  const paramSet = new Set();
  for (let i = 0; i < params.length; i++) {
    const ps = params[i];
    if (!Number.isInteger(ps) || ps < 0 || ps >= slotCount || paramSet.has(ps)) { fn._asyncJit = null; return null; }
    paramSet.add(ps);
  }
  const validTarget = (t) => Number.isInteger(t) && t >= 0 && t < len && (t & 3) === 0;
  const targets = new Set();
  if (!validTarget(fn.vmEntry)) { fn._asyncJit = null; return null; }
  targets.add(fn.vmEntry);
  let needsDispatch = fn.vmEntry !== 0;
  let hasGuards = false;
  const recoverSlots = new Set();
  for (let p = 0; p < len; p += 4) {
    const op = code[p], d = code[p + 1], a0 = code[p + 2], a1 = code[p + 3], q = p >> 2;
    if (op === OP_RECOVER_ENTER) {
      if (!validTarget(a0) || !Number.isInteger(a1) || a1 < 0 || a1 >= slotCount) {
        fn._asyncJit = null;
        return null;
      }
      targets.add(a0);
      recoverSlots.add(a1);
      hasGuards = true;
      needsDispatch = true;
    } else if (op === OP_RECOVER_EXIT || op === OP_DEFER_PUSH || op === OP_DEFER_RUN) {
      hasGuards = true;
    } else if (op === OP_TERM_GOTO) {
      if (!validTarget(d)) { fn._asyncJit = null; return null; }
      targets.add(d);
      if (d !== p + 4) needsDispatch = true;
    } else if (op === OP_TERM_BRANCH || op === OP_BR_LE_K || op === OP_BR_LT_K || op === OP_BR_GT_K ||
               op === OP_BR_EQ_K || op === OP_BR_EQ_K_EDGE || op === OP_BR_TAG) {
      if (!validTarget(d) || !validTarget(a1)) { fn._asyncJit = null; return null; }
      targets.add(d); targets.add(a1); needsDispatch = true;
    } else if (op === OP_BR_LT || op === OP_BR_LT_EDGE) {
      const ts = aux[q];
      if (!validTarget(ts[0]) || !validTarget(ts[1])) { fn._asyncJit = null; return null; }
      targets.add(ts[0]); targets.add(ts[1]); needsDispatch = true;
    } else if (op === OP_TERM_SWITCH) {
      const cs = aux[q];
      for (let ci = 0; ci < cs.length; ci += 3) {
        if (!validTarget(cs[ci + 2])) { fn._asyncJit = null; return null; }
        targets.add(cs[ci + 2]);
      }
      if (!validTarget(d)) { fn._asyncJit = null; return null; }
      targets.add(d); needsDispatch = true;
    }
  }
  const usedSlots = new Set(paramSet);
  const R = (idx) => {
    if (!Number.isInteger(idx) || idx < 0 || idx >= slotCount) throw new Error("invalid slot index");
    usedSlots.add(idx);
    return `r${idx}`;
  };
  let edgeCopies = 0;
  const MAX_JIT_EDGE_COPIES = 16384;
  const emitEdge = (edgeIdx) => {
    if (edgeIdx < 0) return "";
    const pair = edges[edgeIdx];
    const dst = pair[0], src = pair[1], n = dst.length;
    if (n === 0) return "";
    edgeCopies += n;
    if (edgeCopies > MAX_JIT_EDGE_COPIES) throw new Error("JIT edge expansion budget exceeded");
    if (n === 1) return `${R(dst[0])}=${R(src[0])};`;
    let tmp = "", assign = "";
    for (let i = 0; i < n; i++) {
      tmp += (i === 0 ? "const " : ",") + `_t${i}=${R(src[i])}`;
      assign += `${R(dst[i])}=_t${i};`;
    }
    return `{${tmp};${assign}}`;
  };
  const needBig = (qi) => {
    if (!big || typeof big[qi] !== "bigint") throw new Error("missing bigint immediate");
    return `(${big[qi].toString()}n)`;
  };
  const bt = (targetPc, curPc) => targetPc <= curPc
    ? `if(!rt.scheduler.noImplicitYield&&(rt.scheduler.pendingAsync||rt.scheduler.ready.count)&&--rt.scheduler.vmTicks<=0){rt.scheduler.vmTicks=4096;yield E.yieldTurn;}`
    : "";
  let needsProxy = false;
  const emitInstrFallback = (q, d) => {
    needsProxy = true;
    const site = sites[q], n = site.argc;
    const ca = n > 0 ? Array.from({ length: n }, (_, i) => R(site.args[i])).join(",") : "";
    return `{const st=sites[${q}];_fp.at=st.at;${R(d)}=yield* rt.instruction(_fp,st,[${ca}]);}`;
  };
  const relExpr = (q, d, a0, a1, opSym) =>
    `{const va=${R(a0)},vb=${R(a1)};${R(d)}=((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va${opSym}vb:E.binary(sites[${q}].at,${JSON.stringify(opSym)},va,vb));}`;
  const decls = [];
  const body = [];
  let inCase = !needsDispatch;
  if (hasGuards) {
    body.push(`const _g=[];`);
    if (recoverSlots.size > 0) {
      body.push(`let pc=${fn.vmEntry};O:for(;;){try{L:for(;;)switch(pc){`);
    } else if (needsDispatch) {
      body.push(`try{let pc=${fn.vmEntry};L:for(;;)switch(pc){`);
    } else {
      body.push(`try{`);
    }
  } else if (needsDispatch) {
    body.push(`let pc=${fn.vmEntry};L:for(;;)switch(pc){`);
  }
  for (let p = 0; p < len; p += 4) {
    const op = code[p], d = code[p + 1], a0 = code[p + 2], a1 = code[p + 3], q = p >> 2;
    if (needsDispatch && targets.has(p)) {
      inCase = true;
      body.push(`case ${p}:`);
    } else if (!inCase) {
      continue;
    }
    switch (op) {
      case OP_TERM_GOTO: { const e = emitEdge(a0); body.push(e + (d === p + 4 ? "" : `${bt(d, p)}pc=${d};continue L;`)); break; }
      case OP_TERM_BRANCH: { const eb = aux[q]; const e0 = eb !== null && eb[0] >= 0 ? emitEdge(eb[0]) : ""; const e1 = eb !== null && eb[1] >= 0 ? emitEdge(eb[1]) : ""; body.push(`if(${R(a0)}){${e0}${bt(d, p)}pc=${d};continue L;}else{${e1}${bt(a1, p)}pc=${a1};continue L;}`); break; }
      case OP_BR_LE_K: body.push(`if(${R(a0)}<=${needBig(q)}){${bt(d, p)}pc=${d};continue L;}else{${bt(a1, p)}pc=${a1};continue L;}`); break;
      case OP_BR_LT_K: body.push(`if(${R(a0)}<${needBig(q)}){${bt(d, p)}pc=${d};continue L;}else{${bt(a1, p)}pc=${a1};continue L;}`); break;
      case OP_BR_GT_K: body.push(`if(${R(a0)}>${needBig(q)}){${bt(d, p)}pc=${d};continue L;}else{${bt(a1, p)}pc=${a1};continue L;}`); break;
      case OP_BR_EQ_K: body.push(`if(${R(a0)}===${needBig(q)}){${bt(d, p)}pc=${d};continue L;}else{${bt(a1, p)}pc=${a1};continue L;}`); break;
      case OP_BR_EQ_K_EDGE: { const eb = aux[q]; body.push(`if(${R(a0)}===${needBig(q)}){${emitEdge(eb[0])}${bt(d, p)}pc=${d};continue L;}else{${emitEdge(eb[1])}${bt(a1, p)}pc=${a1};continue L;}`); break; }
      case OP_BR_LT: { const ts = aux[q]; body.push(`{const va=${R(a0)},vb=${R(a1)};if((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va<vb:E.binary(sites[${q}].at,"<",va,vb)){${bt(ts[0], p)}pc=${ts[0]};continue L;}else{${bt(ts[1], p)}pc=${ts[1]};continue L;}}`); break; }
      case OP_BR_LT_EDGE: { const ts = aux[q]; body.push(`{const va=${R(a0)},vb=${R(a1)};if((typeof va==="bigint"&&typeof vb==="bigint")||(typeof va==="number"&&typeof vb==="number")?va<vb:E.binary(sites[${q}].at,"<",va,vb)){${emitEdge(ts[2])}${bt(ts[0], p)}pc=${ts[0]};continue L;}else{${emitEdge(ts[3])}${bt(ts[1], p)}pc=${ts[1]};continue L;}}`); break; }
      case OP_BR_TAG: body.push(`if(${R(a0)}.tag===aux[${q}]){${bt(d, p)}pc=${d};continue L;}else{${bt(a1, p)}pc=${a1};continue L;}`); break;
      case OP_TERM_SWITCH: { const cs = aux[q]; let sw = `switch(${R(a0)}.tag){`; for (let ci = 0; ci < cs.length; ci += 3) { sw += `case ${JSON.stringify(cs[ci])}:${emitEdge(cs[ci + 1])}${bt(cs[ci + 2], p)}pc=${cs[ci + 2]};continue L;`; } sw += `default:${emitEdge(a1)}${bt(d, p)}pc=${d};continue L;}`; body.push(sw); break; }
      case OP_TERM_RETURN: body.push(`return ${R(a0)};`); break;
      case OP_TERM_UNREACHABLE: body.push(`throw new Error("unreachable verified IR");`); break;
      case OP_LIT: body.push(`${R(d)}=aux[${q}];`); break;
      case OP_LOCAL_CELL_NEW:
      case OP_LOCAL_CELL_GET: body.push(`${R(d)}=${R(a0)};`); break;
      case OP_LOCAL_CELL_SET: body.push(`${R(a0)}=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_GUARD_GET: body.push(`${R(d)}=${R(a0)}.mutex.value;`); break;
      case OP_GUARD_SET: body.push(`${R(a0)}.mutex.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_LOCAL_CELL_ADD_K: body.push(`{const r=${R(a0)}+${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(a0)}=r;${R(d)}=E.unit;}`); break;
      case OP_CELL_NEW: body.push(`${R(d)}={k:"cell",value:${R(a0)}};`); break;
      case OP_CELL_GET: body.push(`${R(d)}=${R(a0)}.value;`); break;
      case OP_CELL_SET: body.push(`${R(a0)}.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_PAYLOAD_0: body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a0;}`); break;
      case OP_PAYLOAD_1: body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a1;}`); break;
      case OP_PAYLOAD_2: body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a2;}`); break;
      case OP_PAYLOAD:
        if (Number.isInteger(a1) && a1 >= 0 && a1 < 3) body.push(`{const va=${R(a0)};if(va._wLayout!==null)E.materializeWasmVariant(va);${R(d)}=va.a${a1};}`);
        else body.push(emitInstrFallback(q, d));
        break;
      case OP_TUPLE_GET: body.push(`${R(d)}=${R(a0)}.items[${a1}];`); break;
      case OP_TAG_IS: body.push(`${R(d)}=${R(a0)}.tag===aux[${q}];`); break;
      case OP_VARIANT_1: body.push(`{const vi=aux[${q}];${R(d)}=new E.Variant(vi.owner,vi.tag,1,${R(a0)},undefined,undefined,null);}`); break;
      case OP_VARIANT_2: body.push(`{const vi=aux[${q}];${R(d)}=new E.Variant(vi.owner,vi.tag,2,${R(a0)},${R(a1)},undefined,null);}`); break;
      case OP_VARIANT_3: body.push(`{const vi=aux[${q}];${R(d)}=new E.Variant(vi.owner,vi.tag,3,${R(a0)},${R(a1)},${R(aux[q].a2)},null);}`); break;
      case OP_BIN_INT_ADD: body.push(`{const va=${R(a0)},vb=${R(a1)};if(typeof va==="bigint"){const r=va+vb;if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}else ${R(d)}=va+vb;}`); break;
      case OP_BIN_INT_SUB: body.push(`{const va=${R(a0)},vb=${R(a1)};if(typeof va==="bigint"){const r=va-vb;if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}else ${R(d)}=va-vb;}`); break;
      case OP_BIN_INT_MUL: body.push(`{const va=${R(a0)},vb=${R(a1)};if(typeof va==="bigint"){const r=va*vb;if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}else ${R(d)}=va*vb;}`); break;
      case OP_BIN_INT_ADD_K: body.push(`{const r=${R(a0)}+${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}`); break;
      case OP_BIN_INT_SUB_K: body.push(`{const r=${R(a0)}-${needBig(q)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=r;}`); break;
      case OP_BIN_BIT_AND: body.push(`${R(d)}=${R(a0)}&${R(a1)};`); break;
      case OP_BIN_BIT_OR: body.push(`${R(d)}=${R(a0)}|${R(a1)};`); break;
      case OP_BIN_BIT_XOR: body.push(`${R(d)}=${R(a0)}^${R(a1)};`); break;
      case OP_BIN_BIT_AND_K: body.push(`${R(d)}=${R(a0)}&${needBig(q)};`); break;
      case OP_BIN_BIT_XOR_K: body.push(`${R(d)}=${R(a0)}^${needBig(q)};`); break;
      case OP_BIN_SHL_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}<<${needBig(q)});`); break;
      case OP_BIN_SHR_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}>>${needBig(q)});`); break;
      case OP_BIN_USHR_K: body.push(`${R(d)}=BigInt.asIntN(64,BigInt.asUintN(64,${R(a0)})>>${needBig(q)});`); break;
      case OP_BIN_LT_K: body.push(`${R(d)}=${R(a0)}<${needBig(q)};`); break;
      case OP_BIN_LE_K: body.push(`${R(d)}=${R(a0)}<=${needBig(q)};`); break;
      case OP_BIN_GT_K: body.push(`${R(d)}=${R(a0)}>${needBig(q)};`); break;
      case OP_BIN_GE_K: body.push(`${R(d)}=${R(a0)}>=${needBig(q)};`); break;
      case OP_BIN_EQ_K: body.push(`${R(d)}=${R(a0)}===${needBig(q)};`); break;
      case OP_BIN_NE_K: body.push(`${R(d)}=${R(a0)}!==${needBig(q)};`); break;
      case OP_BIN_LT: body.push(relExpr(q, d, a0, a1, "<")); break;
      case OP_BIN_LE: body.push(relExpr(q, d, a0, a1, "<=")); break;
      case OP_BIN_GT: body.push(relExpr(q, d, a0, a1, ">")); break;
      case OP_BIN_GE: body.push(relExpr(q, d, a0, a1, ">=")); break;
      case OP_BIN_EQ: body.push(`{const _va=${R(a0)},_vb=${R(a1)};if(typeof _va!=="object"||typeof _vb!=="object")${R(d)}=_va===_vb;else{const _eq=E.equalSync(_va,_vb);if(_eq!==null)${R(d)}=_eq;else${emitInstrFallback(q, d)}}}`); break;
      case OP_BIN_NE: body.push(`{const _va=${R(a0)},_vb=${R(a1)};if(typeof _va!=="object"||typeof _vb!=="object")${R(d)}=_va!==_vb;else{const _eq=E.equalSync(_va,_vb);if(_eq!==null)${R(d)}=!_eq;else${emitInstrFallback(q, d)}}}`); break;
      case OP_UNARY: {
        const imm = sites[q].imm;
        if (imm === "!") body.push(`${R(d)}=!${R(a0)};`);
        else if (imm === "~") body.push(`${R(d)}=~${R(a0)};`);
        else if (imm === "-") body.push(`{const _ua=${R(a0)};if(typeof _ua==="number")${R(d)}=-_ua;else{if(_ua===E.I64_MIN)throw new E.Panic("integer overflow",sites[${q}].at);${R(d)}=-_ua;}}`);
        else body.push(emitInstrFallback(q, d));
        break;
      }
      case OP_PANIC: body.push(`throw new E.Panic(${R(a0)},sites[${q}].at);`); break;
      case OP_INT_WRAP_ADD: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}+${R(a1)});`); break;
      case OP_INT_WRAP_SUB: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}-${R(a1)});`); break;
      case OP_INT_WRAP_MUL: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}*${R(a1)});`); break;
      case OP_INT_WRAP_ADD_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}+${needBig(q)});`); break;
      case OP_INT_WRAP_SUB_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}-${needBig(q)});`); break;
      case OP_INT_WRAP_MUL_K: body.push(`${R(d)}=BigInt.asIntN(64,${R(a0)}*${needBig(q)});`); break;
      case OP_ASYNC_AWAIT: body.push(`yield E.yieldTurn;${R(d)}=${R(a0)};`); break;
      case OP_ASYNC_SPAWN: body.push(`${R(d)}=rt.spawnTask(task,sites[${q}].at,${R(a0)});`); break;
      case OP_ASYNC_SCOPE: body.push(`${R(d)}=yield* rt.execAsyncScope(task,depth,sites[${q}].at,${R(a0)});`); break;
      case OP_RECOVER_ENTER:
        decls.push(`const _rh${q}={k:"recover",pc:${a0},slot:${a1}};`);
        R(a1);
        body.push(`_g.push(_rh${q});${R(d)}=E.unit;`);
        break;
      case OP_RECOVER_EXIT: body.push(`_g.pop();${R(d)}=E.unit;`); break;
      case OP_DEFER_PUSH: body.push(`_g.push(${R(a0)});${R(d)}=E.unit;`); break;
      case OP_DEFER_RUN:
        body.push(`{const _cb=_g.pop();let _cf=_cb._fn;if(_cf===undefined)_cf=_cb._fn=rt.functions.get(_cb.name);rt.scheduler.noImplicitYield++;try{if(_cf&&!_cf.canSuspend){const _sp=rt.vmSp;rt.vmSp=_sp+1;try{rt.callSync(task,null,depth,sites[${q}].at,_cf,_cb.captures,_cb.captures.length);}finally{rt.vmSp=_sp;}}else yield rt.call(task,null,depth,sites[${q}].at,_cb.name,_cb.captures);}finally{rt.scheduler.noImplicitYield--;}${R(d)}=E.unit;}`);
        break;
      case OP_ATOMIC_FETCH_ADD: body.push(`{const va=${R(a0)},old=va.value,r=old+${R(a1)};if(r<E.I64_MIN||r>E.I64_MAX)throw new E.Panic("integer overflow",sites[${q}].at);va.value=r;${R(d)}=old;}`); break;
      case OP_ATOMIC_LOAD: body.push(`${R(d)}=${R(a0)}.value;`); break;
      case OP_ATOMIC_STORE: body.push(`${R(a0)}.value=${R(a1)};${R(d)}=E.unit;`); break;
      case OP_ATOMIC_NEW: body.push(`${R(d)}={k:"atomic",value:${R(a0)}};`); break;
      case OP_ATOMIC_CAS: body.push(`{const va=${R(a0)},old=va.value;if(old!==${R(a1)})${R(d)}=E.err(old);else{va.value=${R(sites[q].a2)};${R(d)}=E.ok(old);}}`); break;
      case OP_CHAN_SEND: {
        const fuseAwait = fn.vmChanAwait !== null && fn.vmChanAwait[q] === 1;
        if (fuseAwait) {
          body.push(`{const va=${R(a0)};if(va.closed)throw new E.Panic("send on closed channel",sites[${q}].at);const vb=${R(a1)};let _del=false;if(!va.readers.size)va.messages.push(vb);else{const msg=E.some(vb);for(const w of va.readers){va.readers.delete(w);if(w(msg)){_del=true;break;}}if(!_del)va.messages.push(vb);}${R(d)}=E.unit;if(_del||task.pending||rt.scheduler.pendingAsync>0||--rt.scheduler.chanTicks<=0)yield E.yieldTurn;${R(code[p + 5])}=${R(d)};}`);
          p += 4;
        } else {
          body.push(`{const va=${R(a0)};if(va.closed)throw new E.Panic("send on closed channel",sites[${q}].at);const vb=${R(a1)};if(!va.readers.size)va.messages.push(vb);else{const msg=E.some(vb);let del=false;for(const w of va.readers){va.readers.delete(w);if(w(msg)){del=true;break;}}if(!del)va.messages.push(vb);}${R(d)}=E.unit;}`);
        }
        break;
      }
      case OP_CHAN_RECV: {
        const fuseAwait = fn.vmChanAwait !== null && fn.vmChanAwait[q] === 1;
        if (fuseAwait) {
          const ad = code[p + 5];
          body.push(`{const va=${R(a0)};if(va.messages.length){${R(d)}=E.some(va.messages.take());if(task.pending||rt.scheduler.pendingAsync>0||--rt.scheduler.chanTicks<=0)yield E.yieldTurn;}else if(va.closed){${R(d)}=E.none;if(task.pending||rt.scheduler.pendingAsync>0||--rt.scheduler.chanTicks<=0)yield E.yieldTurn;}else{${R(d)}=yield E.park(w=>{va.readers.add(w);return()=>va.readers.delete(w);});yield E.yieldTurn;}${R(ad)}=${R(d)};}`);
          p += 4;
        } else {
          body.push(`{const va=${R(a0)};if(va.messages.length)${R(d)}=E.some(va.messages.take());else if(va.closed)${R(d)}=E.none;else ${R(d)}=yield E.park(w=>{va.readers.add(w);return()=>va.readers.delete(w);});}`);
        }
        break;
      }
      case OP_CHAN_CLOSE: body.push(`{const va=${R(a0)};va.closed=true;for(const w of va.readers)w(E.none);va.readers.clear();${R(d)}=E.unit;}`); break;
      case OP_CHAN_NEW: body.push(`${R(d)}={k:"channel",messages:new E.Fifo(),readers:new Set(),closed:false};`); break;
      case OP_MUTEX_NEW: body.push(`${R(d)}={k:"mutex",value:${R(a0)},locked:false,poisoned:false};`); break;
      case OP_MUTEX_WITH_LOCK: {
        body.push(`{const st=sites[${q}],va=${R(a0)};if(va.poisoned)throw new E.Panic("mutex poisoned",st.at);if(va.locked)throw new E.Panic("mutex already locked",st.at);const cb=${R(a1)},cf=rt.functions.get(cb.name);if(cf&&!cf.canSuspend){va.locked=true;try{const g=va.guard??={k:"guard",mutex:va},cs=cb.captures,cl=cs.length;const ca=cl===0?[g]:cl===1?[cs[0],g]:cl===2?[cs[0],cs[1],g]:cs.concat([g]);if(!cf.termsDecoded)rt.ensureSyncDecoded(cf);const _sp=rt.vmSp;rt.vmSp=_sp+1;try{${R(d)}=cf.terms!==null&&!cf.fastExec?rt.runSyncVM(depth+1,st.at,cf,ca,cl+1):rt.callSync(task,null,depth+1,st.at,cf,ca,cl+1);}finally{rt.vmSp=_sp;}}catch(e){if(e instanceof E.Panic)va.poisoned=true;throw e;}finally{va.locked=false;}}else${emitInstrFallback(q, d)}}`);
        break;
      }
      case OP_BUILDER_NEW: { const site = sites[q]; body.push(`${R(d)}=E.newBuilder(${site.argc > 0 ? R(a0) : "undefined"},sites[${q}].aux);`); break; }
      case OP_BUILDER_FREEZE: body.push(`{const ba=${R(a0)},bv=ba.k==="builder"&&ba.value!==undefined?ba.value:E.contents(ba);ba.value=undefined;${R(d)}=bv.k==="byte_builder"?E.freezeByteBuilder(bv):bv;}`); break;
      case OP_COLL_PUSH: body.push(`{const va=${R(a0)};E.contents(va).items.push(${R(a1)});if(va.k==="mutable")++va.version;${R(d)}=E.unit;}`); break;
      case OP_COLL_POP: body.push(`${R(d)}=E.popList(${R(a0)},sites[${q}].discard);`); break;
      case OP_COLL_PUSH_BYTE_K: body.push(`{const va=${R(a0)},v=va.k==="builder"?va.value:E.contents(va),u=v.used;if(u>=v.data.length)E.growByteBuilder(v,u+1);v.data[u]=${a1};v.used=u+1;${R(d)}=E.unit;}`); break;
      case OP_STR_BYTE_VIEW: body.push(`${R(d)}=E.stringByteView(${R(a0)});`); break;
      case OP_BYTE_VIEW_LEN: body.push(`${R(d)}=BigInt(${R(a0)}.length);`); break;
      case OP_BYTE_VIEW_AT: body.push(`${R(d)}=E.byteViewAt(${R(a0)},${R(a1)},sites[${q}].at);`); break;
      case OP_STR_RUNE_LEN: body.push(`${R(d)}=BigInt(E.countRunes(${R(a0)}));`); break;
      case OP_SHOW_SCALAR: body.push(`{const sv=${R(a0)};${R(d)}=typeof sv==="bigint"?sv.toString():E.scalarString(sv);}`); break;
      case OP_FIELD_LEN: body.push(`${R(d)}=E.field(sites[${q}].at,${R(a0)},"len");`); break;
      case OP_FIELD_GET: decls.push(`let _sc${q}=null,_si${q}=0;`); body.push(`{const va=${R(a0)};if(va.schema===_sc${q}&&_sc${q}!==null)${R(d)}=va.vals[_si${q}];else{const st=sites[${q}],v=(va.k==="class"||va.k==="record")?va:E.contents(va);if(v.k==="class"||v.k==="record"){const ix=v.schema.indexMap.get(st.imm);if(va===v){_sc${q}=v.schema;_si${q}=ix;}${R(d)}=v.vals[ix];}else ${R(d)}=E.fieldOther(st.at,v,st.imm);}}`); break;
      case OP_CLOSURE_MAKE: { const site = sites[q], n = site.argc, ca = n > 0 ? Array.from({ length: n }, (_, i) => R(site.args[i])).join(",") : ""; body.push(`${R(d)}=E.closure(sites[${q}].imm,[${ca}]);`); break; }
      case OP_CALL_DIRECT_FAST: {
        const site = sites[q], n = site.argc, fe = site.aux.fastExec;
        const argArr = n > 0 ? Array.from({ length: n }, (_, i) => R(site.args[i])).join(",") : "";
        if (fe.isFastJ1J) {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const cl=sites[${q}].aux,_fr=(rt.maxDepth>260&&nd<256)?rt.callFastJ1J(cl.fastExec,${R(a0)},nd):E.FAST_DEOPT_SENTINEL;if(_fr!==E.FAST_DEOPT_SENTINEL)${R(d)}=_fr;else{const _sp=rt.vmSp;rt.vmSp=_sp+1;try{${R(d)}=rt.callSync(task,null,nd,sites[${q}].at,cl,[${R(a0)}],1);}finally{rt.vmSp=_sp;}}}`);
        } else if (fe.isFastJ2J) {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const cl=sites[${q}].aux,_fr=(rt.maxDepth>260&&nd<256)?rt.callFastJ2J(cl.fastExec,${R(a0)},${R(a1)},nd):E.FAST_DEOPT_SENTINEL;if(_fr!==E.FAST_DEOPT_SENTINEL)${R(d)}=_fr;else{const _sp=rt.vmSp;rt.vmSp=_sp+1;try{${R(d)}=rt.callSync(task,null,nd,sites[${q}].at,cl,[${R(a0)},${R(a1)}],2);}finally{rt.vmSp=_sp;}}}`);
        } else {
          body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",sites[${q}].at);const cl=sites[${q}].aux,fe=cl.fastExec;let _fr=E.FAST_DEOPT_SENTINEL;if(rt.maxDepth>260&&nd<256){_fr=fe.isFastC1YJ?rt.callFastC1YJ(fe,${n > 0 ? R(a0) : "undefined"},nd):rt.tryCallFast(fe,[${argArr}],nd);if(_fr===E.FAST_DEOPT_SENTINEL&&fe.isFastC1YJ)_fr=rt.tryCallFast(fe,[${argArr}],nd);}if(_fr!==E.FAST_DEOPT_SENTINEL)${R(d)}=_fr;else{const _sp=rt.vmSp;rt.vmSp=_sp+1;try{${R(d)}=rt.callSync(task,null,nd,sites[${q}].at,cl,[${argArr}],${n});}finally{rt.vmSp=_sp;}}}`);
        }
        break;
      }
      case OP_CALL_DIRECT_VM: {
        const ci = vcall[q], n = ci.argc, sargs = ci.args;
        const passArgs = n > 0 ? Array.from({ length: n }, (_, i) => i === 0 ? R(a0) : i === 1 ? R(a1) : i === 2 ? R(ci.a2) : R(sargs[i])).join(",") : "";
        const callSuffix = n > 0 ? `,${passArgs}` : "";
        body.push(`{const nd=depth+1;if(nd>rt.maxDepth)throw new E.Panic("stack overflow",vcall[${q}].at);const cl=vcall[${q}].callee;let cj=nd<128?cl._jit:null;if(nd<128&&cj===undefined){if(!cl.vmCode)rt.ensureVmOps(cl);if((cl._jitCalls=(cl._jitCalls||0)+1)>=(cl.hasLoop?1:32))cj=rt.compileSyncVmFn(cl);}const _sp=rt.vmSp;if(cj){rt.vmSp=_sp+2;try{${R(d)}=cj(rt,nd,_sp+1${callSuffix});}finally{rt.vmSp=_sp;}}else{rt.vmSp=_sp+1;try{${R(d)}=rt.runSyncVM(nd,vcall[${q}].at,cl,[${passArgs}],${n},true);}finally{rt.vmSp=_sp;}}}`);
        break;
      }
      default:
        body.push(emitInstrFallback(q, d));
        break;
    }
  }
  if (needsDispatch) body.push(`default:throw new Error("invalid compiled VM program counter");}`);
  if (hasGuards) {
    let recBranch = "";
    if (recoverSlots.size > 0) {
      const rSlots = Array.from(recoverSlots);
      const assignRec = rSlots.length === 1
        ? `${R(rSlots[0])}=_fail;`
        : rSlots.map((s, idx) => `${idx === 0 ? "if" : "else if"}(_gi.slot===${s})${R(s)}=_fail;`).join("");
      recBranch = `if(_gi.k==="recover"){${assignRec}pc=_gi.pc;_fail=null;continue O;}`;
    }
    const closeOuter = recoverSlots.size > 0 ? "}" : "";
    body.push(`}catch(_e){if(!(_e instanceof E.Panic))throw _e;let _fail=_e;while(_g.length>0){const _gi=_g.pop();${recBranch}let _cf=_gi._fn;if(_cf===undefined)_cf=_gi._fn=rt.functions.get(_gi.name);rt.scheduler.noImplicitYield++;try{if(_cf&&!_cf.canSuspend){const _sp=rt.vmSp;rt.vmSp=_sp+1;try{rt.callSync(task,null,depth,_fail.at,_cf,_gi.captures,_gi.captures.length);}finally{rt.vmSp=_sp;}}else yield rt.call(task,null,depth,_fail.at,_gi.name,_gi.captures);}catch(_ce){if(!(_ce instanceof E.Panic))throw _ce;_fail=new E.Panic(_fail.message,_fail.at,_fail.suppressed.concat([[_ce.message,_ce.at]],_ce.suppressed));}finally{rt.scheduler.noImplicitYield--;}}throw _fail;}${closeOuter}`);
  }
  const paramNames = params.map(ps => `r${ps}`);
  const localNames = [];
  for (const s of usedSlots) {
    if (!paramSet.has(s)) localNames.push(`r${s}`);
  }
  const localDecl = localNames.length ? `let ${localNames.join(",")};` : "";
  const proxyDecl = needsProxy ? `const _fp={fn,task,budget:null,depth,at:null,slots:[],guards:[]};` : "";
  const sig = paramNames.length ? `rt,task,depth,${paramNames.join(",")}` : "rt,task,depth";
  const srcCode = `"use strict";const aux=fn.vmAux,big=fn.vmBig,sites=fn.vmSites,vcall=fn.vmCall;${decls.join("")}return function*(${sig}){${localDecl}${proxyDecl}${body.join("")}};`;
  const compiled = new Function("E", "fn", srcCode)(syncJitEnv, fn);
  fn._asyncJit = compiled;
  return compiled;
}

export function* runAsyncVM(rt, task, depth, at, fn, args) {
  const code = fn.vmCode || ensureVmOps(rt, fn);
  const aux = fn.vmAux;
  const big = fn.vmBig;
  const vcall = fn.vmCall;
  const sites = fn.vmSites;
  const edges = fn.edges;
  const edgeTmp = rt.edgeTmp;
  const slots = new Array(fn.slotCount);
  const params = fn.params;
  for (let i = 0; i < args.length; i++) slots[params[i]] = args[i];
  const guards = [];
  const fProxy = { fn, task, budget: null, depth, at, slots, guards };
  let pc = fn.vmEntry;
  const maxDepth = rt.maxDepth;

  outer: for (;;) {
    try {
      for (;;) {
        // After IO wakes, its continuation is ready and no longer pending.
        if (!rt.scheduler.noImplicitYield && (rt.scheduler.pendingAsync || rt.scheduler.ready.length) && --rt.scheduler.vmTicks === 0) {
          rt.scheduler.vmTicks = 4096;
          yield yieldTurn;
        }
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
            const vtag = slots[a0].tag, cs = aux[p >> 2];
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
          case OP_TERM_RETURN: return slots[a0];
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
          case OP_CELL_NEW: slots[d] = { k: "cell", value: slots[a0] }; continue;
          case OP_CELL_GET: slots[d] = slots[a0].value; continue;
          case OP_CELL_SET: slots[a0].value = slots[a1]; slots[d] = unit; continue;
          case OP_PAYLOAD_0: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a0; continue; }
          case OP_PAYLOAD_1: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a1; continue; }
          case OP_PAYLOAD_2: { const va = slots[a0]; if (va._wLayout !== null) materializeWasmVariant(va); slots[d] = va.a2; continue; }
          case OP_PAYLOAD: slots[d] = variantItem(slots[a0], a1); continue;
          case OP_TUPLE_GET: slots[d] = slots[a0].items[a1]; continue;
          case OP_TAG_IS: slots[d] = slots[a0].tag === aux[p >> 2]; continue;
          case OP_VARIANT_1: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 1, slots[a0], undefined, undefined, null); continue; }
          case OP_VARIANT_2: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 2, slots[a0], slots[a1], undefined, null); continue; }
          case OP_VARIANT_3: { const vi = aux[p >> 2]; slots[d] = new Variant(vi.owner, vi.tag, 3, slots[a0], slots[a1], slots[vi.a2], null); continue; }
          case OP_BIN_INT_ADD_K: { const r = slots[a0] + big[p >> 2]; if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at); slots[d] = r; continue; }
          case OP_BIN_INT_SUB_K: { const r = slots[a0] - big[p >> 2]; if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at); slots[d] = r; continue; }
          case OP_BIN_BIT_AND_K: slots[d] = slots[a0] & big[p >> 2]; continue;
          case OP_BIN_BIT_XOR_K: slots[d] = slots[a0] ^ big[p >> 2]; continue;
          case OP_BIN_SHL_K: slots[d] = BigInt.asIntN(64, slots[a0] << big[p >> 2]); continue;
          case OP_BIN_SHR_K: slots[d] = BigInt.asIntN(64, slots[a0] >> big[p >> 2]); continue;
          case OP_BIN_USHR_K: slots[d] = BigInt.asIntN(64, BigInt.asUintN(64, slots[a0]) >> big[p >> 2]); continue;
          case OP_BIN_LT_K: slots[d] = slots[a0] < big[p >> 2]; continue;
          case OP_BIN_LE_K: slots[d] = slots[a0] <= big[p >> 2]; continue;
          case OP_BIN_GT_K: slots[d] = slots[a0] > big[p >> 2]; continue;
          case OP_BIN_GE_K: slots[d] = slots[a0] >= big[p >> 2]; continue;
          case OP_BIN_EQ_K: slots[d] = slots[a0] === big[p >> 2]; continue;
          case OP_BIN_NE_K: slots[d] = slots[a0] !== big[p >> 2]; continue;
          case OP_INT_WRAP_ADD_K: slots[d] = BigInt.asIntN(64, slots[a0] + big[p >> 2]); continue;
          case OP_INT_WRAP_SUB_K: slots[d] = BigInt.asIntN(64, slots[a0] - big[p >> 2]); continue;
          case OP_INT_WRAP_MUL_K: slots[d] = BigInt.asIntN(64, slots[a0] * big[p >> 2]); continue;
          case OP_COLL_POP: slots[d] = popList(slots[a0], sites[p >> 2].discard); continue;
          case OP_STR_BYTE_VIEW: slots[d] = stringByteView(slots[a0]); continue;
          case OP_BYTE_VIEW_LEN: slots[d] = BigInt(slots[a0].length); continue;
          case OP_BYTE_VIEW_AT: slots[d] = byteViewAt(slots[a0], slots[a1], sites[p >> 2].at); continue;
          case OP_STR_RUNE_LEN: slots[d] = BigInt(countRunes(slots[a0])); continue;
          case OP_SHOW_SCALAR: {
            const sv = slots[a0];
            slots[d] = typeof sv === "bigint" ? sv.toString() : scalarString(sv);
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
          case OP_FIELD_LEN: slots[d] = field(sites[p >> 2].at, slots[a0], "len"); continue;
          case OP_IO_OP: {
            const site = sites[p >> 2];
            const sargs = site.args, n = site.argc, cargs = new Array(n);
            for (let i = 0; i < n; i++) cargs[i] = slots[sargs[i]];
            slots[d] = rt.execIoOp(null, site.at, site.imm, cargs);
            continue;
          }
          case OP_BIN_INT_ADD: {
            const va = slots[a0], vb = slots[a1];
            if (typeof va === "bigint") {
              const r = va + vb;
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[d] = r;
            } else slots[d] = va + vb;
            continue;
          }
          case OP_BIN_INT_SUB: {
            const va = slots[a0], vb = slots[a1];
            if (typeof va === "bigint") {
              const r = va - vb;
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[d] = r;
            } else slots[d] = va - vb;
            continue;
          }
          case OP_BIN_INT_MUL: {
            const va = slots[a0], vb = slots[a1];
            if (typeof va === "bigint") {
              const r = va * vb;
              if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
              slots[d] = r;
            } else slots[d] = va * vb;
            continue;
          }
          case OP_BIN_BIT_AND: slots[d] = slots[a0] & slots[a1]; continue;
          case OP_BIN_BIT_OR: slots[d] = slots[a0] | slots[a1]; continue;
          case OP_BIN_BIT_XOR: slots[d] = slots[a0] ^ slots[a1]; continue;
          case OP_BIN_LT: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va < vb : binary(sites[p >> 2].at, "<", va, vb); continue; }
          case OP_BIN_LE: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va <= vb : binary(sites[p >> 2].at, "<=", va, vb); continue; }
          case OP_BIN_GT: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va > vb : binary(sites[p >> 2].at, ">", va, vb); continue; }
          case OP_BIN_GE: { const va = slots[a0], vb = slots[a1]; slots[d] = (typeof va === "bigint" || typeof va === "number") ? va >= vb : binary(sites[p >> 2].at, ">=", va, vb); continue; }
          case OP_BIN_EQ: {
            const eq = equalSync(slots[a0], slots[a1]);
            if (eq !== null) { slots[d] = eq; continue; }
            const site = sites[p >> 2], sargs = site.args, n = site.argc, callArgs = new Array(n);
            for (let i = 0; i < n; i++) callArgs[i] = slots[sargs[i]];
            fProxy.at = site.at;
            slots[d] = yield* rt.instruction(fProxy, site, callArgs);
            continue;
          }
          case OP_BIN_NE: {
            const eq = equalSync(slots[a0], slots[a1]);
            if (eq !== null) { slots[d] = !eq; continue; }
            const site = sites[p >> 2], sargs = site.args, n = site.argc, callArgs = new Array(n);
            for (let i = 0; i < n; i++) callArgs[i] = slots[sargs[i]];
            fProxy.at = site.at;
            slots[d] = yield* rt.instruction(fProxy, site, callArgs);
            continue;
          }
          case OP_INT_WRAP_ADD: slots[d] = BigInt.asIntN(64, slots[a0] + slots[a1]); continue;
          case OP_INT_WRAP_SUB: slots[d] = BigInt.asIntN(64, slots[a0] - slots[a1]); continue;
          case OP_INT_WRAP_MUL: slots[d] = BigInt.asIntN(64, slots[a0] * slots[a1]); continue;
          case OP_ASYNC_AWAIT:
            yield yieldTurn;
            slots[d] = slots[a0];
            continue;
          case OP_ATOMIC_FETCH_ADD: {
            const va = slots[a0], old = va.value, r = old + slots[a1];
            if (r < I64_MIN || r > I64_MAX) throw new Panic("integer overflow", sites[p >> 2].at);
            va.value = r;
            slots[d] = old;
            continue;
          }
          case OP_ATOMIC_LOAD: slots[d] = slots[a0].value; continue;
          case OP_ATOMIC_STORE: slots[a0].value = slots[a1]; slots[d] = unit; continue;
          case OP_ATOMIC_NEW: slots[d] = { k: "atomic", value: slots[a0] }; continue;
          case OP_ATOMIC_CAS: {
            const va = slots[a0], old = va.value;
            if (old !== slots[a1]) slots[d] = err(old);
            else { va.value = slots[sites[p >> 2].a2]; slots[d] = ok(old); }
            continue;
          }
          case OP_ASYNC_SPAWN:
            slots[d] = rt.spawnTask(task, sites[p >> 2].at, slots[a0]);
            continue;
          case OP_ASYNC_SCOPE:
            slots[d] = yield* rt.execAsyncScope(task, depth, sites[p >> 2].at, slots[a0]);
            continue;
          case OP_CHAN_SEND: {
            const va = slots[a0];
            if (va.closed) throw new Panic("send on closed channel", sites[p >> 2].at);
            const vb = slots[a1];
            let delivered = false;
            if (!va.readers.size) {
              va.messages.push(vb);
            } else {
              const message = some(vb);
              for (const wake of va.readers) {
                va.readers.delete(wake);
                if (wake(message)) { delivered = true; break; }
              }
              if (!delivered) va.messages.push(vb);
            }
            slots[d] = unit;
            if (fn.vmChanAwait !== null && fn.vmChanAwait[p >> 2] === 1) {
              const ad = code[pc + 1];
              pc += 4;
              if (delivered || task.pending || rt.scheduler.pendingAsync > 0 || --rt.scheduler.chanTicks <= 0) {
                yield yieldTurn;
              }
              slots[ad] = slots[d];
            }
            continue;
          }
          case OP_CHAN_RECV: {
            const va = slots[a0];
            if (va.messages.length) {
              slots[d] = some(va.messages.take());
              if (fn.vmChanAwait !== null && fn.vmChanAwait[p >> 2] === 1) {
                const ad = code[pc + 1];
                pc += 4;
                if (task.pending || rt.scheduler.pendingAsync > 0 || --rt.scheduler.chanTicks <= 0) {
                  yield yieldTurn;
                }
                slots[ad] = slots[d];
              }
              continue;
            }
            if (va.closed) {
              slots[d] = none;
              if (fn.vmChanAwait !== null && fn.vmChanAwait[p >> 2] === 1) {
                const ad = code[pc + 1];
                pc += 4;
                if (task.pending || rt.scheduler.pendingAsync > 0 || --rt.scheduler.chanTicks <= 0) {
                  yield yieldTurn;
                }
                slots[ad] = slots[d];
              }
              continue;
            }
            slots[d] = yield park(wake => {
              va.readers.add(wake);
              return () => va.readers.delete(wake);
            });
            continue;
          }
          case OP_CHAN_CLOSE: {
            const va = slots[a0];
            va.closed = true;
            for (const wake of va.readers) wake(none);
            va.readers.clear();
            slots[d] = unit;
            continue;
          }
          case OP_CHAN_NEW:
            slots[d] = { k: "channel", messages: new Fifo(), readers: new Set(), closed: false };
            continue;
          case OP_MUTEX_NEW:
            slots[d] = { k: "mutex", value: slots[a0], locked: false, poisoned: false };
            continue;
          case OP_MUTEX_WITH_LOCK: {
            const site = sites[p >> 2], va = slots[a0];
            if (va.poisoned) throw new Panic("mutex poisoned", site.at);
            if (va.locked) throw new Panic("mutex already locked", site.at);
            const cb = slots[a1];
            const cbFn = rt.functions.get(cb.name);
            if (cbFn && !cbFn.canSuspend) {
              va.locked = true;
              try {
                const guard = va.guard ??= { k: "guard", mutex: va };
                const caps = cb.captures, clen = caps.length;
                let cargs;
                if (clen === 0) cargs = [guard];
                else if (clen === 1) cargs = [caps[0], guard];
                else if (clen === 2) cargs = [caps[0], caps[1], guard];
                else cargs = caps.concat([guard]);
                if (!cbFn.termsDecoded) decodeFnTerms(rt.stepDecoder, cbFn);
                slots[d] = cbFn.terms !== null && !cbFn.fastExec
                  ? rt.runSyncVM(depth + 1, site.at, cbFn, cargs, clen + 1)
                  : rt.callSync(task, null, depth + 1, site.at, cbFn, cargs, clen + 1);
              } catch (e) {
                if (e instanceof Panic) va.poisoned = true;
                throw e;
              } finally {
                va.locked = false;
              }
              continue;
            }
            const sargs = site.args, n = site.argc, callArgs = new Array(n);
            for (let i = 0; i < n; i++) callArgs[i] = slots[sargs[i]];
            fProxy.at = site.at;
            slots[d] = yield* rt.instruction(fProxy, site, callArgs);
            continue;
          }
          case OP_BUILDER_NEW: {
            const site = sites[p >> 2];
            slots[d] = newBuilder(site.argc > 0 ? slots[a0] : undefined, site.aux);
            continue;
          }
          case OP_BUILDER_FREEZE: {
            const va = slots[a0], value = contents(va);
            va.value = undefined;
            slots[d] = value.k === "byte_builder" ? freezeByteBuilder(value) : value;
            continue;
          }
          case OP_COLL_PUSH: {
            const va = slots[a0];
            contents(va).items.push(slots[a1]);
            if (va.k === "mutable") ++va.version;
            slots[d] = unit;
            continue;
          }
          case OP_FIELD_GET: {
            const site = sites[p >> 2], va = slots[a0];
            const v = (va.k === "class" || va.k === "record") ? va : contents(va);
            if (v.k === "class" || v.k === "record") {
              let idx = site.icIdx;
              if (site.icSchema !== v.schema) {
                idx = v.schema.indexMap.get(site.imm);
                site.icSchema = v.schema;
                site.icIdx = idx;
              }
              slots[d] = v.vals[idx];
            } else {
              slots[d] = fieldOther(site.at, v, site.imm);
            }
            continue;
          }
          case OP_CLOSURE_MAKE: {
            const site = sites[p >> 2], sargs = site.args, n = site.argc, caps = new Array(n);
            for (let i = 0; i < n; i++) caps[i] = slots[sargs[i]];
            slots[d] = closure(site.imm, caps);
            continue;
          }
          case OP_CALL_DIRECT_FAST: {
            const site = aux[p >> 2];
            const nextDepth = depth + 1;
            if (nextDepth > maxDepth) throw new Panic("stack overflow", site.at);
            const callee = site.aux;
            if (maxDepth > 260 && nextDepth < 256) {
              const fe = callee.fastExec;
              const fastRes = fe.isFastJ1J
                ? rt.callFastJ1J(fe, slots[a0], nextDepth)
                : fe.isFastJ2J
                  ? rt.callFastJ2J(fe, slots[a0], slots[a1], nextDepth)
                  : rt.tryCallFastFromSlots(fe, slots, site.args, 0, site.argc, nextDepth);
              if (fastRes !== FAST_DEOPT_SENTINEL) { slots[d] = fastRes; continue; }
            }
            const sargs = site.args, cargs = new Array(site.argc);
            for (let i = 0; i < site.argc; i++) cargs[i] = slots[sargs[i]];
            slots[d] = rt.callSync(task, null, nextDepth, site.at, callee, cargs, site.argc);
            continue;
          }
          case OP_CALL_DIRECT_VM: {
            const ci = vcall[p >> 2];
            const nextDepth = depth + 1;
            if (nextDepth > maxDepth) throw new Panic("stack overflow", ci.at);
            const sargs = ci.args, cargs = new Array(ci.argc);
            for (let i = 0; i < ci.argc; i++) cargs[i] = slots[sargs[i]];
            slots[d] = rt.runSyncVM(nextDepth, ci.at, ci.callee, cargs, ci.argc);
            continue;
          }
          case OP_RECOVER_ENTER: guards.push({ handler: aux[p >> 2].imm }); slots[d] = unit; continue;
          case OP_RECOVER_EXIT: guards.pop(); slots[d] = unit; continue;
          case OP_DEFER_PUSH: guards.push({ cleanup: slots[a0] }); slots[d] = unit; continue;
          case OP_DEFER_RUN: {
            const cb = guards.pop().cleanup;
            rt.scheduler.noImplicitYield++;
            try {
              yield rt.call(task, null, depth, sites[p >> 2].at, cb.name, cb.captures);
            } finally {
              rt.scheduler.noImplicitYield--;
            }
            slots[d] = unit;
            continue;
          }
          default: {
            const site = sites[p >> 2];
            const sargs = site.args, n = site.argc, callArgs = new Array(n);
            for (let i = 0; i < n; i++) callArgs[i] = slots[sargs[i]];
            fProxy.at = site.at;
            slots[d] = yield* rt.instruction(fProxy, site, callArgs);
            continue;
          }
        }
      }
    } catch (e) {
      if (!(e instanceof Panic)) throw e;
      let failure = e;
      while (guards.length) {
        const guard = guards.pop();
        if (guard.handler) {
          pc = guard.handler[0] * 4;
          slots[guard.handler[1]] = failure;
          failure = null;
          continue outer;
        }
        const cb = guard.cleanup;
        rt.scheduler.noImplicitYield++;
        try { yield rt.call(task, null, depth, failure.at, cb.name, cb.captures); }
        catch (ce) {
          if (!(ce instanceof Panic)) throw ce;
          const messages = failure.suppressed.concat([[ce.message, ce.at]], ce.suppressed);
          failure = new Panic(failure.message, failure.at, messages);
        } finally {
          rt.scheduler.noImplicitYield--;
        }
      }
      if (failure) throw failure;
    }
  }
}
