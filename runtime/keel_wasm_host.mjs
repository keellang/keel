// Keel v0.3 WebAssembly host. Wasm owns control flow within a frame.
// Values, suspended calls, lexical guards and task queues live in this module.
import {
  CONTINUE, DONE, SUSPENDED, PANICKED, FAST_DEOPT_SENTINEL, noSpan,
  utf8Decoder, MAX_META_BYTES, MAX_JSON_DEPTH, checkJsonDepth,
  unit, list, tuple, closure, invalid, Panic, diagnostic,
  OP_OTHER, NEED_GEN,
  KeelPanicError, marshalJsToKeel, marshalKeelRetToJs, RESERVED_INSTANCE_PROPS,
} from "./wasm_host/abi.mjs";
import {
  variant, variantItem, show, literal, intResult, scalarString, simdOp,
  numberMember, binary, hashValue, equal, newBuilder, newCollection,
  contents, length, index, field, slice, freezeByteBuilder, stringOp,
  collectionMember,
} from "./wasm_host/values_collections.mjs";
import {
  Fifo, yieldTurn, Scheduler, scope, concurrency, resumeInstruction,
} from "./wasm_host/scheduler_async.mjs";
import {
  readStdin, execIoOp, mapNetError, wrapStream, takeStreamBytes, syncNetOp, asyncIoOp,
} from "./wasm_host/wasi_io.mjs";
import {
  parseFastMetadata, refreshFastViews, ensureFastMem, compactFastArena,
  tryCallFast, callFastC1YJ, callFastJ1J, callFastJ2J,
  tryCallFastFromSlots, tryCallFastWithPrefix,
  execParMap, execParReduce,
} from "./wasm_host/fast_exec.mjs";
import {
  prepareStepDecoder, decodeFnTerms, execSlowSyncOp, runSyncVM, execSyncOp,
} from "./wasm_host/jit_vm.mjs";
import {
  compileSites, finalizeReachability, ensureVmOps,
  compileSyncVmFn, buildSyncVmFn, compileAsyncVmFn, buildAsyncVmFn, runAsyncVM,
} from "./wasm_host/jit_compiler.mjs";

export { KeelPanicError };

class Runtime {
  constructor(options) {
    this.maxDepth = options.maxCallDepth ?? 4096;
    this.frames = [];
    this.frameCount = 0;
    this.nextId = 1;
    this.syncDepth = 0;
    this.vmStack = [];
    this.vmSp = 0;
    this.edgeTmp = [];
    this.scheduler = new Scheduler();
    this.constants = new Map();
    this.active = new Set();
    this.trace = [];
    this.output = [];
    this.outputBytes = 0;
    this.captureOutput = options.captureOutput !== false;
    this.maxOutputBytes = options.maxOutputBytes ?? Infinity;
    if (typeof options.stdinBase64 === "string") {
      const bin = atob(options.stdinBase64);
      const raw = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) raw[i] = bin.charCodeAt(i);
      this.stdinSource = raw;
    } else {
      this.stdinSource = options.stdin;
    }
    this.liveStdin = options.liveStdin === true && this.stdinSource == null;
    if (this.liveStdin) this.stdinSource = new Uint8Array();
    this.stdinPos = 0;
    this.scratchBuffer = null;
    this.scratch = null;
    this.fastBase = 0;
    this.fastEnd = 0;
    this.fastReady = false;
    this.fastBuf = null;
    this.fastU8 = null;
    this.fastI32 = null;
    this.fastI64 = null;
    this.fastF64 = null;
    this.fastActive = false;
    this.allowAsyncIo = false;
    this.allowNet = options.allowNet === true;
    this.netMod = null;
    this.netHandles = new Map();
    this.nextNetHandle = 1n;
    this.activeTimers = new Set();
    this.wasmModule = null;
    this.parWorkers = null;
    this.parActiveJobs = new Set();
    this.parClosing = false;
    this.parInSab = null;
    this.parOutSab = null;
    this.parJobId = 1;
    this.reachCompiled = false;
    this.eqHashCallees = [];
    this.witnessMap = new Map();
    this.stepDecoder = null;
    this.fastEnumLayouts = new Map();
    this.schemaTypes = new Map();
    this.hasSchemaTypes = false;
    this.fastInitBase = 0;
    this.liveEnumHandles = [];
    this.cachedBytes = [];
    this.cachedMutLists = [];
    this.inEffPrompt = 0;
    this.nextEffTag = 1;
  }

  registerLiveEnumHandle(v) {
    if (typeof WeakRef !== "undefined" && v && v._wPtr !== 0) {
      this.liveEnumHandles.push(new WeakRef(v));
    }
    return v;
  }

  _onParWorkerFail(_worker, _err) {
    const ws = this.parWorkers;
    this.parWorkers = null;
    this.parClosing = true;
    if (ws) {
      for (const w of ws) {
        try { w.terminate().catch(() => {}); } catch (_) {}
      }
    }
    if (this.parActiveJobs.size > 0) {
      const jobs = Array.from(this.parActiveJobs);
      this.parActiveJobs.clear();
      for (const failJob of jobs) {
        try { failJob(); } catch (_) {}
      }
    }
  }

  closeFileLocks() {}

  async closeResources() {
    this.closeFileLocks();
    for (const t of this.activeTimers) {
      if (t.isImm) clearImmediate(t.id);
      else clearTimeout(t.id);
    }
    this.activeTimers.clear();
    for (const h of this.netHandles.values()) {
      try {
        if (h.kind === "listener") h.server.close();
        else if (h.kind === "stream") h.socket.destroy();
      } catch (_) {}
    }
    this.netHandles.clear();
    this.parClosing = true;
    if (this.parActiveJobs.size > 0) {
      const jobs = Array.from(this.parActiveJobs);
      this.parActiveJobs.clear();
      for (const failJob of jobs) {
        try { failJob(); } catch (_) {}
      }
    }
    if (this.parWorkers) {
      const ws = this.parWorkers;
      this.parWorkers = null;
      await Promise.all(ws.map(w => w.terminate().catch(() => {})));
    }
  }

  readStdin(op, count) { return readStdin(this, op, count); }

  async load(bytes) {
    const frames = this.frames;
    const edgeTmp = this.edgeTmp;
    const imports = {
      pc: id => frames[id].pc,
      op: (id, pc) => this.op(frames[id], pc),
      truth: (id, slot) => Number(frames[id].slots[slot]),
      tag(id, slot, i) {
        const f = frames[id];
        if (i < 0 || i >= f.fn.tags.length) invalid("tag index out of bounds");
        return Number(f.slots[slot].tag === f.fn.tags[i]);
      },
      edge(id, i) {
        const f = frames[id];
        if (i < 0 || i >= f.fn.edges.length) invalid("edge index out of bounds");
        const pair = f.fn.edges[i];
        const dst = pair[0], src = pair[1];
        const n = dst.length;
        if (n !== src.length) invalid("edge arity mismatch");
        const slots = f.slots;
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
      },
      finish(id, slot) {
        const f = frames[id];
        f.result = f.slots[slot];
      },
      tick: id => {
        const f = frames[id];
        const budget = f.budget;
        if (budget && budget.steps-- === 0) {
          diagnostic("E_CTFE", "constant evaluation step budget exceeded", "initializer", f.at);
        }
      },
    };
    this.wasmModule = await WebAssembly.compile(bytes);
    const instance = await WebAssembly.instantiate(this.wasmModule, { keel_rt: imports });
    const exports = instance.exports;
    if (!exports || !exports.memory || !exports.__keel_table ||
        typeof exports.__keel_meta_ptr !== "function" || typeof exports.__keel_meta_len !== "function") {
      throw new Error("invalid Keel WASM exports");
    }
    this.memory = exports.memory;
    this.scratchBuffer = this.memory.buffer;
    this.scratch = new Int32Array(this.memory.buffer, 0, 8);
    const metaPtr = exports.__keel_meta_ptr() >>> 0;
    const metaLen = exports.__keel_meta_len() >>> 0;
    if (metaLen > MAX_META_BYTES || metaPtr + metaLen > this.memory.buffer.byteLength) {
      throw new Error("Keel WASM metadata out of memory bounds");
    }
    const data = new Uint8Array(this.memory.buffer, metaPtr, metaLen);
    checkJsonDepth(data, MAX_JSON_DEPTH);
    const metadata = JSON.parse(utf8Decoder.decode(data));
    if (!metadata || typeof metadata !== "object" || Array.isArray(metadata)) {
      throw new Error("invalid Keel WASM metadata");
    }
    if (metadata.version !== 3) throw new Error("unsupported Keel WASM ABI version");
    if (!Array.isArray(metadata.sources) || !Array.isArray(metadata.spans) ||
        !Array.isArray(metadata.functions) || !Array.isArray(metadata.schemas) ||
        !Array.isArray(metadata.consts)) {
      throw new Error("invalid Keel WASM metadata");
    }
    this.defaultEntry = typeof metadata.entry === "string" && metadata.entry.length > 0 ? metadata.entry : "main";
    let hasIoOp = false, hasAsyncIoOp = false, hasParOp = false, hasFast = false;
    for (let fi = 0; fi < metadata.functions.length; fi++) {
      const mfn = metadata.functions[fi];
      if (mfn?.fast != null) hasFast = true;
      if (Array.isArray(mfn?.sites)) {
        for (let si = 0; si < mfn.sites.length; si++) {
          const op = mfn.sites[si]?.[0];
          if (op === "Io_op") hasIoOp = true;
          else if (op === "Async_io_op") hasAsyncIoOp = true;
          else if (op === "Par_map" || op === "Par_reduce") hasParOp = true;
        }
      }
    }
    const isNode = typeof process !== "undefined" && !!process.versions?.node;
    if (isNode && (hasIoOp || hasAsyncIoOp)) {
      this.fs = await import("node:fs").catch(() => null);
      this.childProcess = await import("node:child_process").catch(() => null);
      this.os = await import("node:os").catch(() => null);
      this.path = await import("node:path").catch(() => null);
      if (hasAsyncIoOp) {
        this.netMod = await import("node:net").catch(() => null);
      }
    }
    if (isNode && hasParOp && hasFast && !this.os) {
      this.os = await import("node:os").catch(() => null);
    }
    const spans = metadata.spans.map(entry => {
      if (!Array.isArray(entry) || entry.length !== 5) throw new Error("invalid Keel WASM metadata");
      const [src, start, stop, line, col] = entry;
      if (!Number.isInteger(src) || src < 0 || src >= metadata.sources.length) {
        throw new Error("Keel WASM metadata span source index out of bounds");
      }
      return { source: metadata.sources[src], start, stop, line, col };
    });
    this.schemas = new Map(metadata.schemas.map(entry => {
      if (!Array.isArray(entry) || entry.length !== 3) throw new Error("invalid Keel WASM metadata");
      const [name, kind, fields] = entry;
      if (typeof name !== "string" || (kind !== "record" && kind !== "class" && kind !== "enum") || !Array.isArray(fields)) {
        throw new Error("invalid Keel WASM metadata");
      }
      const indexMap = new Map();
      for (let i = 0; i < fields.length; i++) indexMap.set(fields[i], i);
      return [name, { name, kind, fields, indexMap }];
    }));
    this.schemaTypes = new Map();
    this.hasSchemaTypes = metadata.schema_types !== undefined;
    if (this.hasSchemaTypes) {
      if (!Array.isArray(metadata.schema_types)) throw new Error("invalid Keel WASM schema_types metadata");
      for (let si = 0; si < metadata.schema_types.length; si++) {
        const entry = metadata.schema_types[si];
        if (!Array.isArray(entry) || entry.length !== 3) throw new Error("invalid Keel WASM schema_types entry");
        const [name, kind, entries] = entry;
        if (typeof name !== "string" || (kind !== "class" && kind !== "enum" && kind !== "poly_enum") || !Array.isArray(entries)) {
          throw new Error("invalid Keel WASM schema_types entry");
        }
        if (this.schemaTypes.has(name)) throw new Error("duplicate Keel WASM schema_types entry");
        for (let ei = 0; ei < entries.length; ei++) {
          if (typeof entries[ei] !== "string") throw new Error("invalid Keel WASM schema_types item");
        }
        this.schemaTypes.set(name, { kind, entries });
      }
    }
    const tableLen = exports.__keel_table.length;
    const fnList = [];
    this.functions = new Map(metadata.functions.map((fn, i) => {
      if (!fn || typeof fn !== "object" || typeof fn.name !== "string" ||
          !Array.isArray(fn.sites) || !Array.isArray(fn.edges) || !Array.isArray(fn.tags) ||
          !Number.isInteger(fn.entry) || fn.entry < 0 || fn.entry >= fn.sites.length) {
        throw new Error("invalid Keel WASM metadata");
      }
      if (i >= tableLen) throw new Error("Keel WASM function table index out of bounds");
      const step = exports.__keel_table.get(i);
      if (typeof step !== "function") throw new Error("invalid Keel WASM function table entry");
      const sites = fn.sites.map((packed, pc) => {
        if (packed === null) return null;
        if (!Array.isArray(packed) || packed.length !== 6) throw new Error("invalid Keel WASM metadata");
        const [op, imm, ty, dst, args, at] = packed;
        if (!Number.isInteger(at) || at < 0 || at >= spans.length ||
            !Number.isInteger(dst) || dst < 0 || !Array.isArray(args)) {
          throw new Error("Keel WASM metadata site index out of bounds");
        }
        const argc = args.length;
        return {
          op, imm, ty, dst, args, argc,
          a0: argc > 0 ? args[0] : -1,
          a1: argc > 1 ? args[1] : -1,
          a2: argc > 2 ? args[2] : -1,
          at: spans[at], next: pc + 1, opId: OP_OTHER, aux: null, icSchema: null, icIdx: -1,
        };
      });
      const fastExec = parseFastMetadata(this, fn, metadata, exports, tableLen);
      const fnObj = {
        ...fn, fnIndex: i, sites, step, canSuspend: false, localCanSuspend: false,
        localHasEffPrompt: false, localHasEffPerform: false, localOnlyEffPerform: false,
        mayEffPrompt: false, mayEffPerform: false, mayEff: false, fastExec,
        terms: null, termsDecoded: false,
        vmCode: null, vmAux: null, vmBig: null, vmCall: null, vmSchema: null, vmSites: null, vmEntry: 0, slotCount: 0,
        usesEqHash: false, usesClosures: false, directCallees: [], closureTargets: [], hasUnknownClosure: false,
      };
      fnList.push(fnObj);
      return [fn.name, fnObj];
    }));
    this.fastBase = (this.memory.buffer.byteLength + 7) & ~7;
    this.fastInitBase = this.fastBase;
    this.fastEnd = this.memory.buffer.byteLength;
    this.initializers = new Map(metadata.consts);
    this.stepDecoder = prepareStepDecoder(bytes, fnList.length);
    this.compileSites();
    if (isNode && hasParOp && hasFast) {
      await this.initParWorkers();
    }
  }

  async initParWorkers() {
    const spawned = [];
    try {
      const wt = await import("node:worker_threads");
      if (!wt.isMainThread) return;
      const cpus = this.os?.cpus?.()?.length || 4;
      const nWorkers = Math.min(4, Math.max(2, cpus));
      const url = new URL(import.meta.url);
      this.parClosing = false;
      const readyPromises = [];
      for (let i = 0; i < nWorkers; i++) {
        const w = new wt.Worker(url, {
          workerData: { keelWasmWorker: true, wasmModule: this.wasmModule },
        });
        w.unref?.();
        spawned.push(w);
        let ready = false;
        const p = new Promise((resolve, reject) => {
          const onMsg = msg => {
            if (msg && msg.ready) {
              ready = true;
              w.off("message", onMsg);
              resolve();
            }
          };
          w.on("message", onMsg);
          // Persistent error and unexpected-exit handlers stay attached for the full worker lifetime.
          w.on("error", err => {
            if (!ready) { w.off("message", onMsg); reject(err); }
            else this._onParWorkerFail(w, err);
          });
          w.on("exit", code => {
            if (!ready) { w.off("message", onMsg); reject(new Error("worker exited during startup: " + code)); }
            else if (!this.parClosing) this._onParWorkerFail(w, new Error("worker exited unexpectedly: " + code));
          });
        });
        readyPromises.push(p);
      }
      await Promise.all(readyPromises);
      this.parWorkers = spawned;
    } catch (_) {
      this.parClosing = true;
      this.parWorkers = null;
      await Promise.all(spawned.map(w => w.terminate().catch(() => {})));
    }
  }

  compileSites() { compileSites(this); }
  finalizeReachability(rootNames) { finalizeReachability(this, rootNames); }
  ensureVmOps(fn) { return ensureVmOps(this, fn); }

  tick(frame) {
    const budget = frame.budget;
    if (budget && budget.steps-- === 0) {
      diagnostic("E_CTFE", "constant evaluation step budget exceeded", "initializer", frame.at);
    }
  }

  refreshFastViews() { refreshFastViews(this); }
  ensureFastMem(minBytes) { return ensureFastMem(this, minBytes); }
  compactFastArena() { compactFastArena(this); }
  tryCallFast(fe, args, depth) { return tryCallFast(this, fe, args, depth); }
  callFastC1YJ(fe, obj, depth) { return callFastC1YJ(this, fe, obj, depth); }
  callFastJ1J(fe, a0, depth) { return callFastJ1J(this, fe, a0, depth); }
  callFastJ2J(fe, a0, a1, depth) { return callFastJ2J(this, fe, a0, a1, depth); }
  tryCallFastFromSlots(fe, slots, sargs, offset, nargs, depth) { return tryCallFastFromSlots(this, fe, slots, sargs, offset, nargs, depth); }
  tryCallFastWithPrefix(fe, prefix, slots, sargs, offset, restLen, depth) { return tryCallFastWithPrefix(this, fe, prefix, slots, sargs, offset, restLen, depth); }

  execSlowSyncOp(op, site, slots, a0, a1, bigVal, depth) { return execSlowSyncOp(this, op, site, slots, a0, a1, bigVal, depth); }
  compileSyncVmFn(fn) { return compileSyncVmFn(this, fn); }
  _buildSyncVmFn(fn) { return buildSyncVmFn(this, fn); }
  compileAsyncVmFn(fn) { return compileAsyncVmFn(this, fn); }
  _buildAsyncVmFn(fn) { return buildAsyncVmFn(this, fn); }
  ensureSyncDecoded(fn) { if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn); }
  runSyncVM(baseDepth, entryAt, entryFn, entryArgs, entryNargs, suppressJit = false) { return runSyncVM(this, baseDepth, entryAt, entryFn, entryArgs, entryNargs, suppressJit); }
  *runAsyncVM(task, depth, at, fn, args) { return yield* runAsyncVM(this, task, depth, at, fn, args); }

  callSyncByName(depth, at, name, args) {
    const fn = this.functions.get(name);
    if (!fn) diagnostic("E_RUNTIME", "unknown function " + name, "call", at);
    return this.callSync(null, null, depth, at, fn, args, args.length);
  }

  callSync(task, budget, depth, at, fn, args, nargs) {
    if (depth > (budget ? 64 : this.maxDepth)) {
      if (budget) diagnostic("E_CTFE", "constant evaluation call depth budget exceeded", "initializer", at);
      throw new Panic("stack overflow", at);
    }
    if (nargs !== fn.params.length) diagnostic("E_RUNTIME", "wrong number of arguments for " + fn.name, "call", at);
    if (!budget && !this.inEffPrompt && !fn.mayEff && fn.fastExec && this.maxDepth > 260 && depth < 256) {
      const fastRes = this.tryCallFast(fn.fastExec, args, depth);
      if (fastRes !== FAST_DEOPT_SENTINEL) return fastRes;
    }
    if (!budget && !this.inEffPrompt && !fn.mayEff && !fn.canSuspend) {
      if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn);
      if (fn.terms !== null) return this.runSyncVM(depth, at, fn, args, nargs);
    }
    const id = this.nextId++;
    const slots = [];
    const params = fn.params;
    for (let i = 0; i < nargs; i++) slots[params[i]] = args[i];
    const f = { fn, task, budget, depth, at, slots, pc: fn.entry, guards: [], pending: null, failure: null, result: undefined };
    this.frames[id] = f;
    this.frameCount++;
    this.syncDepth++;
    try {
      for (;;) {
        const status = fn.step(id);
        if (status === DONE) return f.result;
        if (!f.failure || (status !== SUSPENDED && status !== PANICKED)) {
          throw new Error("Keel ABI: step status does not match frame state");
        }
        let failure = f.failure;
        f.failure = null;
        while (f.guards.length) {
          const guard = f.guards.pop();
          if (guard.handler) {
            f.pc = guard.handler[0];
            f.slots[guard.handler[1]] = failure;
            failure = null;
            break;
          }
        }
        if (failure) throw failure;
      }
    } finally {
      this.syncDepth--;
      this.frames[id] = undefined;
      this.frameCount--;
      if (this.frameCount === 0) {
        this.frames.length = 0;
        this.nextId = 1;
      }
    }
  }

  execSyncOp(frame, site, scratch) { return execSyncOp(this, frame, site, scratch); }

  op(frame, pc) {
    if (pc < 0 || pc >= frame.fn.sites.length) invalid("op pc out of bounds");
    const site = frame.fn.sites[pc];
    if (!site) invalid("op at terminator");
    frame.pc = site.next;
    frame.at = site.at;
    const budget = frame.budget;
    if (budget && budget.steps-- === 0) {
      diagnostic("E_CTFE", "constant evaluation step budget exceeded", "initializer", frame.at);
    }
    if (!this.scratch || this.scratchBuffer.byteLength === 0) {
      this.scratchBuffer = this.memory.buffer;
      this.scratch = new Int32Array(this.memory.buffer, 0, 8);
    }
    const scratch = this.scratch;
    if (site.opId !== OP_OTHER) {
      try {
        const res = this.execSyncOp(frame, site, scratch);
        if (res !== NEED_GEN) {
          frame.slots[site.dst] = res;
          return CONTINUE;
        }
      } catch (error) {
        if (!(error instanceof Panic)) throw error;
        frame.failure = error;
        return frame.guards.length ? SUSPENDED : PANICKED;
      }
    }
    const sargs = site.args;
    const args = new Array(sargs.length);
    for (let i = 0; i < sargs.length; i++) {
      args[i] = frame.slots[i < 8 ? scratch[i] : sargs[i]];
    }
    const iterator = this.instruction(frame, site, args);
    try {
      const step = iterator.next();
      if (step.done) {
        frame.slots[site.dst] = step.value;
        return CONTINUE;
      }
      frame.pending = { dst: site.dst, iterator, step };
      return SUSPENDED;
    } catch (error) {
      if (!(error instanceof Panic)) throw error;
      frame.failure = error;
      return frame.guards.length ? SUSPENDED : PANICKED;
    }
  }

  spawnTask(parentTask, at, cb) {
    const child = this.scheduler.launch(parentTask.scope, childTask => {
      let fn = cb._fn;
      if (fn === undefined) fn = cb._fn = this.functions.get(cb.name);
      const caps = cb.captures;
      if (fn && fn.canSuspend && 1 <= this.maxDepth && caps.length === fn.params.length &&
          (typeof process === "undefined" || !process.env || process.env.KEEL_WASM_NO_JIT !== "1")) {
        if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn);
        if (fn.terms !== null) {
          let aj = fn._asyncJit;
          if (aj === undefined) {
            const cnt = (fn._asyncJitCalls = (fn._asyncJitCalls || 0) + 1);
            if (cnt >= 2 || !fn.accepts_cli_args) aj = this.compileAsyncVmFn(fn);
          }
          if (aj) {
            if (typeof process !== "undefined" && process.env && process.env.KEEL_WASM_ASYNC_JIT_TRACE === "1") {
              (globalThis.__keelAsyncJitHits ??= new Set()).add(fn.name);
            }
            const n = caps.length;
            if (n === 0) return aj(this, childTask, 1);
            if (n === 1) return aj(this, childTask, 1, caps[0]);
            if (n === 2) return aj(this, childTask, 1, caps[0], caps[1]);
            if (n === 3) return aj(this, childTask, 1, caps[0], caps[1], caps[2]);
            if (n === 4) return aj(this, childTask, 1, caps[0], caps[1], caps[2], caps[3]);
            if (n === 5) return aj(this, childTask, 1, caps[0], caps[1], caps[2], caps[3], caps[4]);
            if (n === 6) return aj(this, childTask, 1, caps[0], caps[1], caps[2], caps[3], caps[4], caps[5]);
            if (n === 7) return aj(this, childTask, 1, caps[0], caps[1], caps[2], caps[3], caps[4], caps[5], caps[6]);
            if (n === 8) return aj(this, childTask, 1, caps[0], caps[1], caps[2], caps[3], caps[4], caps[5], caps[6], caps[7]);
            return aj(this, childTask, 1, ...caps);
          }
        }
      }
      return this.call(childTask, null, 1, at, cb.name, caps);
    });
    parentTask.scope.push(child);
    return child;
  }

  execAsyncScope(task, depth, at, cb) {
    const nextDepth = depth + 1;
    return scope(at, task, children => {
      let fn = cb._fn;
      if (fn === undefined) fn = cb._fn = this.functions.get(cb.name);
      if (!fn) return this.call(task, null, nextDepth, at, cb.name, cb.captures);
      const caps = cb.captures;
      const capLen = caps.length;
      const hasScopeArg = fn.params.length !== capLen;
      const scopeObj = hasScopeArg ? { k: "scope", children } : undefined;
      const total = hasScopeArg ? capLen + 1 : capLen;
      if (fn.canSuspend && nextDepth < 128 && nextDepth <= this.maxDepth && total === fn.params.length &&
          (typeof process === "undefined" || !process.env || process.env.KEEL_WASM_NO_JIT !== "1")) {
        if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn);
        if (fn.terms !== null) {
          let aj = fn._asyncJit;
          if (aj === undefined) {
            const cnt = (fn._asyncJitCalls = (fn._asyncJitCalls || 0) + 1);
            if (cnt >= 2 || !fn.accepts_cli_args) aj = this.compileAsyncVmFn(fn);
          }
          if (aj) {
            if (typeof process !== "undefined" && process.env && process.env.KEEL_WASM_ASYNC_JIT_TRACE === "1") {
              (globalThis.__keelAsyncJitHits ??= new Set()).add(fn.name);
            }
            if (!hasScopeArg) {
              if (capLen === 0) return aj(this, task, nextDepth);
              if (capLen === 1) return aj(this, task, nextDepth, caps[0]);
              if (capLen === 2) return aj(this, task, nextDepth, caps[0], caps[1]);
              if (capLen === 3) return aj(this, task, nextDepth, caps[0], caps[1], caps[2]);
              if (capLen === 4) return aj(this, task, nextDepth, caps[0], caps[1], caps[2], caps[3]);
              return aj(this, task, nextDepth, ...caps);
            }
            if (capLen === 0) return aj(this, task, nextDepth, scopeObj);
            if (capLen === 1) return aj(this, task, nextDepth, caps[0], scopeObj);
            if (capLen === 2) return aj(this, task, nextDepth, caps[0], caps[1], scopeObj);
            if (capLen === 3) return aj(this, task, nextDepth, caps[0], caps[1], caps[2], scopeObj);
            if (capLen === 4) return aj(this, task, nextDepth, caps[0], caps[1], caps[2], caps[3], scopeObj);
            return aj(this, task, nextDepth, ...caps, scopeObj);
          }
        }
      }
      const cargs = hasScopeArg ? caps.concat([scopeObj]) : caps;
      return this.call(task, null, nextDepth, at, cb.name, cargs);
    });
  }

  *call(task, budget, depth, at, name, args) {
    if (depth > (budget ? 64 : this.maxDepth)) {
      if (budget) diagnostic("E_CTFE", "constant evaluation call depth budget exceeded", "initializer", at);
      throw new Panic("stack overflow", at);
    }
    const fn = this.functions.get(name);
    if (!fn) diagnostic("E_RUNTIME", "unknown function " + name, "call", at);
    if (args.length !== fn.params.length) diagnostic("E_RUNTIME", "wrong number of arguments for " + name, "call", at);
    if (!budget && !this.inEffPrompt && !fn.mayEff && fn.fastExec && this.maxDepth > 260 && depth < 256) {
      const fastRes = this.tryCallFast(fn.fastExec, args, depth);
      if (fastRes !== FAST_DEOPT_SENTINEL) return fastRes;
    }
    if (!budget && !this.inEffPrompt && !fn.mayEff && !fn.canSuspend) {
      if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn);
      if (fn.terms !== null || this.syncDepth < 160) {
        return this.callSync(task, budget, depth, at, fn, args, args.length);
      }
    }
    if (!budget && !this.inEffPrompt && !fn.mayEff) {
      if (!fn.termsDecoded) decodeFnTerms(this.stepDecoder, fn);
      if (fn.terms !== null) {
        if (depth < 128 && (typeof process === "undefined" || !process.env || process.env.KEEL_WASM_NO_JIT !== "1")) {
          let aj = fn._asyncJit;
          if (aj === undefined) {
            const cnt = (fn._asyncJitCalls = (fn._asyncJitCalls || 0) + 1);
            if (cnt >= 2 || !fn.accepts_cli_args) aj = this.compileAsyncVmFn(fn);
          }
          if (aj && args.length === fn.params.length) {
            if (typeof process !== "undefined" && process.env && process.env.KEEL_WASM_ASYNC_JIT_TRACE === "1") {
              (globalThis.__keelAsyncJitHits ??= new Set()).add(fn.name);
            }
            const n = args.length;
            if (n === 0) return yield* aj(this, task, depth);
            if (n === 1) return yield* aj(this, task, depth, args[0]);
            if (n === 2) return yield* aj(this, task, depth, args[0], args[1]);
            if (n === 3) return yield* aj(this, task, depth, args[0], args[1], args[2]);
            if (n === 4) return yield* aj(this, task, depth, args[0], args[1], args[2], args[3]);
            return yield* aj(this, task, depth, ...args);
          }
        }
        return yield* this.runAsyncVM(task, depth, at, fn, args);
      }
    }
    const id = this.nextId++;
    const f = { fn, task, budget, depth, at, slots: [], pc: fn.entry, guards: [], pending: null, failure: null };
    fn.params.forEach((slot, i) => { f.slots[slot] = args[i]; });
    this.frames[id] = f;
    this.frameCount++;
    try {
      for (;;) {
        const status = fn.step(id);
        if (status === DONE) return f.result;
        if (status === SUSPENDED && f.pending) {
          const { dst, iterator, step } = f.pending;
          f.pending = null;
          try {
            f.slots[dst] = yield* resumeInstruction(iterator, step);
            continue;
          } catch (e) {
            if (!(e instanceof Panic)) throw e;
            f.failure = e;
          }
        }
        if (!f.failure || (status !== SUSPENDED && status !== PANICKED)) {
          throw new Error("Keel ABI: step status does not match frame state");
        }
        let failure = f.failure;
        f.failure = null;
        while (f.guards.length) {
          const guard = f.guards.pop();
          if (guard.handler) {
            const [pc, slot] = guard.handler;
            f.pc = pc;
            f.slots[slot] = failure;
            failure = null;
            break;
          }
          const cb = guard.cleanup;
          try { yield this.call(task, budget, depth, failure.at, cb.name, cb.captures); }
          catch (e) {
            if (!(e instanceof Panic)) throw e;
            const messages = failure.suppressed.concat([[e.message, e.at]], e.suppressed);
            failure = new Panic(failure.message, failure.at, messages);
          }
        }
        if (failure) throw failure;
      }
    } finally {
      this.frames[id] = undefined;
      this.frameCount--;
      if (this.frameCount === 0) {
        this.frames.length = 0;
        this.nextId = 1;
      }
    }
  }

  *constant(at, name, evaluate) {
    if (this.constants.has(name)) return this.constants.get(name);
    if (this.active.has(name)) diagnostic("E_CTFE", "cyclic constant " + name, "read", at);
    this.active.add(name);
    try {
      const v = yield evaluate(this.initializers.get(name), []);
      this.constants.set(name, v);
      return v;
    } finally {
      this.active.delete(name);
    }
  }

  execIoOp(budget, at, imm, args) { return execIoOp(this, budget, at, imm, args); }

  *instruction(f, { op, imm, at, ty, discard }, args) {
    const [a, b, c] = args;
    const call = (name, vs) => this.inEffPrompt > 0
      ? { __eff: "call", name, args: vs, depth: f.depth + 1, at }
      : this.call(f.task, f.budget, f.depth + 1, at, name, vs);
    switch (op) {
      case "Literal": return literal(imm);
      case "Const_get":
        if (!f.budget && !this.constants.has(imm)) diagnostic("E_RUNTIME", "missing constant " + imm, "read", at);
        return yield* this.constant(at, imm, call);
      case "Unary":
        if (imm === "!") return !a;
        if (imm === "~") return ~a;
        if (imm === "-") return typeof a === "number" ? -a : intResult(at, null, -a);
        return invalid(imm);
      case "Binary":
        if (imm === "==" || imm === "!=") return (yield* equal(call, false, a, b)) === (imm === "==");
        return binary(at, imm, a, b);
      case "Io_op": return this.execIoOp(f.budget, at, imm, args);
      case "Async_io_op": {
        if (f.budget) diagnostic("E_CTFE", "async IO operation net." + imm + " is not allowed in constant evaluation", "net", at);
        return yield* this.asyncIoOp(imm, args);
      }
      case "Int_op": return numberMember(at, imm, a, b);
      case "Simd_op": return simdOp(at, imm, args);
      case "String_op": case "Slice_op": return stringOp(at, imm, a, b, c);
      case "Tuple_make": return tuple(args);
      case "Tuple_get": return a.items[imm];
      case "Payload": return variantItem(a, imm);
      case "Construct": {
        const schema = this.schemas.get(imm);
        const vals = args.slice(0, schema.fields.length);
        return { k: schema.kind, owner: imm, schema, vals };
      }
      case "Field_get": return field(at, a, imm);
      case "Field_set":
        if (a.k === "class") a.vals[a.schema.indexMap.get(imm)] = b;
        else {
          const record = contents(a);
          const vals = record.vals.slice();
          vals[record.schema.indexMap.get(imm)] = b;
          a.value = { k: record.k, owner: record.owner, schema: record.schema, vals };
        }
        return unit;
      case "Copy": {
        const vals = a.vals.slice();
        const idxMap = a.schema.indexMap;
        for (let i = 0; i < imm.length; i++) vals[idxMap.get(imm[i])] = args[i + 1];
        return { k: a.k, owner: a.owner, schema: a.schema, vals };
      }
      case "Variant": return variant(imm[0], imm[1], args);
      case "Tag_is": return a.tag === imm;
      case "List_make": return list(args);
      case "Index": {
        const v = contents(a);
        if (b.k === "range") return slice(at, v, b, false);
        const i = index(at, length(v), b);
        return v.k === "list" ? v.items[i] : BigInt(v.data[i]);
      }
      case "Collection_new": return newCollection(ty);
      case "Collection_op": case "Builder_op": return yield* collectionMember(at, call, imm, args, discard);
      case "Builder_new": {
        const target = ty.slice("Scoped_mut:".length);
        return newBuilder(a, target);
      }
      case "Builder_freeze": {
        const value = contents(a);
        a.value = undefined;
        return value.k === "byte_builder" ? freezeByteBuilder(value) : value;
      }
      case "Slice_borrow": return slice(at, contents(a), b, true);
      case "Cell_new": return { k: "cell", value: a };
      case "Cell_get": return a.value;
      case "Cell_set": a.value = b; return unit;
      case "Closure_make": return closure(imm, args);
      case "Call_direct": return yield call(imm, args);
      case "Call_indirect":
        if (a && a.k === "cont") return yield { __eff: "resume", cont: a, arg: args[1], at };
        return yield call(a.name, a.captures.concat(args.slice(1)));
      case "Eff_prompt":
        if (this.inEffPrompt > 0) return yield { __eff: "prompt", body: a, handlers: args.slice(1), at };
        return this.runEffPrompt(f.task, f.budget, f.depth, at, a, args.slice(1));
      case "Eff_perform":
        return yield { __eff: "perform", tag: a, opIdx: imm, args: args.slice(1), at };
      case "Evidence_make": return { k: "evidence", name: imm, deps: args };
      case "Call_witness": {
        const name = a.name + "." + imm;
        if (this.functions.has(name)) return yield call(name, a.deps.concat(args.slice(1)));
        if (imm === "show") return scalarString(b);
        if (imm === "eq") return yield* equal(call, true, b, c);
        if (imm === "hash") {
          c.value = yield* hashValue(call, c.value, b);
          return unit;
        }
        return invalid(name);
      }
      case "Defer_push": f.guards.push({ cleanup: a }); return unit;
      case "Defer_run": {
        const cb = f.guards.pop().cleanup;
        if (this.inEffPrompt > 0) {
          yield { __eff: "call", name: cb.name, args: cb.captures, depth: f.depth, at };
          return unit;
        }
        this.scheduler.noImplicitYield++;
        try {
          yield this.call(f.task, f.budget, f.depth, at, cb.name, cb.captures);
        } finally {
          this.scheduler.noImplicitYield--;
        }
        return unit;
      }
      case "Recover_enter": f.guards.push({ handler: imm }); return unit;
      case "Recover_exit": f.guards.pop(); return unit;
      case "Panic": throw new Panic(a, at);
      case "Trace": if (!f.budget) this.trace.push(a); return unit;
      case "Ref_eq": return a === b;
      case "Atomic_op": case "Mutex_op": case "Channel_op": case "Task_op":
        return yield* concurrency(at, call, op, imm, args, this.scheduler);
      case "Async_spawn": {
        const child = this.scheduler.launch(f.task.scope, task => this.call(task, f.budget, 1, at, a.name, a.captures));
        f.task.scope.push(child);
        return child;
      }
      case "Async_await": yield yieldTurn; return a;
      case "Async_scope":
        return yield* scope(at, f.task, children => {
          const params = this.functions.get(a.name).params;
          return call(a.name, params.length === a.captures.length ? a.captures : a.captures.concat([{ k: "scope", children }]));
        });
      case "Par_map": return yield* this.execParMap(f, at, call, a, b);
      case "Par_reduce": return yield* this.execParReduce(f, at, call, a, b);
      default: return invalid(op);
    }
  }

  runEffPrompt(task, budget, baseDepth, entryAt, bodyCb, initHandlers) {
    const rt = this;
    const makeWasmFrame = (name, args, depth, at, after) => {
      if (depth > (budget ? 64 : rt.maxDepth)) {
        if (budget) diagnostic("E_CTFE", "constant evaluation call depth budget exceeded", "initializer", at);
        throw new Panic("stack overflow", at);
      }
      const fn = rt.functions.get(name);
      if (!fn) diagnostic("E_RUNTIME", "unknown function " + name, "call", at);
      if (args.length !== fn.params.length) diagnostic("E_RUNTIME", "wrong number of arguments for " + name, "call", at);
      const id = rt.nextId++;
      const f = { fn, task, budget, depth, at, slots: [], pc: fn.entry, guards: [], pending: null, failure: null, result: undefined };
      fn.params.forEach((slot, i) => { f.slots[slot] = args[i]; });
      rt.frames[id] = f;
      rt.frameCount++;
      return { kind: "wasm", id, fn, f, after };
    };
    const popEffGuard = (fr, tag) => {
      for (let i = fr.f.guards.length - 1; i >= 0; i--) {
        if (fr.f.guards[i].effTag === tag) {
          const hs = fr.f.guards[i].effHandlers;
          fr.f.guards.splice(i, 1);
          return hs;
        }
      }
      invalid("missing lexical effect prompt guard");
    };
    const collectDropDefers = frames => {
      const cbs = [];
      for (let i = frames.length - 1; i >= 0; i--) {
        if (frames[i].kind !== "wasm") continue;
        const gs = frames[i].f.guards;
        for (let j = gs.length - 1; j >= 0; j--) {
          if (gs[j].cleanup) cbs.push(gs[j].cleanup);
        }
      }
      return cbs;
    };
    const releaseFrame = fr => {
      if (fr.kind === "wasm" && rt.frames[fr.id] !== undefined) {
        rt.frames[fr.id] = undefined;
        rt.frameCount--;
      }
    };
    const mergeErr = (prev, err) => {
      if (!prev) return err;
      return new Panic(prev.message, prev.at, prev.suppressed.concat([[err.message, err.at]], err.suppressed));
    };
    const rootTag = rt.nextEffTag++;
    const rootCaller = { kind: "root", f: { guards: [{ effTag: rootTag, effHandlers: initHandlers }] } };
    const stack = [
      rootCaller,
      makeWasmFrame(bodyCb.name, bodyCb.captures.concat([BigInt(rootTag)]), baseDepth + 1, entryAt, { k: "promptExit", tag: rootTag, dst: -1 }),
    ];
    let pendingVal = undefined;
    let pendingErr = null;
    let hasResume = false;
    rt.inEffPrompt++;
    try {
      for (;;) {
        if (stack.length <= 1) {
          if (pendingErr) throw pendingErr;
          return pendingVal;
        }
        const top = stack[stack.length - 1];
        let stepRes = null;
        if (pendingErr) {
          const err = pendingErr;
          pendingErr = null;
          if (top.kind === "wasm") {
            let handled = false;
            while (top.f.guards.length) {
              const g = top.f.guards.pop();
              if (g.handler) {
                top.f.pc = g.handler[0];
                top.f.slots[g.handler[1]] = err;
                handled = true;
                break;
              }
              if (g.cleanup) {
                stack.push(makeWasmFrame(g.cleanup.name, g.cleanup.captures, top.f.depth, err.at, { k: "unwind", primary: err }));
                handled = true;
                break;
              }
            }
            if (handled) continue;
          } else if (top.kind === "gen") {
            try {
              const gs = top.gen.throw(err);
              if (gs.done) {
                stepRes = { kind: "ok", val: gs.value };
              } else if (gs.value && gs.value.__eff) {
                stepRes = { kind: "eff", desc: gs.value, dst: -1 };
              } else if (gs.value && typeof gs.value.next === "function") {
                stack.push({ kind: "gen", gen: gs.value, after: { k: "genNext" } });
                continue;
              } else {
                stepRes = { kind: "ok", val: gs.value };
              }
            } catch (e) {
              if (!(e instanceof Panic)) throw e;
              stepRes = { kind: "err", err: e };
            }
          }
          if (!stepRes) stepRes = { kind: "err", err };
        } else if (top.kind === "wasm") {
          if (hasResume && top.f.pending) {
            const p = top.f.pending;
            hasResume = false;
            try {
              const gs = p.iterator.next(pendingVal);
              if (gs.done) {
                top.f.pending = null;
                top.f.slots[p.dst] = gs.value;
              } else if (gs.value && gs.value.__eff) {
                top.f.pending = { dst: p.dst, iterator: p.iterator };
                stepRes = { kind: "eff", desc: gs.value, dst: p.dst };
              } else if (gs.value && typeof gs.value.next === "function") {
                top.f.pending = { dst: p.dst, iterator: p.iterator };
                stack.push({ kind: "gen", gen: gs.value, after: { k: "genNext" } });
                continue;
              } else {
                top.f.pending = { dst: p.dst, iterator: p.iterator };
                pendingVal = gs.value;
                hasResume = true;
                continue;
              }
            } catch (e) {
              top.f.pending = null;
              if (!(e instanceof Panic)) throw e;
              pendingErr = e;
              continue;
            }
          } else if (hasResume) {
            hasResume = false;
          }
          if (!stepRes) {
            const status = top.fn.step(top.id);
            if (status === DONE) {
              stepRes = { kind: "ok", val: top.f.result };
            } else if (status === SUSPENDED && top.f.pending) {
              const { dst, iterator, step } = top.f.pending;
              if (step.done) {
                top.f.pending = null;
                top.f.slots[dst] = step.value;
                continue;
              }
              if (step.value && step.value.__eff) {
                top.f.pending = { dst, iterator };
                stepRes = { kind: "eff", desc: step.value, dst };
              } else if (step.value && typeof step.value.next === "function") {
                top.f.pending = { dst, iterator };
                stack.push({ kind: "gen", gen: step.value, after: { k: "genNext" } });
                continue;
              } else {
                top.f.pending = { dst, iterator };
                pendingVal = step.value;
                hasResume = true;
                continue;
              }
            } else if (top.f.failure && (status === SUSPENDED || status === PANICKED)) {
              const err = top.f.failure;
              top.f.failure = null;
              pendingErr = err;
              continue;
            } else {
              throw new Error("Keel ABI: step status does not match frame state");
            }
          }
        } else if (top.kind === "gen") {
          try {
            const gs = hasResume ? top.gen.next(pendingVal) : top.gen.next();
            hasResume = false;
            if (gs.done) {
              stepRes = { kind: "ok", val: gs.value };
            } else if (gs.value && gs.value.__eff) {
              stepRes = { kind: "eff", desc: gs.value, dst: -1 };
            } else if (gs.value && typeof gs.value.next === "function") {
              stack.push({ kind: "gen", gen: gs.value, after: { k: "genNext" } });
              continue;
            } else {
              pendingVal = gs.value;
              hasResume = true;
              continue;
            }
          } catch (e) {
            hasResume = false;
            if (!(e instanceof Panic)) throw e;
            stepRes = { kind: "err", err: e };
          }
        }
        if (stepRes.kind === "eff") {
          const d = stepRes.desc;
          if (d.__eff === "call") {
            stack.push(makeWasmFrame(d.name, d.args, d.depth, d.at, { k: "store", dst: stepRes.dst }));
          } else if (d.__eff === "prompt") {
            const tag = rt.nextEffTag++;
            top.f.guards.push({ effTag: tag, effHandlers: d.handlers });
            stack.push(makeWasmFrame(d.body.name, d.body.captures.concat([BigInt(tag)]), top.f.depth + 1, d.at, { k: "promptExit", tag, dst: stepRes.dst }));
          } else if (d.__eff === "resume") {
            const c = d.cont;
            if (c.used) {
              pendingErr = new Panic("continuation already resumed", d.at);
            } else if (c.frames.length === 0) {
              pendingErr = new Panic("empty continuation", d.at);
            } else {
              c.used = true;
              top.f.guards.push({ effTag: c.tag, effHandlers: c.handlers });
              c.frames[0].after = { k: "contExit", tag: c.tag, dst: stepRes.dst };
              for (let i = 0; i < c.frames.length; i++) stack.push(c.frames[i]);
              pendingVal = d.arg;
              hasResume = true;
            }
          } else if (d.__eff === "perform") {
            let pIdx = -1;
            for (let i = stack.length - 1; i >= 0; i--) {
              const gs = stack[i].f?.guards;
              if (!gs) continue;
              for (let j = gs.length - 1; j >= 0; j--) {
                if (gs[j].effTag === Number(d.tag)) { pIdx = i; break; }
              }
              if (pIdx >= 0) break;
            }
            if (pIdx < 0) {
              pendingErr = new Panic("missing lexical effect handler", d.at);
            } else {
              const promptFr = stack[pIdx];
              const handlers = popEffGuard(promptFr, Number(d.tag));
              const origDst = stack[pIdx + 1].after?.dst ?? -1;
              const captured = stack.splice(pIdx + 1);
              const cont = { k: "cont", tag: Number(d.tag), handlers, frames: captured, used: false };
              const hcb = handlers[d.opIdx];
              const hDepth = promptFr.kind === "root" ? baseDepth + 1 : promptFr.f.depth + 1;
              stack.push(makeWasmFrame(hcb.name, hcb.captures.concat(d.args, [cont]), hDepth, d.at, { k: "handlerExit", cont, dst: origDst }));
            }
          }
          continue;
        }
        const done = stack.pop();
        releaseFrame(done);
        const after = done.after;
        if (after.k === "unwind") {
          pendingErr = stepRes.kind === "err" ? mergeErr(after.primary, stepRes.err) : after.primary;
        } else if (after.k === "dropDefers") {
          const nextErr = stepRes.kind === "err" ? mergeErr(after.err, stepRes.err) : after.err;
          if (after.idx < after.cbs.length) {
            const cb = after.cbs[after.idx];
            const dDepth = stack[stack.length - 1].kind === "root" ? baseDepth : stack[stack.length - 1].f.depth;
            stack.push(makeWasmFrame(cb.name, cb.captures, dDepth, entryAt, { k: "dropDefers", cbs: after.cbs, idx: after.idx + 1, err: nextErr, val: after.val, dst: after.dst }));
          } else if (nextErr) {
            pendingErr = nextErr;
          } else {
            pendingVal = after.val;
            hasResume = true;
          }
        } else if (after.k === "handlerExit") {
          if (!after.cont.used) {
            after.cont.used = true;
            const cbs = collectDropDefers(after.cont.frames);
            for (const cf of after.cont.frames) releaseFrame(cf);
            if (cbs.length > 0) {
              const cb = cbs[0];
              const dDepth = stack[stack.length - 1].kind === "root" ? baseDepth : stack[stack.length - 1].f.depth;
              stack.push(makeWasmFrame(cb.name, cb.captures, dDepth, entryAt, { k: "dropDefers", cbs, idx: 1, err: stepRes.kind === "err" ? stepRes.err : null, val: stepRes.kind === "ok" ? stepRes.val : undefined, dst: after.dst }));
              continue;
            }
          }
          if (stepRes.kind === "err") pendingErr = stepRes.err;
          else { pendingVal = stepRes.val; hasResume = true; }
        } else {
          if (after.k === "promptExit" || after.k === "contExit") {
            popEffGuard(stack[stack.length - 1], after.tag);
          }
          if (stepRes.kind === "err") pendingErr = stepRes.err;
          else { pendingVal = stepRes.val; hasResume = true; }
        }
      }
    } finally {
      rt.inEffPrompt--;
      if (rt.frameCount === 0) { rt.frames.length = 0; rt.nextId = 1; }
    }
  }

  _mapNetError(error) { return mapNetError(error); }
  _wrapStream(socket) { return wrapStream(this, socket); }
  _takeStreamBytes(st, need) { return takeStreamBytes(st, need); }
  syncNetOp(imm, a, b) { return syncNetOp(this, imm, a, b); }
  *asyncIoOp(imm, args) { return yield* asyncIoOp(this, imm, args); }
  *execParMap(f, at, call, recv, cb) { return yield* execParMap(this, f, at, call, recv, cb); }
  *execParReduce(f, at, call, recv, cb) { return yield* execParReduce(this, f, at, call, recv, cb); }

  initConsts() {
    for (const name of this.initializers.keys()) {
      if (this.constants.has(name)) continue;
      const budget = { steps: 10000 };
      try {
        this.scheduler.run(task => this.constant(noSpan, name, (fn, vs) => this.call(task, budget, 1, noSpan, fn, vs)));
      } catch (e) {
        if (!(e instanceof Panic)) throw e;
        diagnostic("E_CTFE", "constant " + name + " panicked: " + e.message, "panic", e.at);
      }
    }
  }

  run(entry, userArgs = []) {
    this.finalizeReachability([entry]);
    this.initConsts();
    const fn = this.functions.get(entry);
    const initArgs =
      fn && fn.accepts_cli_args === true && fn.params.length === 1
        ? [list(Array.from(userArgs, String))]
        : [];
    return this.scheduler.run(task => scope(noSpan, task, () => this.call(task, null, 1, noSpan, entry, initArgs)));
  }

  async runAsync(entry, userArgs = []) {
    this.finalizeReachability([entry]);
    this.initConsts();
    this.allowAsyncIo = true;
    const fn = this.functions.get(entry);
    const initArgs =
      fn && fn.accepts_cli_args === true && fn.params.length === 1
        ? [list(Array.from(userArgs, String))]
        : [];
    return await this.scheduler.runAsync(task => scope(noSpan, task, () => this.call(task, null, 1, noSpan, entry, initArgs)));
  }
}

export async function createKeelInstance(wasmBytes, manifest, options = {}) {
  if (!Array.isArray(manifest) || manifest.length === 0) {
    throw new TypeError("createKeelInstance requires a non-empty export manifest");
  }
  const rt = new Runtime(options);
  await rt.load(wasmBytes instanceof Uint8Array ? wasmBytes : new Uint8Array(wasmBytes));
  const manifestIrNames = manifest.filter(s => s && typeof s.irName === "string").map(s => s.irName);
  rt.finalizeReachability(manifestIrNames);
  try {
    rt.initConsts();
  } catch (e) {
    if (e instanceof Panic || e?.code === "E_CTFE" || e?.code === "E_RUNTIME") {
      throw new KeelPanicError(e.message, e.at ?? noSpan, e.suppressed ?? [], e.code ?? "E_CTFE");
    }
    throw e;
  } finally {
    rt.scheduler.ready = new Fifo();
    rt.frames.length = 0;
    rt.frameCount = 0;
    rt.nextId = 1;
  }

  let disposed = false;
  let lastTrace = [];
  let lastOutput = [];

  const VALID_SCALARS = new Set(["bool", "int", "float", "rune", "string", "bytes"]);
  const VALID_RETS = new Set(["unit", "bool", "int", "float", "rune", "string", "bytes"]);
  const snapshots = [];
  const seenNames = new Set();
  for (const spec of manifest) {
    if (!spec || typeof spec.name !== "string" || typeof spec.irName !== "string" || !Array.isArray(spec.params)) {
      throw new TypeError("invalid export manifest entry");
    }
    const exportName = spec.name;
    const irName = spec.irName;
    if (RESERVED_INSTANCE_PROPS.has(exportName)) {
      throw new TypeError(`export name '${exportName}' collides with reserved JS/ESM property`);
    }
    if (seenNames.has(exportName)) {
      throw new TypeError(`duplicate export name '${exportName}' in manifest`);
    }
    seenNames.add(exportName);
    if (!rt.functions.has(irName)) {
      throw new Error(`exported function '${exportName}' (${irName}) not found in WASM module`);
    }
    const paramTypes = spec.params.map(p => {
      if (typeof p !== "string" || !VALID_SCALARS.has(p)) {
        throw new TypeError(`invalid parameter type '${p}' in export '${exportName}'`);
      }
      return p;
    });
    let retSpec;
    if (typeof spec.ret === "string" && VALID_RETS.has(spec.ret)) {
      retSpec = spec.ret;
    } else if (
      spec.ret && typeof spec.ret === "object" &&
      spec.ret.kind === "result_str" &&
      typeof spec.ret.ok === "string" && VALID_RETS.has(spec.ret.ok)
    ) {
      retSpec = Object.freeze({ kind: "result_str", ok: spec.ret.ok });
    } else {
      throw new TypeError(`invalid return descriptor in export '${exportName}'`);
    }
    snapshots.push({ exportName, irName, paramTypes: Object.freeze(paramTypes), retSpec });
  }

  const api = Object.create(null);
  for (const { exportName, irName, paramTypes, retSpec } of snapshots) {
    const expectedArity = paramTypes.length;
    api[exportName] = (...jsArgs) => {
      if (disposed) throw new Error("Keel instance disposed");
      if (jsArgs.length !== expectedArity) {
        throw new TypeError(`${exportName}: expected ${expectedArity} argument(s), got ${jsArgs.length}`);
      }
      const keelArgs = new Array(expectedArity);
      for (let i = 0; i < expectedArity; i++) {
        keelArgs[i] = marshalJsToKeel(paramTypes[i], jsArgs[i], exportName, i);
      }
      rt.trace = [];
      rt.output = [];
      rt.outputBytes = 0;
      try {
        const raw = rt.scheduler.run(task =>
          scope(noSpan, task, () => rt.call(task, null, 1, noSpan, irName, keelArgs))
        );
        lastTrace = rt.trace.slice();
        lastOutput = rt.output.slice();
        return marshalKeelRetToJs(retSpec, raw, exportName);
      } catch (e) {
        lastTrace = rt.trace.slice();
        lastOutput = rt.output.slice();
        if (e instanceof Panic || e?.code === "E_CTFE" || e?.code === "E_RUNTIME") {
          throw new KeelPanicError(e.message, e.at ?? noSpan, e.suppressed ?? [], e.code ?? "E_PANIC");
        }
        throw e;
      } finally {
        rt.scheduler.ready = new Fifo();
        rt.frames.length = 0;
        rt.nextId = 1;
      }
    };
  }
  api.lastTrace = () => lastTrace.slice();
  api.lastOutput = () => lastOutput.slice();
  api.dispose = () => {
    disposed = true;
    rt.closeResources().catch(() => {});
    rt.frames.length = 0;
    rt.scheduler.ready = new Fifo();
  };
  return Object.freeze(api);
}

export async function runKeelWasm(wasmBytes, options = {}) {
  const rt = new Runtime(options);
  await rt.load(wasmBytes instanceof Uint8Array ? wasmBytes : new Uint8Array(wasmBytes));
  let result;
  try {
    const entry = options.entry ?? rt.defaultEntry ?? "main";
    const args = Array.isArray(options.args) ? options.args : [];
    result = { status: "ok", value: show(await rt.runAsync(entry, args)) };
  } catch (e) {
    if (!(e instanceof Panic) && e.code !== "E_CTFE" && e.code !== "E_RUNTIME") throw e;
    const suppressed = e.suppressed ?? [];
    result = { status: "panic", failure: {
      primary: e.message, at: e.at, suppressed,
    } };
  } finally {
    await rt.closeResources();
  }
  return { ...result, trace: rt.trace, output: rt.output, dbg: [] };
}

// Node.js worker_threads kernel runner + CLI runner (browser-safe via dynamic imports, zero eval)
if (typeof process !== "undefined" && process.versions?.node) {
  const wt = await import("node:worker_threads").catch(() => null);
  if (wt && !wt.isMainThread && wt.workerData?.keelWasmWorker) {
    const dummyRt = { pc: () => 0, op: () => 0, truth: () => 0, tag: () => 0, edge: () => {}, finish: () => {}, tick: () => {} };
    const inst = await WebAssembly.instantiate(wt.workerData.wasmModule, { keel_rt: dummyRt });
    const mem = inst.exports.memory;
    const table = inst.exports.__keel_table;
    const base = (mem.buffer.byteLength + 7) & ~7;
    try { mem.grow(64); } catch (_) {}
    const end = mem.buffer.byteLength;
    const scratchI32 = new Int32Array(mem.buffer, 0, 8);
    wt.parentPort.on("message", msg => {
      if (!msg || msg.mode !== "map_i64") return;
      try {
        const ffn = table.get(msg.tableIdx);
        if (typeof ffn !== "function") {
          wt.parentPort.postMessage({ id: msg.id, deopt: true, error: "invalid fast table entry" });
          return;
        }
        const inI64 = new BigInt64Array(msg.inSab);
        const outI64 = new BigInt64Array(msg.outSab);
        scratchI32[7] = 0;
        let deopt = false;
        for (let i = msg.start; i < msg.end; i++) {
          const r = ffn(inI64[i], 1, base, end);
          if (scratchI32[7] !== 0) {
            scratchI32[7] = 0;
            deopt = true;
            break;
          }
          outI64[i] = r;
        }
        wt.parentPort.postMessage({ id: msg.id, deopt });
      } catch (err) {
        scratchI32[7] = 0;
        wt.parentPort.postMessage({ id: msg.id, deopt: true, error: String(err?.message || err) });
      }
    });
    wt.parentPort.postMessage({ ready: true });
  } else if (process.argv[1]) {
    const isMain = import.meta.main ?? await (async () => {
      const { fileURLToPath } = await import("node:url");
      const { realpathSync } = await import("node:fs");
      try {
        return realpathSync(fileURLToPath(import.meta.url)) === realpathSync(process.argv[1]);
      } catch {
        return false;
      }
    })();
    if (isMain) {
      const { readFile } = await import("node:fs/promises");
      const file = process.argv[2];
      if (!file) {
        console.error("usage: node runtime/keel_wasm_host.mjs <path.wasm>");
        process.exitCode = 2;
      } else {
        const bytes = await readFile(file);
        const opts = { liveStdin: true, allowNet: true };
        if (process.env.KEEL_WASM_ENTRY) opts.entry = process.env.KEEL_WASM_ENTRY;
        if (process.env.KEEL_WASM_ARGS_JSON) opts.args = JSON.parse(process.env.KEEL_WASM_ARGS_JSON);
        const res = await runKeelWasm(new Uint8Array(bytes), opts);
        if (process.env.KEEL_WASM_ASYNC_JIT_TRACE === "1") {
          const hits = Array.from(globalThis.__keelAsyncJitHits || []);
          process.stderr.write("KEEL_ASYNC_JIT_HITS=" + JSON.stringify(hits) + "\n");
        }
        process.stdout.write(JSON.stringify(res) + "\n");
      }
    }
  }
}
