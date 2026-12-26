// Keel WebAssembly host stdio, filesystem, process, environment, timer, and TCP networking operations.
import {
  utf8Encoder, utf8Decoder,
  MAX_STDIN_LINE_BYTES, MAX_STDIN_BYTES,
  isWellFormedUtf16, writeAllSync, binaryString, rawLinuxEnv,
  bytesEqual, bytesCompare, emptyU8,
  unit, list, tuple, bytes, invalid, diagnostic, HAS_NODE_BUFFER,
} from "./abi.mjs";
import { none, some, ok, err, appendBytes } from "./values_collections.mjs";
import { Fifo, parkIo } from "./scheduler_async.mjs";

// All three reads share the unread suffix, including any body bytes in
// the same chunk as a header. Only refill on demand, never wait for EOF
// when a line or a fixed-size body is already complete.
export function readStdin(rt, op, count) {
  const line = op === "read_stdin_line";
  const binary = op === "read_stdin_bytes";
  if (binary && count < 0n) return err("io error");
  if (binary && count === 0n) return ok(bytes(new Uint8Array()));
  if (typeof rt.stdinSource === "string") {
    if (!isWellFormedUtf16(rt.stdinSource)) {
      rt.stdinSource = new Uint8Array();
      return err("invalid UTF-8");
    }
    rt.stdinSource = utf8Encoder.encode(rt.stdinSource);
  }
  if (!(rt.stdinSource instanceof Uint8Array)) return err("io error");
  const result = { data: new Uint8Array(), used: 0 };
  const maxCap = line ? MAX_STDIN_LINE_BYTES : MAX_STDIN_BYTES;
  const requested = binary ? Number(count) : maxCap;
  const limit = Math.min(requested, maxCap);
  let sawNewline = false;
  while (result.used < limit) {
    if (rt.stdinPos === rt.stdinSource.length) {
      if (!rt.liveStdin) {
        if (line && !result.used) return ok(none);
        break;
      }
      if (!rt.fs) return err("io error");
      const chunk = new Uint8Array(8192);
      try {
        const n = rt.fs.readSync(0, chunk, 0, chunk.length, null);
        rt.stdinSource = chunk.subarray(0, n);
        rt.stdinPos = 0;
        if (n === 0) rt.liveStdin = false;
      } catch (error) {
        if (error.code === "EINTR" || error.code === "EAGAIN") continue;
        return err("io error");
      }
    }
    const input = rt.stdinSource;
    const lf = line ? input.indexOf(10, rt.stdinPos) : -1;
    const rem = limit - result.used;
    const end = lf >= 0 && lf - rt.stdinPos <= rem ? lf : Math.min(input.length, rt.stdinPos + rem);
    appendBytes(result, input.subarray(rt.stdinPos, end));
    rt.stdinPos = end;
    if (lf >= 0 && lf === end) {
      rt.stdinPos++;
      if (result.used && result.data[result.used - 1] === 13) result.used--;
      sawNewline = true;
      break;
    }
  }
  if (line && !sawNewline && result.used >= MAX_STDIN_LINE_BYTES) {
    if (rt.stdinPos < rt.stdinSource.length) {
      if (rt.stdinSource[rt.stdinPos] === 10) {
        rt.stdinPos++;
        if (result.used && result.data[result.used - 1] === 13) result.used--;
      } else {
        return err("io error");
      }
    } else if (rt.liveStdin) {
      return err("io error");
    }
  }
  if (!line && !binary && result.used >= MAX_STDIN_BYTES &&
      (rt.stdinPos < rt.stdinSource.length || rt.liveStdin)) {
    return err("io error");
  }
  const data = result.data.subarray(0, result.used);
  if (binary) return ok(bytes(data));
  try {
    const text = utf8Decoder.decode(data);
    return ok(line ? some(text) : text);
  } catch (error) {
    if (!(error instanceof TypeError)) throw error;
    return err("invalid UTF-8");
  }
}

export function execIoOp(rt, budget, at, imm, args) {
  if (budget) diagnostic("E_CTFE", "IO operation io." + imm + " is not allowed in constant evaluation", "io", at);
  const a = args[0], b = args[1], c = args[2];
  if (imm === "net_close" || imm === "net_shutdown_write" || imm === "net_local_addr" ||
      imm === "net_peer_addr" || imm === "net_tcp_set_nodelay") {
    return syncNetOp(rt, imm, a, b);
  }
  if (imm === "println" || imm === "eprintln" || imm === "write_stdout_bytes") {
    const stderr = imm === "eprintln";
    const line = imm === "write_stdout_bytes" ? null : a + "\n";
    const encoded = line === null ? a.data : utf8Encoder.encode(line);
    if (rt.captureOutput) {
      if (rt.outputBytes + encoded.length > rt.maxOutputBytes) return err("io error");
      rt.outputBytes += encoded.length;
      rt.output.push([stderr ? "stderr" : "stdout", line ?? binaryString(encoded)]);
      return ok(unit);
    }
    if (!rt.fs) return err("io error");
    return writeAllSync(rt.fs, stderr ? 2 : 1, encoded) ? ok(unit) : err("io error");
  }
  if (imm === "read_stdin" || imm === "read_stdin_line" || imm === "read_stdin_bytes") {
    return readStdin(rt, imm, a);
  }
  const node = typeof process !== "undefined" && process.versions?.node;
  if (imm === "platform") {
    if (!node) return tuple(["wasm", "wasm32"]);
    const os = process.platform === "win32" ? "windows" : process.platform === "darwin" ? "macos" : process.platform;
    return tuple([os, process.arch === "x64" ? "x86_64" : process.arch]);
  }
  if (imm === "pid") return node ? BigInt(process.pid) : 0n;
  if (imm === "monotonic_ns") return node ? process.hrtime.bigint() : 0n;
  if (!rt.fs) return err("io error");
  const mapOsError = (error) => {
    if (error?.code === "ENOENT") return "missing";
    if (error?.code === "EACCES" || error?.code === "EPERM") return "denied";
    if (error?.code === "EEXIST") return "exists";
    if (error?.code === "ENOTDIR") return "not a directory";
    if (error?.code === "ENOTEMPTY") return "not empty";
    if (error?.code === "ERR_ENCODING_INVALID_ENCODED_DATA") return "invalid UTF-8";
    return "io error";
  };
  const realpath = path => utf8Decoder.decode(rt.fs.realpathSync.native(path, { encoding: "buffer" }));
  const mapSpawnError = (error) => {
    if (error?.code === "ENOENT") return "missing";
    if (error?.code === "EACCES" || error?.code === "EPERM") return "denied";
    return "io error";
  };
  const envKey = k => process.platform === "win32" ? k.toUpperCase() : k;
  const isReservedEnv = k => envKey(k).startsWith("KEEL_RT_");
  const validEnvKey = k => k !== "" && !k.includes("\0") && !k.includes("=") && !isReservedEnv(k);
  const readRawEnvBytes = (key) => {
    const wanted = utf8Encoder.encode(key);
    for (const [name, value] of rawLinuxEnv(rt.fs)) {
      if (bytesEqual(name, wanted)) return value;
    }
    if (process.platform !== "win32" && rt.childProcess) {
      try {
        const pr = rt.childProcess.spawnSync("/usr/bin/printenv", [key], {
          shell: false,
          stdio: ["ignore", "pipe", "ignore"],
        });
        if (!pr.error && pr.status === 0 && pr.stdout) {
          const buf = new Uint8Array(pr.stdout.buffer, pr.stdout.byteOffset, pr.stdout.byteLength);
          return buf.length > 0 && buf[buf.length - 1] === 0x0a ? buf.subarray(0, buf.length - 1) : buf;
        }
      } catch (_) {}
    }
    return null;
  };
  const validEnvValue = (key, v) => {
    if (!isWellFormedUtf16(v)) return false;
    if (v.includes("\uFFFD")) {
      const rawVal = readRawEnvBytes(key);
      if (rawVal) {
        try { utf8Decoder.decode(rawVal); }
        catch (error) {
          if (!(error instanceof TypeError)) throw error;
          return false;
        }
      }
    }
    return true;
  };
  if (imm === "get_env") {
    if (a === "" || a.includes("\0") || a.includes("=")) return err("io error");
    if (isReservedEnv(a)) return ok(none);
    if (!Object.hasOwn(process.env, a)) return ok(none);
    const v = process.env[a];
    if (v === undefined) return ok(none);
    return validEnvValue(a, v) ? ok(some(v)) : err("invalid UTF-8");
  }
  if (imm === "all_env") {
    for (const [name] of rawLinuxEnv(rt.fs)) {
      try { utf8Decoder.decode(name); }
      catch (error) { return err(mapOsError(error)); }
    }
    const entries = Object.entries(process.env).filter(([k]) => validEnvKey(k));
    for (const [key, value] of entries) {
      if (!isWellFormedUtf16(key) || !validEnvValue(key, value)) return err("invalid UTF-8");
    }
    entries.sort(([x], [y]) => bytesCompare(utf8Encoder.encode(x), utf8Encoder.encode(y)));
    return ok(list(entries.map(tuple)));
  }
  if (imm === "realpath" || imm === "executable_path") {
    const path = imm === "realpath" ? a : process.execPath;
    if (path === "" || path.includes("\0")) return err("io error");
    try { return ok(realpath(path)); }
    catch (error) { return err(mapOsError(error)); }
  }
  if (imm === "create_file_excl") {
    if (a === "" || a.includes("\0")) return err("io error");
    try {
      rt.fs.writeFileSync(a, b.data, { flag: "wx" });
      return ok(unit);
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "file_lock" || imm === "file_unlock") {
    return err("io error");
  }
  if (imm === "current_dir") {
    try {
      const cwd = process.cwd();
      if (!isWellFormedUtf16(cwd)) return err("invalid UTF-8");
      return ok(cwd);
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "read_dir") {
    if (a === "" || a.includes("\0")) return err("io error");
    try {
      const rawNames = rt.fs.readdirSync(a, { encoding: "buffer" });
      const decoded = [];
      for (const buf of rawNames) {
        try { decoded.push(utf8Decoder.decode(buf)); }
        catch (error) {
          if (!(error instanceof TypeError)) throw error;
          return err("invalid UTF-8");
        }
      }
      decoded.sort((x, y) => bytesCompare(utf8Encoder.encode(x), utf8Encoder.encode(y)));
      return ok(list(decoded));
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "create_dir" || imm === "remove_dir" || imm === "remove_file") {
    if (a === "" || a.includes("\0")) return err("io error");
    try {
      if (imm === "create_dir") rt.fs.mkdirSync(a);
      else if (imm === "remove_dir") rt.fs.rmdirSync(a);
      else rt.fs.unlinkSync(a);
      return ok(unit);
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "rename") {
    if (a === "" || b === "" || a.includes("\0") || b.includes("\0")) return err("io error");
    try {
      rt.fs.renameSync(a, b);
      return ok(unit);
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "metadata") {
    if (a === "" || a.includes("\0")) return err("io error");
    try {
      const st = rt.fs.lstatSync(a, { bigint: true });
      const kind = st.isFile() ? "file" : st.isDirectory() ? "dir" : st.isSymbolicLink() ? "symlink" : "other";
      return ok(tuple([kind, st.size]));
    } catch (error) {
      return err(mapOsError(error));
    }
  }
  if (imm === "run" || imm === "run_with") {
    if (!rt.childProcess || a === "" || a.includes("\0")) return err("io error");
    const withOptions = imm === "run_with";
    if (b.items.some(item => item.includes("\0"))) return err("io error");
    const variables = new Map();
    for (const [k, v] of Object.entries(process.env)) {
      if (validEnvKey(k)) variables.set(envKey(k), [k, v]);
    }
    let program = a, cwd, timeout = 0;
    if (withOptions) {
      for (const { items: [k, opt] } of args[3].items) {
        if (!validEnvKey(k)) continue;
        if (opt.tag === "None") variables.delete(envKey(k));
        else {
          const v = opt.a0;
          if (v.includes("\0")) return err("io error");
          variables.set(envKey(k), [k, v]);
        }
      }
      if (args[4].tag === "Some") {
        cwd = args[4].a0;
        if (cwd === "" || cwd.includes("\0")) return err("io error");
        try { cwd = realpath(cwd); }
        catch (error) { return err(mapOsError(error)); }
      }
      if (args[5] > 0n) timeout = Math.min(Number(args[5]), Number.MAX_SAFE_INTEGER);
      const windows = process.platform === "win32";
      if (!a.includes("/") && !(windows && a.includes("\\"))) {
        if (!rt.path) return err("io error");
        const path = variables.get("PATH")?.[1] ?? (windows ? "" : "/bin:/usr/bin");
        const name = windows && !rt.path.extname(a) ? a + ".exe" : a;
        let failure = "missing";
        program = undefined;
        for (const dir of path.split(rt.path.delimiter)) {
          let directory = dir || ".";
          if (cwd && !rt.path.isAbsolute(directory)) directory = cwd + rt.path.sep + directory;
          const candidate = directory + rt.path.sep + name;
          try {
            if (!rt.fs.statSync(candidate).isFile()) {
              failure = "denied";
              continue;
            }
            rt.fs.accessSync(candidate, rt.fs.constants.X_OK);
            program = candidate;
            break;
          } catch (error) {
            if (mapSpawnError(error) === "denied") failure = "denied";
          }
        }
        if (!program) return err(failure);
      }
    }
    const maxPerStream = 16 * 1024 * 1024;
    const childEnv = Object.fromEntries(variables.values());
    if (withOptions && timeout > 0) {
      const supScript = [
        'const fs=require("node:fs"),cp=require("node:child_process");',
        'const raw=fs.readFileSync(0);',
        'const mlen=raw.readUInt32BE(0);',
        'const meta=JSON.parse(raw.subarray(4,4+mlen).toString("utf8"));',
        'const input=raw.subarray(4+mlen);',
        'const win=process.platform==="win32";',
        'let child,sin=null,timedOut=false,overflow=false,errorCode=null,done=false,closed=false,closeCode=null,closeSig=null,stdinDone=(input.length===0);',
        'const outC=[],errC=[];let outN=0,errN=0;',
        'const killTree=()=>{if(!child||!child.pid)return;if(win){try{cp.spawnSync("taskkill",["/T","/F","/PID",String(child.pid)],{stdio:"ignore",windowsHide:true});}catch{}try{child.kill("SIGKILL");}catch{}}else{try{process.kill(-child.pid,"SIGKILL");}catch{try{child.kill("SIGKILL");}catch{}}}};',
        'const writeAll=(fd,b)=>{for(let off=0;off<b.length;){const n=fs.writeSync(fd,b,off,b.length-off);if(n<=0)break;off+=n;}};',
        'const finish=(status,signal)=>{if(done)return;done=true;if(timer)clearTimeout(timer);try{sin&&sin.destroy();}catch{}if(child){try{child.stdin&&child.stdin.destroy();}catch{}try{child.stdout&&child.stdout.destroy();}catch{}try{child.stderr&&child.stderr.destroy();}catch{}}const ob=(timedOut||overflow)?Buffer.alloc(0):Buffer.concat(outC,outN);const eb=(timedOut||overflow)?Buffer.alloc(0):Buffer.concat(errC,errN);const h=Buffer.from(JSON.stringify({timedOut,overflow,errorCode,status,signal,outLen:ob.length,errLen:eb.length}),"utf8");const lb=Buffer.alloc(4);lb.writeUInt32BE(h.length,0);writeAll(1,lb);writeAll(1,h);writeAll(1,ob);writeAll(1,eb);process.exit(0);};',
        'const MAX_TIMER=2147483647,deadline=performance.now()+meta.timeout;let timer=null;',
        'const armTimer=()=>{const rem=deadline-performance.now();if(rem<=0){timedOut=true;killTree();finish(null,"SIGKILL");return;}timer=setTimeout(armTimer,Math.min(rem,MAX_TIMER));};armTimer();',
        'try{child=cp.spawn(meta.program,meta.args,{shell:false,detached:!win,stdio:["pipe","pipe","pipe"],env:meta.env,cwd:meta.cwd,windowsHide:true});}catch(e){errorCode=e&&e.code||"EIO";finish(null,null);}',
        'const maybeFinish=()=>{if(closed&&stdinDone)finish(closeCode,closeSig);};',
        'sin=child.stdin;child.stdin=null;',
        'child.on("error",(e)=>{errorCode=e&&e.code||"EIO";finish(null,null);});',
        'sin.on("error",()=>{stdinDone=true;maybeFinish();});',
        'sin.on("finish",()=>{stdinDone=true;maybeFinish();});',
        'sin.on("close",()=>{stdinDone=true;maybeFinish();});',
        'child.stdout.on("data",(d)=>{outN+=d.length;if(outN>meta.maxPerStream){overflow=true;killTree();finish(null,"SIGKILL");return;}outC.push(d);});',
        'child.stderr.on("data",(d)=>{errN+=d.length;if(errN>meta.maxPerStream){overflow=true;killTree();finish(null,"SIGKILL");return;}errC.push(d);});',
        'child.on("close",(code,sig)=>{closed=true;closeCode=code;closeSig=sig;maybeFinish();});',
        'if(input.length>0)sin.end(input);else sin.end();',
      ].join("\n");
      const metaBytes = utf8Encoder.encode(JSON.stringify({
        program, args: b.items, env: childEnv, cwd, timeout, maxPerStream,
      }));
      const req = new Uint8Array(4 + metaBytes.length + c.data.length);
      new DataView(req.buffer).setUint32(0, metaBytes.length, false);
      req.set(metaBytes, 4);
      req.set(c.data, 4 + metaBytes.length);
      let sup;
      try {
        sup = rt.childProcess.spawnSync(process.execPath, ["-e", supScript], {
          shell: false,
          stdio: ["pipe", "pipe", "ignore"],
          input: req,
          maxBuffer: maxPerStream * 2 + 65536,
          timeout: Math.min(timeout + 15000, Number.MAX_SAFE_INTEGER),
          killSignal: "SIGKILL",
        });
      } catch (error) {
        return err(mapSpawnError(error));
      }
      if (sup.error?.code === "ETIMEDOUT") return err("timeout");
      if (sup.error || sup.status !== 0 || !sup.stdout || sup.stdout.length < 4) return err("io error");
      const raw = new Uint8Array(sup.stdout.buffer, sup.stdout.byteOffset, sup.stdout.byteLength);
      const hlen = new DataView(raw.buffer, raw.byteOffset, 4).getUint32(0, false);
      if (4 + hlen > raw.length) return err("io error");
      const hdr = JSON.parse(utf8Decoder.decode(raw.subarray(4, 4 + hlen)));
      if (hdr.overflow) return err("io error");
      if (hdr.timedOut) return err("timeout");
      if (hdr.errorCode) return err(mapSpawnError({ code: hdr.errorCode }));
      const outStart = 4 + hlen;
      const errStart = outStart + hdr.outLen;
      if (errStart + hdr.errLen > raw.length) return err("io error");
      const outB = raw.slice(outStart, errStart);
      const errB = raw.slice(errStart, errStart + hdr.errLen);
      let code;
      if (hdr.status !== null && hdr.status !== undefined) {
        code = BigInt(hdr.status);
      } else if (hdr.signal) {
        const sigNum = rt.os?.constants?.signals?.[hdr.signal] ?? 0;
        code = BigInt(128 + sigNum);
      } else {
        code = 1n;
      }
      return ok(tuple([code, bytes(outB), bytes(errB)]));
    }
    let res;
    try {
      res = rt.childProcess.spawnSync(program, b.items, {
        shell: false,
        stdio: [withOptions ? "pipe" : "ignore", "pipe", "pipe"],
        input: withOptions ? c.data : undefined,
        maxBuffer: maxPerStream * 2 + 1,
        env: childEnv,
        cwd, timeout, killSignal: "SIGKILL",
      });
    } catch (error) {
      return err(mapSpawnError(error));
    }
    const outB = res.stdout ? new Uint8Array(res.stdout.buffer, res.stdout.byteOffset, res.stdout.byteLength) : new Uint8Array(0);
    const errB = res.stderr ? new Uint8Array(res.stderr.buffer, res.stderr.byteOffset, res.stderr.byteLength) : new Uint8Array(0);
    if (outB.length > maxPerStream || errB.length > maxPerStream) return err("io error");
    if (res.error?.code === "ETIMEDOUT") return err("timeout");
    const earlyClose = withOptions && res.status !== null &&
      (res.error?.code === "EPIPE" || res.error?.code === "EOF");
    if (res.error && !earlyClose) return err(mapSpawnError(res.error));
    let code;
    if (res.status !== null) {
      code = BigInt(res.status);
    } else if (res.signal) {
      const sigNum = rt.os?.constants?.signals?.[res.signal] ?? 0;
      code = BigInt(128 + sigNum);
    } else {
      code = 1n;
    }
    return ok(tuple([code, bytes(outB), bytes(errB)]));
  }
  if ((imm === "read_file_bytes" || imm === "write_file_bytes") &&
      (a === "" || a.includes("\0"))) return err("io error");
  let fileBytes;
  try {
    if (imm === "write_file" || imm === "write_file_bytes") {
      const payload = imm === "write_file" ? utf8Encoder.encode(b) : b.data;
      const fd = rt.fs.openSync(a, "w");
      try {
        if (!writeAllSync(rt.fs, fd, payload)) return err("io error");
      } finally {
        rt.fs.closeSync(fd);
      }
      return ok(unit);
    }
    if (imm !== "read_file" && imm !== "read_file_bytes") return invalid(imm);
    const fd = rt.fs.openSync(a, "r");
    try {
      const st = rt.fs.fstatSync(fd);
      if (st.isFile()) {
        const sz = st.size;
        if (sz === 0) {
          fileBytes = emptyU8;
        } else {
          const buf = HAS_NODE_BUFFER ? Buffer.allocUnsafe(sz) : new Uint8Array(sz);
          let off = 0;
          while (off < sz) {
            const n = rt.fs.readSync(fd, buf, off, sz - off, null);
            if (n <= 0) break;
            off += n;
          }
          fileBytes = new Uint8Array(buf.buffer, buf.byteOffset, off);
        }
      } else {
        const raw = rt.fs.readFileSync(fd);
        fileBytes = new Uint8Array(raw.buffer, raw.byteOffset, raw.byteLength);
      }
    } finally {
      rt.fs.closeSync(fd);
    }
  } catch (error) {
    if (error.code === "ENOENT" && (imm === "read_file" || imm === "read_file_bytes")) return err("missing");
    if (error.code === "EACCES" || error.code === "EPERM") return err("denied");
    return err("io error");
  }
  if (imm === "read_file_bytes") return ok(bytes(fileBytes));
  try { return ok(utf8Decoder.decode(fileBytes)); }
  catch (error) {
    if (!(error instanceof TypeError)) throw error;
    return err("invalid UTF-8");
  }
}

export function mapNetError(error) {
  const code = error?.code;
  if (code === "EADDRINUSE") return "in use";
  if (code === "ECONNREFUSED") return "refused";
  if (code === "EPIPE" || code === "ECONNRESET" || code === "ERR_STREAM_WRITE_AFTER_END") return "broken pipe";
  if (code === "ETIMEDOUT") return "timeout";
  if (code === "EADDRNOTAVAIL" || code === "EINVAL") return "invalid address";
  return "io error";
}

export function wrapStream(rt, socket) {
  try { socket.setNoDelay(true); } catch (_) {}
  const st = {
    kind: "stream",
    socket,
    chunks: new Fifo(),
    chunkOff: 0,
    eof: false,
    error: null,
    closed: false,
    readWaiters: new Set(),
    localIp: socket.localAddress || "127.0.0.1",
    localPort: socket.localPort || 0,
    peerIp: socket.remoteAddress || "127.0.0.1",
    peerPort: socket.remotePort || 0,
  };
  const drain = () => {
    while (st.readWaiters.size > 0) {
      if (st.chunks.length === 0 && !st.eof && !st.closed && !st.error) break;
      const w = st.readWaiters.values().next().value;
      st.readWaiters.delete(w);
      if (st.chunks.length > 0) {
        w.wake(ok(bytes(takeStreamBytes(st, w.need))));
      } else if (st.error) {
        w.wake(err(mapNetError(st.error)));
      } else {
        w.wake(ok(bytes(emptyU8)));
      }
    }
  };
  socket.on("data", buf => {
    st.chunks.push(new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength));
    drain();
  });
  socket.on("end", () => { st.eof = true; drain(); });
  socket.on("close", () => { st.eof = true; st.closed = true; drain(); });
  socket.on("error", e => { st.error = e; st.eof = true; drain(); });
  const h = rt.nextNetHandle++;
  rt.netHandles.set(h, st);
  return [h, st];
}

export function takeStreamBytes(st, need) {
  const front = st.chunks.buf[st.chunks.head];
  const avail = front.length - st.chunkOff;
  if (avail <= need) {
    st.chunks.take();
    const out = st.chunkOff === 0 ? front : front.subarray(st.chunkOff);
    st.chunkOff = 0;
    return out;
  }
  const out = front.subarray(st.chunkOff, st.chunkOff + need);
  st.chunkOff += need;
  return out;
}

export function syncNetOp(rt, imm, a, b) {
  if (!rt.netMod || !rt.allowAsyncIo || !rt.allowNet) return err("unsupported");
  const entry = rt.netHandles.get(a);
  if (!entry) return err("io error");
  if (imm === "net_close") {
    rt.netHandles.delete(a);
    entry.closed = true;
    if (entry.kind === "listener") {
      try { entry.server.close(); } catch (_) {}
      for (const w of entry.waiters) w(err("io error"));
      entry.waiters.clear();
    } else {
      try { entry.socket.destroy(); } catch (_) {}
      for (const w of entry.readWaiters) w.wake(ok(bytes(emptyU8)));
      entry.readWaiters.clear();
    }
    return ok(unit);
  }
  if (imm === "net_shutdown_write") {
    if (entry.kind !== "stream" || entry.closed) return err("io error");
    try { entry.socket.end(); return ok(unit); }
    catch (e) { return err(mapNetError(e)); }
  }
  if (imm === "net_local_addr") {
    if (entry.kind === "listener") {
      const addr = entry.server.address();
      if (!addr || typeof addr === "string") return err("io error");
      return ok(tuple([addr.address, BigInt(addr.port)]));
    }
    const ip = entry.socket.localAddress || entry.localIp;
    const port = entry.socket.localPort || entry.localPort;
    return ok(tuple([ip, BigInt(port)]));
  }
  if (imm === "net_peer_addr") {
    if (entry.kind !== "stream") return err("io error");
    const ip = entry.socket.remoteAddress || entry.peerIp;
    const port = entry.socket.remotePort || entry.peerPort;
    return ok(tuple([ip, BigInt(port)]));
  }
  if (imm === "net_tcp_set_nodelay") {
    if (entry.kind !== "stream" || entry.closed) return err("io error");
    try { entry.socket.setNoDelay(Boolean(b)); return ok(unit); }
    catch (e) { return err(mapNetError(e)); }
  }
  return err("unsupported");
}

export function* asyncIoOp(rt, imm, args) {
  const [a, b] = args;
  if (imm === "sleep_ms") {
    if (!rt.allowAsyncIo || !rt.allowNet) return err("unsupported");
    if (a < 0n) return err("invalid argument");
    const ms = Number(a);
    return yield parkIo(wake => {
      let entry;
      if (ms <= 0 && typeof setImmediate === "function") {
        const id = setImmediate(() => {
          rt.activeTimers.delete(entry);
          wake(ok(unit));
        });
        entry = { id, isImm: true };
        rt.activeTimers.add(entry);
        return () => { rt.activeTimers.delete(entry); clearImmediate(id); };
      }
      const id = setTimeout(() => {
        rt.activeTimers.delete(entry);
        wake(ok(unit));
      }, Math.min(ms, 2147483647));
      entry = { id, isImm: false };
      rt.activeTimers.add(entry);
      return () => { rt.activeTimers.delete(entry); clearTimeout(id); };
    });
  }
  if (!rt.netMod || !rt.allowAsyncIo || !rt.allowNet) return err("unsupported");
  if (imm === "tcp_listen") {
    if (typeof a !== "string" || a === "" || a.includes("\0") || b < 0n || b > 65535n) {
      return err("invalid address");
    }
    const server = rt.netMod.createServer({ allowHalfOpen: true, pauseOnConnect: false });
    const entry = { kind: "listener", server, queue: new Fifo(), waiters: new Set(), closed: false };
    server.on("connection", socket => {
      const [sh, st] = wrapStream(rt, socket);
      const item = tuple([sh, st.peerIp, BigInt(st.peerPort)]);
      if (entry.waiters.size > 0) {
        const wake = entry.waiters.values().next().value;
        entry.waiters.delete(wake);
        if (wake(ok(item))) return;
      }
      entry.queue.push(item);
    });
    server.on("close", () => {
      entry.closed = true;
      for (const w of entry.waiters) w(err("io error"));
      entry.waiters.clear();
    });
    return yield parkIo(wake => {
      const onListen = () => {
        server.off("error", onErr);
        const h = rt.nextNetHandle++;
        rt.netHandles.set(h, entry);
        wake(ok(h));
      };
      const onErr = e => {
        server.off("listening", onListen);
        try { server.close(); } catch (_) {}
        wake(err(mapNetError(e)));
      };
      server.once("listening", onListen);
      server.once("error", onErr);
      try { server.listen({ host: a, port: Number(b), exclusive: true }); }
      catch (e) { onErr(e); }
      return () => {
        server.off("listening", onListen);
        server.off("error", onErr);
        try { server.close(); } catch (_) {}
      };
    });
  }
  if (imm === "tcp_accept") {
    const entry = rt.netHandles.get(a);
    if (!entry || entry.kind !== "listener" || entry.closed) return err("io error");
    if (entry.queue.length > 0) return ok(entry.queue.take());
    return yield parkIo(wake => {
      entry.waiters.add(wake);
      return () => entry.waiters.delete(wake);
    });
  }
  if (imm === "tcp_connect") {
    if (typeof a !== "string" || a === "" || a.includes("\0") || b < 1n || b > 65535n) {
      return err("invalid address");
    }
    return yield parkIo(wake => {
      let socket;
      try {
        socket = rt.netMod.createConnection({ host: a, port: Number(b), allowHalfOpen: true });
      } catch (e) {
        wake(err(mapNetError(e)));
        return () => {};
      }
      const onConnect = () => {
        socket.off("error", onErr);
        const [sh] = wrapStream(rt, socket);
        wake(ok(sh));
      };
      const onErr = e => {
        socket.off("connect", onConnect);
        try { socket.destroy(); } catch (_) {}
        wake(err(mapNetError(e)));
      };
      socket.once("connect", onConnect);
      socket.once("error", onErr);
      return () => {
        socket.off("connect", onConnect);
        socket.off("error", onErr);
        try { socket.destroy(); } catch (_) {}
      };
    });
  }
  if (imm === "tcp_read") {
    const st = rt.netHandles.get(a);
    if (!st || st.kind !== "stream") return err("io error");
    if (b <= 0n) return ok(bytes(emptyU8));
    const need = Math.min(Number(b), 4 * 1024 * 1024);
    if (st.chunks.length > 0) return ok(bytes(takeStreamBytes(st, need)));
    if (st.error) return err(mapNetError(st.error));
    if (st.eof || st.closed) return ok(bytes(emptyU8));
    return yield parkIo(wake => {
      const waiter = { wake, need };
      st.readWaiters.add(waiter);
      return () => st.readWaiters.delete(waiter);
    });
  }
  if (imm === "tcp_write") {
    const st = rt.netHandles.get(a);
    if (!st || st.kind !== "stream" || st.closed || st.socket.destroyed) return err("broken pipe");
    const raw = b.data;
    if (raw.length === 0) return ok(0n);
    let wroteOk;
    try { wroteOk = st.socket.write(raw); }
    catch (e) { return err(mapNetError(e)); }
    if (wroteOk) return ok(BigInt(raw.length));
    return yield parkIo(wake => {
      const onDrain = () => { cleanup(); wake(ok(BigInt(raw.length))); };
      const onErr = e => { cleanup(); wake(err(mapNetError(e))); };
      const onClose = () => { cleanup(); wake(err("broken pipe")); };
      const cleanup = () => {
        st.socket.off("drain", onDrain);
        st.socket.off("error", onErr);
        st.socket.off("close", onClose);
      };
      st.socket.once("drain", onDrain);
      st.socket.once("error", onErr);
      st.socket.once("close", onClose);
      return cleanup;
    });
  }
  return err("unsupported");
}
