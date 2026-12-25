// Keel WebAssembly host cooperative scheduler, task lifecycle, structured scopes, and concurrency ops.
import { noSpan, unit, invalid, Panic } from "./abi.mjs";
import { none, some, ok, err, intOp } from "./values_collections.mjs";

// Ring-buffer FIFO: O(1) push/take with zero array reversals or per-batch allocations.
class Fifo {
  constructor() {
    this.buf = new Array(16);
    this.head = 0;
    this.tail = 0;
    this.count = 0;
  }

  get length() {
    return this.count;
  }

  push(value) {
    const cap = this.buf.length;
    if (this.count === cap) {
      const next = new Array(cap << 1);
      const h = this.head;
      const first = cap - h;
      for (let i = 0; i < first; i++) next[i] = this.buf[h + i];
      for (let i = 0; i < h; i++) next[first + i] = this.buf[i];
      this.buf = next;
      this.head = 0;
      this.tail = cap;
    }
    this.buf[this.tail] = value;
    this.tail = (this.tail + 1) & (this.buf.length - 1);
    this.count++;
  }

  take() {
    if (this.count === 0) return undefined;
    const h = this.head;
    const val = this.buf[h];
    this.buf[h] = undefined;
    this.head = (h + 1) & (this.buf.length - 1);
    this.count--;
    return val;
  }
}

// A yielded generator is a call on the current task. A yielded registration
// parks the whole task. Only a park gives another task a turn.
const park = register => ({ register, isIo: false });
const parkIo = register => ({ register, isIo: true });
const yieldTurn = Object.freeze({ yieldOnly: true });

class Scheduler {
  constructor() {
    this.ready = new Fifo();
    this.pendingAsync = 0;
    this.vmTicks = 4096;
    this.chanTicks = 8;
    this.noImplicitYield = 0;
    this._waitResolve = null;
  }

  notifyIo() {
    if (this._waitResolve) {
      const r = this._waitResolve;
      this._waitResolve = null;
      r();
    }
  }

  finish(task, outcome) {
    task.outcome = outcome;
    task.interrupt = null;
    for (const wake of task.waiters) wake();
    task.waiters.clear();
  }

  launch(scope, body) {
    const task = {
      k: "task", scope, joined: false, waiters: new Set(), outcome: null,
      interrupt: reason => this.finish(task, { failure: reason }), pending: null, stack: [],
      yielded: false,
    };
    this.ready.push(() => {
      if (task.outcome) return;
      task.interrupt = null;
      task.stack.push(body(task));
      this.drive(task);
    });
    return task;
  }

  drive(task, method = "next", value) {
    while (task.stack.length) {
      const gen = task.stack[task.stack.length - 1];
      let step;
      try {
        step = gen[method](value);
      } catch (error) {
        task.stack.pop();
        if (!task.stack.length) {
          if (!(error instanceof Panic)) throw error;
          this.finish(task, { failure: error });
          return;
        }
        method = "throw";
        value = error;
        continue;
      }
      method = "next";
      value = undefined;
      if (step.done) {
        task.stack.pop();
        value = step.value;
      } else if (step.value === yieldTurn) {
        if (task.pending) {
          const reason = task.pending;
          task.pending = null;
          method = "throw";
          value = reason;
          continue;
        }
        task.yielded = true;
        this.ready.push(task);
        return;
      } else if (step.value.register) {
        this.suspend(task, step.value.register, step.value.isIo === true);
        return;
      } else {
        task.stack.push(step.value);
      }
    }
    this.finish(task, { value });
  }

  suspend(task, register, isIo = false) {
    let waiting = true, runnable = true, settled = false;
    if (isIo) this.pendingAsync++;
    const settleIo = () => {
      if (isIo && !settled) {
        settled = true;
        this.pendingAsync--;
      }
    };
    const wake = value => {
      if (!waiting) return false;
      waiting = false;
      settleIo();
      this.ready.push(() => {
        if (!runnable) return;
        task.interrupt = null;
        this.drive(task, "next", value);
      });
      if (isIo) this.notifyIo();
      return true;
    };
    const unregister = register(wake);
    task.interrupt = reason => {
      if (waiting) unregister?.();
      waiting = runnable = false;
      settleIo();
      task.interrupt = null;
      this.ready.push(() => this.drive(task, "throw", reason));
      if (isIo) this.notifyIo();
    };
    if (task.pending) {
      const reason = task.pending;
      task.pending = null;
      task.interrupt(reason);
    }
  }

  _drainStep() {
    this.chanTicks = 8;
    const item = this.ready.take();
    if (typeof item === "function") {
      item();
    } else {
      item.yielded = false;
      if (item.outcome) return;
      if (item.pending) {
        const reason = item.pending;
        item.pending = null;
        this.drive(item, "throw", reason);
      } else {
        this.drive(item, "next", undefined);
      }
    }
  }

  run(body) {
    const root = this.launch([], body);
    while (!root.outcome) {
      if (!this.ready.length) {
        const reason = new Panic("async deadlock: no runnable tasks", noSpan);
        if (!root.interrupt) throw reason;
        root.interrupt(reason);
      }
      this._drainStep();
    }
    if (root.outcome.failure) throw root.outcome.failure;
    return root.outcome.value;
  }

  async runAsync(body) {
    const root = this.launch([], body);
    while (!root.outcome) {
      // A ready task can keep requeueing itself while a timer or socket waits.
      let turns = 64;
      while (!root.outcome && this.ready.length) {
        this._drainStep();
        if (this.pendingAsync && --turns === 0 && !root.outcome && this.ready.length) {
          await new Promise(resolve => {
            if (typeof setImmediate === "function") setImmediate(resolve);
            else setTimeout(resolve, 0);
          });
          turns = 64;
        }
      }
      if (root.outcome) break;
      if (this.pendingAsync > 0) {
        await new Promise(resolve => { this._waitResolve = resolve; });
        this._waitResolve = null;
      } else {
        const reason = new Panic("async deadlock: no runnable tasks", noSpan);
        if (!root.interrupt) throw reason;
        root.interrupt(reason);
      }
    }
    if (root.outcome.failure) throw root.outcome.failure;
    return root.outcome.value;
  }
}

function cancel(at, t) {
  if (t.outcome) return;
  const reason = new Panic("cancelled", at);
  if (t.interrupt) t.interrupt(reason);
  else t.pending = reason;
}

function* waitTask(t) {
  if (!t.outcome) yield park(wake => {
    t.waiters.add(wake);
    return () => t.waiters.delete(wake);
  });
  return t.outcome;
}

function* scope(at, task, body) {
  const previous = task.scope, children = [];
  task.scope = children;
  let value, failure;
  const addFailure = f => {
    const messages = f.message === "cancelled" ? f.suppressed : [[f.message, f.at], ...f.suppressed];
    if (!messages.length) return;
    if (failure) failure = new Panic(failure.message, failure.at, failure.suppressed.concat(messages));
    else failure = new Panic(messages[0][0], messages[0][1], messages.slice(1));
  };
  try {
    try { value = yield body(children); }
    catch (e) {
      if (!(e instanceof Panic)) throw e;
      failure = e;
    }
    while (children.length) {
      const batch = children.splice(0).reverse();
      for (const child of batch) cancel(at, child);
      for (const child of batch) {
        for (;;) {
          try {
            const outcome = yield* waitTask(child);
            if (outcome.failure && !child.joined) addFailure(outcome.failure);
            break;
          } catch (e) {
            if (!(e instanceof Panic)) throw e;
            addFailure(e);
            cancel(at, child);
          }
        }
      }
    }
  } finally {
    task.scope = previous;
  }
  if (failure) throw failure;
  return value;
}

function* concurrency(at, call, op, imm, args, scheduler = null) {
  const [a, b, c] = args;
  switch (op) {
    case "Atomic_op":
      switch (imm) {
        case "new": return { k: "atomic", value: a };
        case "load": return a.value;
        case "store": a.value = b; return unit;
        case "compare_exchange": {
          const old = a.value;
          if (old !== b) return err(old);
          a.value = c;
          return ok(old);
        }
        case "fetch_add": {
          const old = a.value;
          a.value = intOp(at, null, "add", old, b);
          return old;
        }
      }
      break;
    case "Mutex_op":
      switch (imm) {
        case "new": return { k: "mutex", value: a, locked: false, poisoned: false };
        case "get": return a.mutex.value;
        case "set": a.mutex.value = b; return unit;
        case "with_lock":
          if (a.poisoned) throw new Panic("mutex poisoned", at);
          if (a.locked) throw new Panic("mutex already locked", at);
          a.locked = true;
          if (scheduler) scheduler.noImplicitYield++;
          try {
            return yield call(b.name, b.captures.concat([{ k: "guard", mutex: a }]));
          } catch (e) {
            if (e instanceof Panic) a.poisoned = true;
            throw e;
          } finally {
            if (scheduler) scheduler.noImplicitYield--;
            a.locked = false;
          }
      }
      break;
    case "Channel_op":
      switch (imm) {
        case "new": return { k: "channel", messages: new Fifo(), readers: new Set(), closed: false };
        case "send":
          if (a.closed) throw new Panic("send on closed channel", at);
          for (const wake of a.readers) {
            a.readers.delete(wake);
            if (wake(some(b))) return unit;
          }
          a.messages.push(b);
          return unit;
        case "recv":
          if (a.messages.length) return some(a.messages.take());
          if (a.closed) return none;
          return yield park(wake => {
            a.readers.add(wake);
            return () => a.readers.delete(wake);
          });
        case "close":
          a.closed = true;
          for (const wake of a.readers) wake(none);
          a.readers.clear();
          return unit;
      }
      break;
    case "Task_op":
      if (imm === "cancel") { cancel(at, a); return unit; }
      if (imm === "join") {
        const result = yield* waitTask(a);
        a.joined = true;
        return result.failure ? err(result.failure) : ok(result.value);
      }
  }
  return invalid(op + " " + imm);
}

function* resumeInstruction(iterator, step) {
  // op() consumed the first step inside Wasm to distinguish an immediate
  // value from a suspension. Forward the remaining sends and throws here.
  while (!step.done) {
    let value;
    try { value = yield step.value; }
    catch (e) {
      step = iterator.throw(e);
      continue;
    }
    step = iterator.next(value);
  }
  return step.value;
}

export {
  Fifo, park, parkIo, yieldTurn, Scheduler,
  cancel, waitTask, scope, concurrency, resumeInstruction,
};
