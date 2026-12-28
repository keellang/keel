import java.io.Closeable;
import java.io.IOException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.concurrent.ForkJoinPool;
import java.util.concurrent.ForkJoinTask;
import java.util.concurrent.RecursiveTask;

/** Async concurrency primitives: mutexes, channels, tasks, scopes, parMap/parReduce, async I/O, atomics. */
final class KeelAsyncOps {
    private KeelAsyncOps() {}

    public static int mutexNew(KeelRt rt, KeelRt.Frame f, Object initVal, int dst, int nextPc, int spanId) {
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, new KeelRt.KMutex(initVal));
    }
    public static int mutexGet(KeelRt rt, KeelRt.Frame f, Object gObj, int dst, int nextPc, int spanId) {
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, ((KeelRt.KGuard) gObj).mutex.contents);
    }
    public static int mutexSet(KeelRt rt, KeelRt.Frame f, Object gObj, Object val, int dst, int nextPc, int spanId) {
        ((KeelRt.KGuard) gObj).mutex.contents = val;
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
    }
    public static int mutexWithLock(KeelRt rt, KeelRt.Frame f, Object mObj, Object cbObj, int dst, int nextPc, int spanId) {
        KeelRt.KMutex m = (KeelRt.KMutex) mObj;
        if (m.poisoned) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, KeelRt.failure(spanId, "mutex poisoned"));
        if (m.locked) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, KeelRt.failure(spanId, "mutex already locked"));
        KeelRt.KClosure cb = (KeelRt.KClosure) cbObj;
        if (!rt.bounded && f.depth < rt.maxDepth && rt.curStack != null) {
            KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
            if (fi != null && cb.caps.length + 1 == fi.paramSlots.length) {
                m.locked = true;
                KeelRt.Frame cf = rt.borrowFrame(cb.fnId, f.depth + 1, m.unlockCont, fi.slotCount, spanId);
                int[] pslots = fi.paramSlots;
                Object[] cslots = cf.slots;
                int clen = cb.caps.length;
                for (int i = 0; i < clen; i++) cslots[pslots[i]] = cb.caps[i];
                cslots[pslots[clen]] = m.guard;
                int st;
                try {
                    st = rt.dispatch.call(cb.fnId, rt, cf, 0);
                } catch (KeelRt.GuestPanic gp) {
                    if (cf.guardTop == 0) {
                        m.locked = false;
                        m.poisoned = true;
                        rt.recycleFrame(cf);
                        return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, gp.failure);
                    }
                    f.dst = dst; f.pc = nextPc; f.spanId = spanId;
                    rt.curStack.add(cf);
                    KeelSchedOps.unwindFrame(rt, cf, gp.failure);
                    return KeelRt.ST_STEP;
                }
                if (st == KeelRt.ST_RETURN) {
                    m.locked = false;
                    Object res = rt.retVal;
                    rt.recycleFrame(cf);
                    return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
                }
                if (st == KeelRt.ST_ERR && cf.guardTop == 0) {
                    m.locked = false;
                    m.poisoned = true;
                    KeelRt.KFailure err = rt.errVal;
                    rt.errVal = null;
                    rt.recycleFrame(cf);
                    return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, err);
                }
                f.dst = dst; f.pc = nextPc; f.spanId = spanId;
                rt.curStack.add(cf);
                KeelSchedOps.stepToCtrlFields(rt, st);
                return KeelRt.ST_STEP;
            }
        }
        m.locked = true;
        return KeelSchedOps.handInvoke(rt, f, dst, nextPc, spanId,
            cb.fnId, KeelColOps.concatArgs(cb.caps, m.guard), f.depth + 1, m.unlockCont);
    }
    public static int mutexOp(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("new".equals(op)) return mutexNew(rt, f, args[0], dst, nextPc, spanId);
        if ("get".equals(op)) return mutexGet(rt, f, args[0], dst, nextPc, spanId);
        if ("set".equals(op)) return mutexSet(rt, f, args[0], args[1], dst, nextPc, spanId);
        if ("with_lock".equals(op)) return mutexWithLock(rt, f, args[0], args[1], dst, nextPc, spanId);
        throw new IllegalStateException("unknown mutex op: " + op);
    }
    public static int channelNew(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId) {
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, new KeelRt.KChannel());
    }
    public static int channelSend(KeelRt rt, KeelRt.Frame f, Object chObj, Object val, int dst, int nextPc, int spanId) {
        KeelRt.KChannel ch = (KeelRt.KChannel) chObj;
        if (ch.closed) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, KeelRt.failure(spanId, "send on closed channel"));
        if (!ch.readers.isEmpty()) {
            int reader = ch.readers.pollFirst();
            KeelRt.Fiber rf = rt.getFiber(reader);
            rf.wokenVal = val instanceof Long ? KeelRt.someI64((Long) val) : KeelRt.some(val);
            rf.status = KeelRt.Fiber.WOKEN;
            KeelSchedOps.enqueue(rt, reader);
        } else {
            ch.send(val);
        }
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
    }
    public static int channelRecv(KeelRt rt, KeelRt.Frame f, Object chObj, int dst, int nextPc, int spanId) {
        KeelRt.KChannel ch = (KeelRt.KChannel) chObj;
        if (ch.longs != null && ch.longs.size != 0)
            return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.someI64(ch.longs.poll()));
        if (ch.msgs != null && !ch.msgs.isEmpty()) {
            Object mv = ch.msgs.pollFirst();
            return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.some(mv == KeelRt.KChannel.NULL_MSG ? null : mv));
        }
        if (ch.closed) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.OPT_NONE);
        ch.readers.addLast(rt.currentFiber);
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        cf.waitChan = ch;
        KeelSchedOps.suspendFast(rt, KeelRt.Fiber.RECEIVING);
        return KeelSchedOps.handParked(f, dst, nextPc, spanId);
    }
    public static int channelClose(KeelRt rt, KeelRt.Frame f, Object chObj, int dst, int nextPc, int spanId) {
        KeelRt.KChannel ch = (KeelRt.KChannel) chObj;
        ch.closed = true;
        while (!ch.readers.isEmpty()) {
            int reader = ch.readers.pollFirst();
            KeelRt.Fiber rf = rt.getFiber(reader);
            rf.wokenVal = KeelRt.OPT_NONE;
            rf.status = KeelRt.Fiber.WOKEN;
            KeelSchedOps.enqueue(rt, reader);
        }
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
    }
    public static int channelOp(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("new".equals(op)) return channelNew(rt, f, dst, nextPc, spanId);
        if ("send".equals(op)) return channelSend(rt, f, args[0], args[1], dst, nextPc, spanId);
        if ("recv".equals(op)) return channelRecv(rt, f, args[0], dst, nextPc, spanId);
        if ("close".equals(op)) return channelClose(rt, f, args[0], dst, nextPc, spanId);
        throw new IllegalStateException("unknown channel op: " + op);
    }
    public static int taskJoin(KeelRt rt, KeelRt.Frame f, Object hObj, int dst, int nextPc, int spanId) {
        KeelRt.KTask h = (KeelRt.KTask) hObj;
        if (h.done) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelSchedOps.joined(h));
        KeelRt.Fiber tf = rt.getFiber(h.id);
        tf.waiters.addLast(rt.currentFiber);
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        cf.joinTarget = h;
        KeelSchedOps.suspendFast(rt, KeelRt.Fiber.JOINING);
        return KeelSchedOps.handParked(f, dst, nextPc, spanId);
    }
    public static int taskCancel(KeelRt rt, KeelRt.Frame f, Object hObj, int dst, int nextPc, int spanId) {
        KeelRt.KTask h = (KeelRt.KTask) hObj;
        if (!h.done) KeelSchedOps.interrupt(rt, h.id, KeelRt.failure(spanId, "cancelled"));
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
    }
    public static int taskOp(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("join".equals(op)) return taskJoin(rt, f, args[0], dst, nextPc, spanId);
        if ("cancel".equals(op)) return taskCancel(rt, f, args[0], dst, nextPc, spanId);
        throw new IllegalStateException("unknown task op: " + op);
    }
    public static int asyncAwait(KeelRt rt, KeelRt.Frame f, Object val, int dst, int nextPc, int spanId) {
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        if (cf.pending != null) {
            KeelRt.KFailure p = cf.pending;
            cf.pending = null;
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, p);
        }
        if (rt.readySize == 0) {
            return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, val);
        }
        cf.wokenVal = val;
        KeelSchedOps.suspendFast(rt, KeelRt.Fiber.WOKEN);
        return KeelSchedOps.handParked(f, dst, nextPc, spanId);
    }
    public static int asyncScope(KeelRt rt, KeelRt.Frame f, Object cbObj, int dst, int nextPc, int spanId) {
        KeelRt.KClosure cb = (KeelRt.KClosure) cbObj;
        KeelRt.Fiber owner = rt.getFiber(rt.currentFiber);
        int gid = rt.nextGroup++;
        rt.putGroup(gid, new KeelRt.Group(owner.group, spanId));
        owner.group = gid;
        KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
        Object[] args = (fi != null && fi.paramSlots.length == cb.caps.length) ? cb.caps : KeelColOps.concatArgs(cb.caps, new KeelRt.KScope(gid));
        return KeelSchedOps.handInvoke(rt, f, dst, nextPc, spanId, cb.fnId, args, f.depth + 1, KeelRt.Cont.CONT_SCOPE_EXIT);
    }
    public static int asyncPool(KeelRt rt, KeelRt.Frame f, Object threadsObj, Object cbObj, int dst, int nextPc, int spanId) {
        long threads = ((Long) threadsObj).longValue();
        if (threads <= 0L) {
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, KeelRt.failure(spanId, "async.pool requires threads >= 1"));
        }
        return asyncScope(rt, f, cbObj, dst, nextPc, spanId);
    }
    static KeelRt.KFailure runParChunk(KeelRt rt, KeelRt.KList list, KeelRt.KClosure cb, int start, int end, int spanId, int depth, Object[] out) {
        KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
        int capsLen = cb.caps.length;
        int[] pslots = fi.paramSlots;
        KeelRt.Frame frame = new KeelRt.Frame(cb.fnId, depth, KeelRt.Cont.CONT_STORE, fi.slotCount, spanId);
        Object[] fslots = frame.slots;
        for (int c = 0; c < capsLen; c++) fslots[pslots[c]] = cb.caps[c];
        int itemSlot = pslots[capsLen];
        ArrayList<KeelRt.Frame> stk = null;
        for (int i = start; i < end; i++) {
            frame.pc = 0;
            frame.dst = -1;
            frame.spanId = spanId;
            frame.clearGuards();
            fslots[itemSlot] = list.getObj(i);
            int st;
            try {
                st = rt.dispatch.call(cb.fnId, rt, frame, 0);
            } catch (KeelRt.GuestPanic gp) {
                return gp.failure;
            }
            if (st == KeelRt.ST_RETURN) {
                out[i] = rt.retVal;
            } else {
                if (stk == null) stk = new ArrayList<KeelRt.Frame>(4);
                else stk.clear();
                stk.add(frame);
                KeelSchedOps.stepToCtrlFields(rt, st);
                int resKind = KeelSchedOps.drive(rt, stk);
                Object resVal = rt.ctrlVal;
                KeelRt.KFailure resErr = rt.ctrlErr;
                rt.ctrlVal = null;
                rt.ctrlErr = null;
                if (resKind == KeelRt.CTRL_EXIT_OK) {
                    out[i] = resVal;
                } else if (resKind == KeelRt.CTRL_EXIT_ERR) {
                    return resErr;
                } else {
                    throw new IllegalStateException("suspended pure callback");
                }
                frame = new KeelRt.Frame(cb.fnId, depth, KeelRt.Cont.CONT_STORE, fi.slotCount, spanId);
                fslots = frame.slots;
                for (int c = 0; c < capsLen; c++) fslots[pslots[c]] = cb.caps[c];
            }
        }
        return null;
    }
    static KeelRt.KFailure runParI64Chunk(KeelRt worker, KeelRt.Dispatch disp, int slot, long[] in, long[] out, int start, int end, int depth) {
        for (int i = start; i < end; i++) {
            try {
                out[i] = disp.callFastI64(slot, worker, depth, in[i]);
            } catch (KeelRt.GuestPanic gp) {
                return gp.failure;
            }
        }
        return null;
    }
    static int parMapI64(KeelRt rt, KeelRt.Frame f, KeelRt.KList list, int slot, int depth, int dst, int nextPc, int spanId) {
        int n = list.len;
        long[] in = list.i64;
        KeelRt.KList result = KeelRt.KList.newI64(n);
        long[] out = result.i64;
        KeelRt.Dispatch disp = rt.dispatch;
        // The callback may already be a scalarized SIMD kernel. Amortize
        // isolated worker state and submissions across a useful grain.
        int chunks = Math.min(ForkJoinPool.getCommonPoolParallelism() + 1, n / 32);
        KeelRt.KFailure firstErr = null;
        if (chunks > 1) {
            ForkJoinPool pool = ForkJoinPool.commonPool();
            @SuppressWarnings("unchecked")
            ForkJoinTask<KeelRt.KFailure>[] tasks = (ForkJoinTask<KeelRt.KFailure>[]) new ForkJoinTask<?>[chunks - 1];
            for (int c = 1; c < chunks; c++) {
                final int lo = (int) (((long) c * n) / chunks);
                final int hi = (int) (((long) (c + 1) * n) / chunks);
                tasks[c - 1] = pool.submit(new java.util.concurrent.Callable<KeelRt.KFailure>() {
                    @Override public KeelRt.KFailure call() {
                        return runParI64Chunk(new KeelRt(rt), disp, slot, in, out, lo, hi, depth);
                    }
                });
            }
            int hi0 = (int) ((long) n / chunks);
            firstErr = runParI64Chunk(new KeelRt(rt), disp, slot, in, out, 0, hi0, depth);
            for (int c = 0; c < tasks.length; c++) {
                KeelRt.KFailure ce = tasks[c].join();
                if (firstErr == null && ce != null) firstErr = ce;
            }
        } else {
            firstErr = runParI64Chunk(new KeelRt(rt), disp, slot, in, out, 0, n, depth);
        }
        if (firstErr != null) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, firstErr);
        result.len = n;
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, result);
    }
    static KeelRt.KFailure runParF64Chunk(KeelRt worker, KeelRt.Dispatch disp, int slot, double[] in, double[] out, int start, int end, int depth) {
        for (int i = start; i < end; i++) {
            try {
                out[i] = disp.callFastF64(slot, worker, depth, in[i]);
            } catch (KeelRt.GuestPanic gp) {
                return gp.failure;
            }
        }
        return null;
    }
    static int parMapF64(KeelRt rt, KeelRt.Frame f, KeelRt.KList list, int slot, int depth, int dst, int nextPc, int spanId) {
        int n = list.len;
        double[] in = list.f64;
        double[] out = new double[n];
        KeelRt.Dispatch disp = rt.dispatch;
        int procs = Runtime.getRuntime().availableProcessors();
        KeelRt.KFailure firstErr = null;
        if (n >= 16 && procs > 1) {
            int chunks = Math.min(procs, n / 4);
            if (chunks < 2) chunks = 2;
            ForkJoinPool pool = ForkJoinPool.commonPool();
            @SuppressWarnings("unchecked")
            ForkJoinTask<KeelRt.KFailure>[] tasks = (ForkJoinTask<KeelRt.KFailure>[]) new ForkJoinTask<?>[chunks - 1];
            for (int c = 1; c < chunks; c++) {
                final int lo = (int) (((long) c * n) / chunks);
                final int hi = (int) (((long) (c + 1) * n) / chunks);
                tasks[c - 1] = pool.submit(new java.util.concurrent.Callable<KeelRt.KFailure>() {
                    @Override public KeelRt.KFailure call() {
                        return runParF64Chunk(new KeelRt(rt), disp, slot, in, out, lo, hi, depth);
                    }
                });
            }
            int hi0 = (int) ((long) n / chunks);
            firstErr = runParF64Chunk(new KeelRt(rt), disp, slot, in, out, 0, hi0, depth);
            for (int c = 0; c < tasks.length; c++) {
                KeelRt.KFailure ce = tasks[c].join();
                if (firstErr == null && ce != null) firstErr = ce;
            }
        } else {
            firstErr = runParF64Chunk(new KeelRt(rt), disp, slot, in, out, 0, n, depth);
        }
        if (firstErr != null) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, firstErr);
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelColOps.listMakeF64(out));
    }
    public static int parMap(KeelRt rt, KeelRt.Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) {
        KeelRt.KList list = (KeelRt.KList) KeelColOps.unwrapContents(listObj);
        KeelRt.KClosure cb = (KeelRt.KClosure) cbObj;
        if (!rt.bounded && !(listObj instanceof KeelRt.KMutable) && f.guardTop == 0) {
            int n = list.size();
            if (n == 0) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, new KeelRt.KList(new ArrayList<Object>(0)));
            int depth = f.depth + 1;
            if (cb.caps.length == 0 && rt.maxDepth > 260 && depth < rt.maxDepth - 260) {
                if (list.kind == KeelRt.KList.KIND_I64) {
                    int slot = rt.getFastI64Slot(cb.fnId);
                    if (slot >= 0) return parMapI64(rt, f, list, slot, depth, dst, nextPc, spanId);
                } else if (list.kind == KeelRt.KList.KIND_F64) {
                    int slot = rt.getFastF64Slot(cb.fnId);
                    if (slot >= 0) return parMapF64(rt, f, list, slot, depth, dst, nextPc, spanId);
                }
            }
            Object[] out = new Object[n];
            int procs = Runtime.getRuntime().availableProcessors();
            KeelRt.KFailure firstErr = null;
            if (n >= 16 && procs > 1) {
                int chunks = Math.min(procs, n / 4);
                if (chunks < 2) chunks = 2;
                ForkJoinPool pool = ForkJoinPool.commonPool();
                @SuppressWarnings("unchecked")
                ForkJoinTask<KeelRt.KFailure>[] tasks = (ForkJoinTask<KeelRt.KFailure>[]) new ForkJoinTask<?>[chunks - 1];
                for (int c = 1; c < chunks; c++) {
                    final int lo = (int) (((long) c * n) / chunks);
                    final int hi = (int) (((long) (c + 1) * n) / chunks);
                    tasks[c - 1] = pool.submit(new java.util.concurrent.Callable<KeelRt.KFailure>() {
                        @Override public KeelRt.KFailure call() {
                            KeelRt worker = new KeelRt(rt);
                            return runParChunk(worker, list, cb, lo, hi, spanId, depth, out);
                        }
                    });
                }
                int hi0 = (int) ((long) n / chunks);
                KeelRt worker0 = new KeelRt(rt);
                firstErr = runParChunk(worker0, list, cb, 0, hi0, spanId, depth, out);
                for (int c = 0; c < tasks.length; c++) {
                    KeelRt.KFailure ce = tasks[c].join();
                    if (firstErr == null && ce != null) firstErr = ce;
                }
            } else {
                KeelRt worker = new KeelRt(rt);
                firstErr = runParChunk(worker, list, cb, 0, n, spanId, depth, out);
            }
            if (firstErr != null) return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, firstErr);
            return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelColOps.listMake(out));
        }
        KeelRt.IterState it = new KeelRt.IterState(listObj, KeelColOps.colVersion(listObj), list.boxed(), cb, new ArrayList<Object>());
        KeelSchedOps.advanceIter(rt, f, it);
        return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
    }
    static Object runParReduceSeq(KeelRt rt, KeelRt.KList list, KeelRt.KClosure cb, int start, int len, int spanId, int depth) {
        if (len == 1) return list.getObj(start);
        int half = len / 2;
        Object left = runParReduceSeq(rt, list, cb, start, half, spanId, depth);
        Object right = runParReduceSeq(rt, list, cb, start + half, len - half, spanId, depth);
        return applyPure2Fast(rt, cb, left, right, spanId, depth);
    }
    static Object applyPure2Fast(KeelRt rt, KeelRt.KClosure cb, Object a, Object b, int spanId, int depth) {
        KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
        int capsLen = cb.caps.length;
        int[] pslots = fi.paramSlots;
        KeelRt.Frame frame = rt.borrowFrame(cb.fnId, depth, KeelRt.Cont.CONT_STORE, fi.slotCount, spanId);
        Object[] fslots = frame.slots;
        for (int c = 0; c < capsLen; c++) fslots[pslots[c]] = cb.caps[c];
        fslots[pslots[capsLen]] = a;
        fslots[pslots[capsLen + 1]] = b;
        int st = rt.dispatch.call(cb.fnId, rt, frame, 0);
        if (st == KeelRt.ST_RETURN) {
            Object rv = rt.retVal;
            rt.recycleFrame(frame);
            return rv;
        }
        ArrayList<KeelRt.Frame> stk = new ArrayList<KeelRt.Frame>(4);
        stk.add(frame);
        KeelSchedOps.stepToCtrlFields(rt, st);
        int resKind = KeelSchedOps.drive(rt, stk);
        Object resVal = rt.ctrlVal;
        KeelRt.KFailure resErr = rt.ctrlErr;
        rt.ctrlVal = null;
        rt.ctrlErr = null;
        if (resKind == KeelRt.CTRL_EXIT_OK) return resVal;
        if (resKind == KeelRt.CTRL_EXIT_ERR) throw new KeelRt.GuestPanic(resErr);
        throw new IllegalStateException("suspended pure callback");
    }
    @SuppressWarnings("serial")
    private static final class ParReduceTask extends RecursiveTask<Object> {
        final transient KeelRt root;
        final transient KeelRt.KList list;
        final transient KeelRt.KClosure cb;
        final int start;
        final int len;
        final int spanId;
        final int depth;
        ParReduceTask(KeelRt root, KeelRt.KList list, KeelRt.KClosure cb, int start, int len, int spanId, int depth) {
            this.root = root; this.list = list; this.cb = cb;
            this.start = start; this.len = len; this.spanId = spanId; this.depth = depth;
        }
        @Override protected Object compute() {
            if (len < 32) {
                return runParReduceSeq(new KeelRt(root), list, cb, start, len, spanId, depth);
            }
            int half = len / 2;
            ParReduceTask rightTask = new ParReduceTask(root, list, cb, start + half, len - half, spanId, depth);
            rightTask.fork();
            Object leftVal;
            KeelRt.GuestPanic leftErr = null;
            try {
                leftVal = new ParReduceTask(root, list, cb, start, half, spanId, depth).compute();
            } catch (KeelRt.GuestPanic gp) {
                leftVal = null;
                leftErr = gp;
            }
            Object rightVal;
            try {
                rightVal = rightTask.join();
            } catch (KeelRt.GuestPanic gp) {
                if (leftErr != null) throw leftErr;
                throw gp;
            }
            if (leftErr != null) throw leftErr;
            return applyPure2Fast(new KeelRt(root), cb, leftVal, rightVal, spanId, depth);
        }
    }
    public static int parReduce(KeelRt rt, KeelRt.Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) {
        KeelRt.KList list = (KeelRt.KList) KeelColOps.unwrapContents(listObj);
        KeelRt.KClosure cb = (KeelRt.KClosure) cbObj;
        if (!rt.bounded && !(listObj instanceof KeelRt.KMutable) && f.guardTop == 0) {
            int n = list.size();
            if (n == 0) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.OPT_NONE);
            if (n == 1) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.some(list.getObj(0)));
            int depth = f.depth + 1;
            try {
                Object val;
                if (n >= 32 && Runtime.getRuntime().availableProcessors() > 1) {
                    val = ForkJoinPool.commonPool().invoke(new ParReduceTask(rt, list, cb, 0, n, spanId, depth));
                } else {
                    val = runParReduceSeq(new KeelRt(rt), list, cb, 0, n, spanId, depth);
                }
                return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.some(val));
            } catch (KeelRt.GuestPanic gp) {
                return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, gp.failure);
            }
        }
        ArrayList<Object> items = list.boxed();
        if (items.isEmpty()) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.OPT_NONE);
        KeelRt.ReduceState rs = new KeelRt.ReduceState(items, cb);
        KeelSchedOps.reduceStep(rt, f, rs, 0, items.size());
        return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
    }
    static void wakeParkedNetWaiters(KeelRt rt, long handle) {
        Selector sel = rt.netSelector;
        if (sel == null) return;
        Closeable c = rt.io.getNet(handle);
        if (!(c instanceof SelectableChannel)) return;
        SelectionKey key = ((SelectableChannel) c).keyFor(sel);
        if (key == null) return;
        KeelRt.NetWaiter w = (KeelRt.NetWaiter) key.attachment();
        if (w != null) {
            if (w.inFid >= 0) {
                int fid = w.inFid;
                int gen = w.inGen;
                w.inFid = -1;
                w.inOp = 0;
                KeelSchedOps.wakeIoFiber(rt, fid, gen, KeelRt.err("closed"));
            }
            if (w.outFid >= 0) {
                int fid = w.outFid;
                int gen = w.outGen;
                w.outFid = -1;
                w.writeBuf = null;
                KeelSchedOps.wakeIoFiber(rt, fid, gen, KeelRt.err("closed"));
            }
        }
        key.cancel();
    }
    public static int ioOp(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "IO operation io." + op + " is not allowed in constant evaluation");
            rt.setCtrlExitErr(rt.fatal);
            return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
        }
        if ("net_close".equals(op) && args.length >= 1) {
            wakeParkedNetWaiters(rt, ((Long) args[0]).longValue());
        }
        Object res = rt.io.ioOp(rt, spanId, op, args);
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
    }
    public static int asyncSleepMs(KeelRt rt, KeelRt.Frame f, Object msObj, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "async IO operation net.sleep_ms is not allowed in constant evaluation");
            rt.setCtrlExitErr(rt.fatal);
            return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
        }
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        if (cf.pending != null) {
            KeelRt.KFailure p = cf.pending;
            cf.pending = null;
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, p);
        }
        final long ms = ((Long) msObj).longValue();
        if (ms <= 0L) {
            cf.wokenVal = KeelRt.ok(KeelRt.UNIT);
            KeelSchedOps.suspendFast(rt, KeelRt.Fiber.WOKEN);
            return KeelSchedOps.handParked(f, dst, nextPc, spanId);
        }
        final int fid = rt.currentFiber;
        cf.generation++;
        final int gen = cf.generation;
        cf.ioKey = null;
        cf.ioOp = 0;
        cf.status = KeelRt.Fiber.IO_WAITING;
        rt.ioWaitingCount++;
        long delayNs = ms >= KeelRt.MAX_TIMER_DELAY_MS ? KeelRt.MAX_TIMER_DELAY_NS : (ms * 1_000_000L);
        KeelSchedOps.pushTimer(rt, System.nanoTime() + delayNs, fid, gen);
        return KeelSchedOps.handParked(f, dst, nextPc, spanId);
    }
    public static int asyncTcpRead(KeelRt rt, KeelRt.Frame f, Object handleObj, Object maxObj, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "async IO operation net.tcp_read is not allowed in constant evaluation");
            rt.setCtrlExitErr(rt.fatal);
            return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
        }
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        if (cf.pending != null) {
            KeelRt.KFailure p = cf.pending;
            cf.pending = null;
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, p);
        }
        Closeable c = rt.io.getNet(((Long) handleObj).longValue());
        if (!(c instanceof SocketChannel)) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.err("invalid handle"));
        SocketChannel sc = (SocketChannel) c;
        long maxBytes = ((Long) maxObj).longValue();
        Object res = rt.io.netTryRead(sc, maxBytes);
        if (res != null) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
        return KeelSchedOps.parkNetIo(rt, f, dst, nextPc, spanId, sc, SelectionKey.OP_READ, maxBytes, null);
    }
    public static int asyncTcpWrite(KeelRt rt, KeelRt.Frame f, Object handleObj, Object dataObj, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "async IO operation net.tcp_write is not allowed in constant evaluation");
            rt.setCtrlExitErr(rt.fatal);
            return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
        }
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        if (cf.pending != null) {
            KeelRt.KFailure p = cf.pending;
            cf.pending = null;
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, p);
        }
        Closeable c = rt.io.getNet(((Long) handleObj).longValue());
        if (!(c instanceof SocketChannel)) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.err("invalid handle"));
        SocketChannel sc = (SocketChannel) c;
        KeelRt.KBytes data = (KeelRt.KBytes) KeelColOps.unwrapContents(dataObj);
        Object res = rt.io.netTryWrite(sc, data);
        if (res != null) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
        return KeelSchedOps.parkNetIo(rt, f, dst, nextPc, spanId, sc, SelectionKey.OP_WRITE, 0L, data);
    }
    public static int asyncIoOp(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("sleep_ms".equals(op)) return asyncSleepMs(rt, f, args[0], dst, nextPc, spanId);
        if ("tcp_read".equals(op)) return asyncTcpRead(rt, f, args[0], args[1], dst, nextPc, spanId);
        if ("tcp_write".equals(op)) return asyncTcpWrite(rt, f, args[0], args[1], dst, nextPc, spanId);
        if (rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "async IO operation net." + op + " is not allowed in constant evaluation");
            rt.setCtrlExitErr(rt.fatal);
            return KeelSchedOps.handCtrl(f, dst, nextPc, spanId);
        }
        KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
        if (cf.pending != null) {
            KeelRt.KFailure p = cf.pending;
            cf.pending = null;
            return KeelSchedOps.handErr(rt, f, dst, nextPc, spanId, p);
        }
        if ("tcp_listen".equals(op)) {
            String host = (String) args[0];
            int port = (int) ((Long) args[1]).longValue();
            return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, rt.io.netListen(host, port));
        }
        if ("tcp_accept".equals(op)) {
            Closeable c = rt.io.getNet(((Long) args[0]).longValue());
            if (!(c instanceof ServerSocketChannel)) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.err("invalid handle"));
            ServerSocketChannel ssc = (ServerSocketChannel) c;
            Object res = rt.io.netTryAccept(ssc);
            if (res != null) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
            return KeelSchedOps.parkNetIo(rt, f, dst, nextPc, spanId, ssc, SelectionKey.OP_ACCEPT, 0L, null);
        }
        if ("tcp_connect".equals(op)) {
            String host = (String) args[0];
            int port = (int) ((Long) args[1]).longValue();
            SocketChannel[] pending = new SocketChannel[1];
            Object res = rt.io.netTryConnect(host, port, pending);
            if (res != null) return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, res);
            return KeelSchedOps.parkNetIo(rt, f, dst, nextPc, spanId, pending[0], SelectionKey.OP_CONNECT, 0L, null);
        }
        return KeelSchedOps.handOk(rt, f, dst, nextPc, spanId, KeelRt.err("unsupported"));
    }
    public static Object asyncSpawn(KeelRt rt, int spanId, Object cbObj) {
        KeelRt.KClosure cb = (KeelRt.KClosure) cbObj;
        int id = rt.nextFiber++;
        int gid = rt.getFiber(rt.currentFiber).group;
        KeelRt.KTask handle = new KeelRt.KTask(id);
        KeelRt.Fiber f = new KeelRt.Fiber(handle, KeelRt.Fiber.FRESH, gid);
        f.freshCb = cb;
        f.freshSpan = spanId;
        rt.putFiber(id, f);
        rt.getGroup(gid).children.add(Integer.valueOf(id));
        KeelSchedOps.enqueue(rt, id);
        return handle;
    }
    public static Object atomicOp(int spanId, String op, Object[] args) {
        if ("fetch_add".equals(op)) {
            KeelRt.KAtomic a = (KeelRt.KAtomic) args[0];
            Object old = a.value;
            long x = ((Long) old).longValue();
            long y = ((Long) args[1]).longValue();
            long sum = KeelScalarSimdOps.checkedAdd(spanId, "integer overflow", x, y);
            a.value = Long.valueOf(sum);
            return old;
        }
        if ("load".equals(op)) return ((KeelRt.KAtomic) args[0]).value;
        if ("store".equals(op)) { ((KeelRt.KAtomic) args[0]).value = args[1]; return KeelRt.UNIT; }
        if ("new".equals(op)) return new KeelRt.KAtomic(args[0]);
        if ("compare_exchange".equals(op)) {
            KeelRt.KAtomic a = (KeelRt.KAtomic) args[0];
            Object old = a.value;
            boolean same = old instanceof Long
                ? ((Long) old).longValue() == ((Long) args[1]).longValue()
                : ((Boolean) old).booleanValue() == ((Boolean) args[1]).booleanValue();
            if (!same) return KeelRt.err(old);
            a.value = args[2];
            return KeelRt.ok(old);
        }
        throw new IllegalStateException("atomicOp: " + op);
    }
}
