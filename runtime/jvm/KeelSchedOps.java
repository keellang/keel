import java.io.IOException;
import java.nio.channels.SelectableChannel;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Iterator;
import java.util.Set;
import java.util.concurrent.locks.LockSupport;

/** Cooperative FIFO scheduler, NIO selector reactor, timers, and step-returning control entrypoints. */
final class KeelSchedOps {
    private KeelSchedOps() {}

    static int run(KeelRt rt, String[] args) {
        String envDepth = System.getenv("KEEL_RT_MAX_CALL_DEPTH");
        int depthLimit = KeelRt.DEFAULT_MAX_DEPTH;
        if (envDepth != null && !envDepth.isEmpty()) {
            try {
                int parsed = Integer.parseInt(envDepth.trim());
                if (parsed > 0) depthLimit = parsed;
            } catch (NumberFormatException ignored) {}
        }

        // Evaluate all top-level constants in topological/source order under CTFE bounds.
        for (int i = 0; i < rt.constNames.size(); i++) {
            String cname = rt.constNames.get(i);
            if (!rt.constCache.containsKey(cname)) {
                int initFn = rt.constInit.get(cname).intValue();
                KeelRt.KFailure err = evalInitializer(rt, initFn, cname);
                if (err != null) {
                    System.err.println("E_CTFE: " + err.primary);
                    return 1;
                }
            }
        }
        rt.constSlots = new Object[rt.constNames.size()];
        for (int i = 0; i < rt.constNames.size(); i++) {
            rt.constSlots[i] = rt.constCache.get(rt.constNames.get(i));
        }

        rt.bounded = false;
        rt.maxDepth = depthLimit;
        rt.fatal = null;
        rt.putGroup(0, new KeelRt.Group(0, 0));
        KeelRt.Fiber rootFiber = new KeelRt.Fiber(new KeelRt.KTask(0), KeelRt.Fiber.RUNNING, 0);
        ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>(8);
        rootFiber.stack = stack;
        rt.putFiber(0, rootFiber);
        boolean draining = false;

        KeelRt.FuncInfo entryInfo = rt.getFunc(rt.entryFnId);
        Object[] entryArgs = KeelRt.EMPTY_OBJS;
        if (entryInfo != null && entryInfo.acceptsCliArgs) {
            ArrayList<Object> argList = new ArrayList<Object>(args.length);
            for (int i = 0; i < args.length; i++) argList.add(args[i]);
            entryArgs = new Object[] { new KeelRt.KList(argList) };
        }
        rt.setCtrlInvoke(rt.entryFnId, entryArgs, 0, 1, KeelRt.Cont.CONT_STORE);
        boolean runFailed = false;
        Object runOk = KeelRt.UNIT;
        KeelRt.KFailure runErr = null;

        while (true) {
            int evKind = drive(rt, stack);
            Object evVal = rt.ctrlVal;
            KeelRt.KFailure evErr = rt.ctrlErr;
            rt.ctrlVal = null;
            rt.ctrlErr = null;
            boolean switchTask = false;
            if (evKind == KeelRt.CTRL_PARKED) {
                switchTask = true;
            } else if (evKind == KeelRt.CTRL_EXIT_OK || evKind == KeelRt.CTRL_EXIT_ERR) {
                boolean isErr = evKind == KeelRt.CTRL_EXIT_ERR;
                if (rt.currentFiber == 0 && !draining) {
                    draining = true;
                    leaveScope(rt, isErr, evVal, evErr);
                    if (rt.ctrlKind == KeelRt.CTRL_ACCEPT_OK) finishFiber(rt, 0, false, rt.ctrlVal, null);
                    else if (rt.ctrlKind == KeelRt.CTRL_ACCEPT_ERR) finishFiber(rt, 0, true, null, rt.ctrlErr);
                    rt.ctrlVal = null;
                    rt.ctrlErr = null;
                } else {
                    KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
                    if (cf != null) cf.stack = null;
                    finishFiber(rt, rt.currentFiber, isErr, evVal, evErr);
                }
                switchTask = true;
            } else {
                throw new IllegalStateException("unexpected control escaped drive: " + evKind);
            }
            while (switchTask) {
                if (rootFiber.status == KeelRt.Fiber.FINISHED) {
                    runFailed = rootFiber.finFailed;
                    runOk = rootFiber.finOk;
                    runErr = rootFiber.finErr;
                    break;
                }
                while (rt.readySize == 0 && rt.ioWaitingCount > 0) {
                    pollIo(rt);
                }
                if (rt.readySize == 0) {
                    KeelRt.KFailure dl = new KeelRt.KFailure("async deadlock: no runnable tasks", KeelRt.EMPTY_STRINGS, KeelRt.EMPTY_INTS, rt.getGroup(0).spanId);
                    if (rootFiber.status == KeelRt.Fiber.RUNNING || rootFiber.status == KeelRt.Fiber.INTERRUPTED) {
                        runFailed = true;
                        runErr = dl;
                        break;
                    }
                    interrupt(rt, 0, dl);
                }
                long item = rt.readyPoll();
                int fid = (int) (item >>> 32);
                int gen = (int) item;
                KeelRt.Fiber f = rt.getFiber(fid);
                if (f == null || gen != f.generation || f.status == KeelRt.Fiber.FINISHED) continue;
                rt.currentFiber = fid;
                int st = f.status;
                f.status = KeelRt.Fiber.RUNNING;
                if (st == KeelRt.Fiber.FRESH) {
                    stack = new ArrayList<KeelRt.Frame>(4);
                    f.stack = stack;
                    rt.setCtrlInvoke(f.freshCb.fnId, f.freshCb.caps, f.freshSpan, 1, KeelRt.Cont.CONT_STORE);
                    switchTask = false;
                } else if (st == KeelRt.Fiber.WOKEN) {
                    stack = f.stack;
                    rt.setCtrlAcceptOk(f.wokenVal);
                    switchTask = false;
                } else if (st == KeelRt.Fiber.JOINING) {
                    stack = f.stack;
                    rt.setCtrlAcceptOk(joined(f.joinTarget));
                    switchTask = false;
                } else if (st == KeelRt.Fiber.DRAINING) {
                    drainScope(rt, f.drain);
                    if (rt.ctrlKind == KeelRt.CTRL_PARKED) continue;
                    stack = f.stack;
                    switchTask = false;
                } else if (st == KeelRt.Fiber.INTERRUPTED) {
                    if (f.drain == null) {
                        stack = f.stack;
                        rt.setCtrlAcceptErr(f.interruptErr);
                        switchTask = false;
                    } else {
                        addFailure(rt, f.drain, f.interruptErr);
                        int child = f.drain.batch.get(f.drain.batch.size() - 1).intValue();
                        interrupt(rt, child, KeelRt.failure(rt.getGroup(f.group).spanId, "cancelled"));
                        drainScope(rt, f.drain);
                        if (rt.ctrlKind == KeelRt.CTRL_PARKED) continue;
                        stack = f.stack;
                        switchTask = false;
                    }
                } else {
                    throw new IllegalStateException("bad wake status: " + st);
                }
            }
            if (rootFiber.status == KeelRt.Fiber.FINISHED || (rt.readySize == 0 && runFailed)) {
                break;
            }
        }

        if (rt.netSelector != null) {
            try { rt.netSelector.close(); } catch (IOException ignored) {}
            rt.netSelector = null;
        }
        if (rt.fatal != null) {
            System.err.println("E_RUNTIME: " + rt.fatal.primary);
            return 1;
        }
        if (runFailed) {
            StringBuilder sb = new StringBuilder();
            sb.append("E_RUNTIME: ").append(runErr.primary);
            for (int i = 0; i < runErr.supMsgs.length; i++) {
                sb.append("\nsuppressed: ").append(runErr.supMsgs[i]);
            }
            System.err.println(sb.toString());
            return 1;
        }
        if (rt.entryMode == KeelRt.MODE_CLI && rt.cliRet != KeelRt.CLI_NONE) {
            if (rt.cliRet == KeelRt.CLI_UNIT) return 0;
            if (rt.cliRet == KeelRt.CLI_INT) {
                long n = ((Long) runOk).longValue();
                if (n == 0L) return 0;
                int code = (int) (n & 0xffL);
                return code == 0 ? 1 : code;
            }
            if (rt.cliRet == KeelRt.CLI_RESULT && runOk instanceof KeelRt.KVariant) {
                KeelRt.KVariant v = (KeelRt.KVariant) runOk;
                if ("Ok".equals(v.tag)) return 0;
                if ("Err".equals(v.tag) && v.arity == 1) {
                    System.err.println((String) v.getObj(0));
                    return 1;
                }
            }
            System.err.println("E_RUNTIME: CLI entry return value does not match declared CLI return type");
            return 1;
        }
        StringBuilder tr = new StringBuilder();
        for (int i = 0; i < rt.traceLog.size(); i++) {
            if (i > 0) tr.append(", ");
            KeelValOps.appendQuoted(tr, KeelIo.encodeUtf8(rt.traceLog.get(i)));
        }
        System.out.print("value: " + KeelValOps.showValue(rt, runOk) + "\ntrace: [" + tr.toString() + "]\n");
        System.out.flush();
        return 0;
    }
    static KeelRt.KFailure evalInitializer(KeelRt rt, int fnId, String name) {
        boolean prevBounded = rt.bounded;
        int prevFuel = rt.fuel;
        int prevMaxDepth = rt.maxDepth;
        KeelRt.KFailure prevFatal = rt.fatal;
        rt.bounded = true;
        rt.fuel = KeelRt.CTFE_MAX_FUEL;
        rt.maxDepth = KeelRt.CTFE_MAX_DEPTH;
        rt.fatal = null;
        rt.constActive.add(name);
        ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>();
        rt.setCtrlInvoke(fnId, KeelRt.EMPTY_OBJS, 0, 1, KeelRt.Cont.CONT_STORE);
        int resKind = drive(rt, stack);
        Object resVal = rt.ctrlVal;
        KeelRt.KFailure resErr = rt.ctrlErr;
        rt.ctrlVal = null;
        rt.ctrlErr = null;
        rt.constActive.remove(name);
        KeelRt.KFailure outErr = null;
        if (resKind == KeelRt.CTRL_EXIT_OK) {
            rt.constCache.put(name, resVal);
        } else if (resKind == KeelRt.CTRL_EXIT_ERR) {
            if (rt.fatal != null) outErr = resErr;
            else outErr = KeelRt.failure(resErr.spanId, "constant " + name + " panicked: " + resErr.primary);
        } else {
            outErr = KeelRt.failure(0, "suspended initializer");
        }
        rt.bounded = prevBounded;
        rt.fuel = prevFuel;
        rt.maxDepth = prevMaxDepth;
        rt.fatal = prevFatal;
        return outErr;
    }
    static void stepToCtrlFields(KeelRt rt, int st) {
        if (st == KeelRt.ST_RETURN) { rt.setCtrlExitOk(rt.retVal); return; }
        if (st == KeelRt.ST_CONTINUE || st == KeelRt.ST_BOUNDED_CONT) { rt.setCtrlStep(); return; }
        if (st == KeelRt.ST_INVOKE) {
            Object[] args = rt.invArgs;
            KeelRt.Cont after = rt.invAfter;
            rt.invArgs = null;
            rt.invAfter = null;
            rt.setCtrlInvoke(rt.invFnId, args, rt.invSpanId, rt.invDepth, after);
            return;
        }
        if (st == KeelRt.ST_PARKED) { rt.setCtrlParked(); return; }
        if (st == KeelRt.ST_ERR) {
            KeelRt.KFailure e = rt.errVal;
            rt.errVal = null;
            rt.setCtrlAcceptErr(e);
            return;
        }
        if (st == KeelRt.ST_STEP) return; // ctrl* fields already populated
        throw new IllegalStateException("unexpected step status: " + st);
    }
    static int drive(KeelRt rt, ArrayList<KeelRt.Frame> stack) {
        ArrayList<KeelRt.Frame> prevStack = rt.curStack;
        rt.curStack = stack;
        int kind = rt.ctrlKind;
        int cFnId = rt.ctrlFnId;
        Object[] cArgs = rt.ctrlArgs;
        int cSpanId = rt.ctrlSpanId;
        int cDepth = rt.ctrlDepth;
        KeelRt.Cont cAfter = rt.ctrlAfter;
        Object cVal = rt.ctrlVal;
        KeelRt.KFailure cErr = rt.ctrlErr;
        rt.ctrlArgs = null;
        rt.ctrlAfter = null;
        rt.ctrlVal = null;
        rt.ctrlErr = null;
        try {
            while (true) {
                if (rt.fatal != null) { rt.setCtrlExitErr(rt.fatal); return KeelRt.CTRL_EXIT_ERR; }
                if (kind == KeelRt.CTRL_INVOKE) {
                    if (cDepth > rt.maxDepth) {
                        if (rt.bounded) {
                            rt.fatal = KeelRt.failure(cSpanId, "constant evaluation call depth budget exceeded");
                            rt.setCtrlExitErr(rt.fatal);
                            return KeelRt.CTRL_EXIT_ERR;
                        }
                        KeelRt.KFailure err = KeelRt.failure(cSpanId, "stack overflow");
                        if (stack.isEmpty()) { rt.setCtrlExitErr(err); return KeelRt.CTRL_EXIT_ERR; }
                        resume(rt, stack.get(stack.size() - 1), cAfter, true, null, err);
                        kind = rt.ctrlKind; cFnId = rt.ctrlFnId; cArgs = rt.ctrlArgs; cSpanId = rt.ctrlSpanId;
                        cDepth = rt.ctrlDepth; cAfter = rt.ctrlAfter; cVal = rt.ctrlVal; cErr = rt.ctrlErr;
                        rt.ctrlArgs = null; rt.ctrlAfter = null; rt.ctrlVal = null; rt.ctrlErr = null;
                        continue;
                    }
                    KeelRt.FuncInfo fi = rt.getFunc(cFnId);
                    if (fi == null) {
                        rt.fatal = KeelRt.failure(cSpanId, "unknown function id " + cFnId);
                        rt.setCtrlExitErr(rt.fatal);
                        return KeelRt.CTRL_EXIT_ERR;
                    }
                    if (cArgs.length != fi.paramSlots.length) {
                        rt.fatal = KeelRt.failure(cSpanId, "wrong number of arguments for " + fi.name);
                        rt.setCtrlExitErr(rt.fatal);
                        return KeelRt.CTRL_EXIT_ERR;
                    }
                    KeelRt.Frame f = rt.borrowFrame(cFnId, cDepth, cAfter, fi.slotCount, cSpanId);
                    int[] pslots = fi.paramSlots;
                    Object[] fslots = f.slots;
                    for (int i = 0; i < cArgs.length; i++) fslots[pslots[i]] = cArgs[i];
                    stack.add(f);
                    cArgs = null;
                    cAfter = null;
                    kind = KeelRt.CTRL_STEP;
                } else if (kind == KeelRt.CTRL_STEP) {
                    KeelRt.Frame f = stack.get(stack.size() - 1);
                    if (rt.bounded) {
                        if (rt.fuel <= 0) {
                            rt.fatal = KeelRt.failure(f.spanId, "constant evaluation step budget exceeded");
                            rt.setCtrlExitErr(rt.fatal);
                            return KeelRt.CTRL_EXIT_ERR;
                        }
                        rt.fuel--;
                    }
                    int st;
                    try {
                        st = rt.dispatch.call(f.fnId, rt, f, f.pc);
                    } catch (KeelRt.GuestPanic gp) {
                        unwindFrame(rt, f, gp.failure);
                        kind = rt.ctrlKind; cFnId = rt.ctrlFnId; cArgs = rt.ctrlArgs; cSpanId = rt.ctrlSpanId;
                        cDepth = rt.ctrlDepth; cAfter = rt.ctrlAfter; cVal = rt.ctrlVal; cErr = rt.ctrlErr;
                        rt.ctrlArgs = null; rt.ctrlAfter = null; rt.ctrlVal = null; rt.ctrlErr = null;
                        continue;
                    }
                    if (st == KeelRt.ST_CONTINUE || st == KeelRt.ST_BOUNDED_CONT) {
                        continue;
                    } else if (st == KeelRt.ST_RETURN) {
                        kind = KeelRt.CTRL_EXIT_OK;
                        cVal = rt.retVal;
                    } else if (st == KeelRt.ST_INVOKE) {
                        kind = KeelRt.CTRL_INVOKE;
                        cFnId = rt.invFnId; cArgs = rt.invArgs; cSpanId = rt.invSpanId; cDepth = rt.invDepth; cAfter = rt.invAfter;
                        rt.invArgs = null; rt.invAfter = null;
                    } else if (st == KeelRt.ST_PARKED) {
                        rt.setCtrlParked();
                        return KeelRt.CTRL_PARKED;
                    } else if (st == KeelRt.ST_ERR) {
                        kind = KeelRt.CTRL_ACCEPT_ERR;
                        cErr = rt.errVal;
                        rt.errVal = null;
                    } else if (st == KeelRt.ST_STEP) {
                        kind = rt.ctrlKind; cFnId = rt.ctrlFnId; cArgs = rt.ctrlArgs; cSpanId = rt.ctrlSpanId;
                        cDepth = rt.ctrlDepth; cAfter = rt.ctrlAfter; cVal = rt.ctrlVal; cErr = rt.ctrlErr;
                        rt.ctrlArgs = null; rt.ctrlAfter = null; rt.ctrlVal = null; rt.ctrlErr = null;
                    } else {
                        throw new IllegalStateException("unexpected step status: " + st);
                    }
                } else if (kind == KeelRt.CTRL_ACCEPT_OK || kind == KeelRt.CTRL_ACCEPT_ERR) {
                    if (stack.isEmpty()) {
                        if (kind == KeelRt.CTRL_ACCEPT_OK) { rt.setCtrlExitOk(cVal); return KeelRt.CTRL_EXIT_OK; }
                        rt.setCtrlExitErr(cErr); return KeelRt.CTRL_EXIT_ERR;
                    }
                    KeelRt.Frame f = stack.get(stack.size() - 1);
                    if (kind == KeelRt.CTRL_ACCEPT_OK) {
                        if (f.dst >= 0) f.slots[f.dst] = cVal;
                        cVal = null;
                        kind = KeelRt.CTRL_STEP;
                    } else {
                        unwindFrame(rt, f, cErr);
                        kind = rt.ctrlKind; cFnId = rt.ctrlFnId; cArgs = rt.ctrlArgs; cSpanId = rt.ctrlSpanId;
                        cDepth = rt.ctrlDepth; cAfter = rt.ctrlAfter; cVal = rt.ctrlVal; cErr = rt.ctrlErr;
                        rt.ctrlArgs = null; rt.ctrlAfter = null; rt.ctrlVal = null; rt.ctrlErr = null;
                    }
                } else if (kind == KeelRt.CTRL_EXIT_OK || kind == KeelRt.CTRL_EXIT_ERR) {
                    KeelRt.Frame f = stack.remove(stack.size() - 1);
                    KeelRt.Cont after = f.after;
                    rt.recycleFrame(f);
                    if (stack.isEmpty()) {
                        if (kind == KeelRt.CTRL_EXIT_OK) { rt.setCtrlExitOk(cVal); return KeelRt.CTRL_EXIT_OK; }
                        rt.setCtrlExitErr(cErr); return KeelRt.CTRL_EXIT_ERR;
                    }
                    boolean failed = kind == KeelRt.CTRL_EXIT_ERR;
                    int ak = after.kind;
                    if (ak == KeelRt.Cont.STORE) {
                        if (!failed) {
                            KeelRt.Frame pf = stack.get(stack.size() - 1);
                            if (pf.dst >= 0) pf.slots[pf.dst] = cVal;
                            cVal = null;
                            kind = KeelRt.CTRL_STEP;
                        } else {
                            kind = KeelRt.CTRL_ACCEPT_ERR;
                        }
                    } else if (ak == KeelRt.Cont.UNLOCK) {
                        KeelRt.KGuard g = (KeelRt.KGuard) after.a;
                        g.mutex.locked = false;
                        if (failed) {
                            g.mutex.poisoned = true;
                            kind = KeelRt.CTRL_ACCEPT_ERR;
                        } else {
                            KeelRt.Frame pf = stack.get(stack.size() - 1);
                            if (pf.dst >= 0) pf.slots[pf.dst] = cVal;
                            cVal = null;
                            kind = KeelRt.CTRL_STEP;
                        }
                    } else if (ak == KeelRt.Cont.DISCARD) {
                        if (!failed) {
                            KeelRt.Frame pf = stack.get(stack.size() - 1);
                            if (pf.dst >= 0) pf.slots[pf.dst] = KeelRt.UNIT;
                            cVal = null;
                            kind = KeelRt.CTRL_STEP;
                        } else {
                            kind = KeelRt.CTRL_ACCEPT_ERR;
                        }
                    } else {
                        resume(rt, stack.get(stack.size() - 1), after, failed, cVal, cErr);
                        kind = rt.ctrlKind; cFnId = rt.ctrlFnId; cArgs = rt.ctrlArgs; cSpanId = rt.ctrlSpanId;
                        cDepth = rt.ctrlDepth; cAfter = rt.ctrlAfter; cVal = rt.ctrlVal; cErr = rt.ctrlErr;
                        rt.ctrlArgs = null; rt.ctrlAfter = null; rt.ctrlVal = null; rt.ctrlErr = null;
                    }
                } else if (kind == KeelRt.CTRL_PARKED) {
                    rt.setCtrlParked();
                    return KeelRt.CTRL_PARKED;
                }
            }
        } finally {
            rt.curStack = prevStack;
        }
    }
    static void unwindFrame(KeelRt rt, KeelRt.Frame f, KeelRt.KFailure err) {
        ArrayList<KeelRt.Frame> stk = rt.curStack;
        boolean canInline = !rt.bounded && rt.fatal == null && f.depth < 64 && f.depth <= rt.maxDepth && stk != null;
        while (f.guardTop > 0) {
            int gt = --f.guardTop;
            KeelRt.KClosure cb = f.guardCleanups[gt];
            f.guardCleanups[gt] = null;
            if (cb == null) {
                long h = f.guardHandlers[gt];
                f.pc = (int) (h >>> 32);
                f.dst = (int) h;
                rt.setCtrlAcceptOk(err);
                return;
            }
            if (canInline) {
                KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
                if (fi != null && cb.caps.length == fi.paramSlots.length) {
                    KeelRt.Frame df = rt.borrowFrame(cb.fnId, f.depth, null, fi.slotCount, err.spanId);
                    int[] pslots = fi.paramSlots;
                    Object[] dslots = df.slots;
                    Object[] caps = cb.caps;
                    for (int i = 0; i < caps.length; i++) dslots[pslots[i]] = caps[i];
                    stk.add(df);
                    int st;
                    try {
                        st = rt.dispatch.call(cb.fnId, rt, df, 0);
                        while (st == KeelRt.ST_CONTINUE && rt.fatal == null) {
                            st = rt.dispatch.call(cb.fnId, rt, df, df.pc);
                        }
                    } catch (KeelRt.GuestPanic gp) {
                        if (df.guardTop == 0) {
                            stk.remove(stk.size() - 1);
                            rt.recycleFrame(df);
                            err = err.withSuppressed(gp.failure);
                            continue;
                        }
                        df.after = new KeelRt.Cont(KeelRt.Cont.UNWIND, err);
                        unwindFrame(rt, df, gp.failure);
                        if (rt.ctrlKind == KeelRt.CTRL_EXIT_ERR && stk.get(stk.size() - 1) == df) {
                            stk.remove(stk.size() - 1);
                            rt.recycleFrame(df);
                            err = err.withSuppressed(rt.ctrlErr);
                            rt.ctrlErr = null;
                            continue;
                        }
                        return;
                    }
                    if (st == KeelRt.ST_RETURN) {
                        rt.retVal = null;
                        stk.remove(stk.size() - 1);
                        rt.recycleFrame(df);
                        continue;
                    }
                    if (st == KeelRt.ST_ERR && df.guardTop == 0) {
                        KeelRt.KFailure sec = rt.errVal;
                        rt.errVal = null;
                        stk.remove(stk.size() - 1);
                        rt.recycleFrame(df);
                        err = err.withSuppressed(sec);
                        continue;
                    }
                    df.after = new KeelRt.Cont(KeelRt.Cont.UNWIND, err);
                    if (st == KeelRt.ST_ERR) {
                        KeelRt.KFailure sec = rt.errVal;
                        rt.errVal = null;
                        unwindFrame(rt, df, sec);
                        if (rt.ctrlKind == KeelRt.CTRL_EXIT_ERR && stk.get(stk.size() - 1) == df) {
                            stk.remove(stk.size() - 1);
                            rt.recycleFrame(df);
                            err = err.withSuppressed(rt.ctrlErr);
                            rt.ctrlErr = null;
                            continue;
                        }
                        return;
                    }
                    stepToCtrlFields(rt, st);
                    return;
                }
            }
            rt.setCtrlInvoke(cb.fnId, cb.caps, err.spanId, f.depth, new KeelRt.Cont(KeelRt.Cont.UNWIND, err));
            return;
        }
        rt.setCtrlExitErr(err);
    }
    static void resume(KeelRt rt, KeelRt.Frame f, KeelRt.Cont after, boolean failed, Object val, KeelRt.KFailure err) {
        switch (after.kind) {
            case KeelRt.Cont.STORE:
                if (failed) rt.setCtrlAcceptErr(err); else rt.setCtrlAcceptOk(val);
                return;
            case KeelRt.Cont.INIT: {
                String name = (String) after.a;
                rt.constActive.remove(name);
                if (!failed) rt.constCache.put(name, val);
                if (failed) rt.setCtrlAcceptErr(err); else rt.setCtrlAcceptOk(val);
                return;
            }
            case KeelRt.Cont.DISCARD:
                if (failed) rt.setCtrlAcceptErr(err); else rt.setCtrlAcceptOk(KeelRt.UNIT);
                return;
            case KeelRt.Cont.UNWIND: {
                KeelRt.KFailure primary = (KeelRt.KFailure) after.a;
                KeelRt.KFailure combined = failed ? primary.withSuppressed(err) : primary;
                unwindFrame(rt, f, combined);
                return;
            }
            case KeelRt.Cont.UNLOCK: {
                KeelRt.KGuard g = (KeelRt.KGuard) after.a;
                g.mutex.locked = false;
                if (failed) g.mutex.poisoned = true;
                if (failed) rt.setCtrlAcceptErr(err); else rt.setCtrlAcceptOk(val);
                return;
            }
            case KeelRt.Cont.SCOPE_EXIT:
                leaveScope(rt, failed, val, err);
                return;
            case KeelRt.Cont.NEXT_ITEM: {
                if (failed) { rt.setCtrlAcceptErr(err); return; }
                KeelRt.IterState it = (KeelRt.IterState) after.a;
                if (KeelColOps.colVersion(it.recv) != it.version) {
                    rt.setCtrlAcceptErr(KeelRt.failure(f.spanId, "collection modified during iteration"));
                    return;
                }
                if (it.mapped != null) it.mapped.add(val);
                it.index++;
                advanceIter(rt, f, it);
                return;
            }
            case KeelRt.Cont.REDUCE: {
                if (failed) { rt.setCtrlAcceptErr(err); return; }
                reduceDeliver(rt, f, (KeelRt.ReduceState) after.a, val);
                return;
            }
            default:
                throw new IllegalStateException("unknown continuation: " + after.kind);
        }
    }
    static void advanceIter(KeelRt rt, KeelRt.Frame f, KeelRt.IterState it) {
        if (it.index == it.items.size()) {
            rt.setCtrlAcceptOk(it.mapped == null ? KeelRt.UNIT : new KeelRt.KList(it.mapped));
            return;
        }
        Object item = it.items.get(it.index);
        rt.setCtrlInvoke(it.cb.fnId, KeelColOps.concatArgs(it.cb.caps, item), f.spanId, f.depth + 1, new KeelRt.Cont(KeelRt.Cont.NEXT_ITEM, it));
    }
    static void reduceStep(KeelRt rt, KeelRt.Frame f, KeelRt.ReduceState rs, int start, int count) {
        int i = start;
        int len = count;
        while (len > 1) {
            int n = len / 2;
            rs.pending.push(new KeelRt.ReduceStep(i + n, len - n));
            len = n;
        }
        reduceDeliver(rt, f, rs, rs.items.get(i));
    }
    static void reduceDeliver(KeelRt rt, KeelRt.Frame f, KeelRt.ReduceState rs, Object val) {
        if (rs.pending.isEmpty()) { rt.setCtrlAcceptOk(KeelRt.some(val)); return; }
        KeelRt.ReduceStep s = rs.pending.pop();
        if (s.isRight) {
            rs.pending.push(new KeelRt.ReduceStep(val));
            reduceStep(rt, f, rs, s.lo, s.len);
            return;
        }
        rt.setCtrlInvoke(rs.cb.fnId, KeelColOps.concatArgs2(rs.cb.caps, s.left, val), f.spanId, f.depth + 1, new KeelRt.Cont(KeelRt.Cont.REDUCE, rs));
    }
    static Object applyPure(KeelRt rt, int spanId, int depth, KeelRt.KClosure cb, Object[] args) {
        return callSyncBridge(rt, cb.fnId, KeelColOps.concatArrays(cb.caps, args), spanId, depth + 1);
    }
    static void enqueue(KeelRt rt, int id) {
        KeelRt.Fiber f = rt.getFiber(id);
        f.generation++;
        rt.readyPush(id, f.generation);
    }
    static void finishFiber(KeelRt rt, int id, boolean failed, Object okVal, KeelRt.KFailure errVal) {
        KeelRt.Fiber f = rt.getFiber(id);
        f.task.done = true;
        f.task.okVal = okVal;
        f.task.errVal = errVal;
        f.finFailed = failed;
        f.finOk = okVal;
        f.finErr = errVal;
        f.status = KeelRt.Fiber.FINISHED;
        while (!f.waiters.isEmpty()) enqueue(rt, f.waiters.pollFirst());
    }
    static void interrupt(KeelRt rt, int id, KeelRt.KFailure reason) {
        KeelRt.Fiber f = rt.getFiber(id);
        if (f == null || f.status == KeelRt.Fiber.FINISHED) return;
        if (f.status == KeelRt.Fiber.FRESH) {
            finishFiber(rt, id, true, null, reason);
            return;
        }
        if (f.status == KeelRt.Fiber.RUNNING || f.status == KeelRt.Fiber.INTERRUPTED) {
            f.pending = reason;
            return;
        }
        KeelRt.Drain d = null;
        if (f.status == KeelRt.Fiber.RECEIVING) {
            f.waitChan.readers.removeAll(id);
            f.waitChan = null;
        } else if (f.status == KeelRt.Fiber.JOINING) {
            KeelRt.Fiber tf = rt.getFiber(f.joinTarget.id);
            if (tf != null) tf.waiters.removeAll(id);
            f.joinTarget = null;
        } else if (f.status == KeelRt.Fiber.DRAINING) {
            KeelRt.Fiber cf = rt.getFiber(f.drainChild);
            if (cf != null) cf.waiters.removeAll(id);
            d = f.drain;
        } else if (f.status == KeelRt.Fiber.IO_WAITING) {
            rt.ioWaitingCount--;
            SelectionKey key = f.ioKey;
            int op = f.ioOp;
            f.ioKey = null;
            f.ioOp = 0;
            if (key != null && key.isValid()) {
                KeelRt.NetWaiter w = (KeelRt.NetWaiter) key.attachment();
                if (w != null) {
                    if (op == SelectionKey.OP_WRITE && w.outFid == id) {
                        w.outFid = -1;
                        w.writeBuf = null;
                        key.interestOps(key.interestOps() & ~SelectionKey.OP_WRITE);
                    } else if (w.inFid == id) {
                        w.inFid = -1;
                        w.inOp = 0;
                        key.interestOps(key.interestOps() & ~op);
                        if (op == SelectionKey.OP_CONNECT) {
                            try { key.channel().close(); } catch (IOException ignored) {}
                            key.cancel();
                        }
                    }
                }
            }
        }
        f.drain = d;
        f.interruptErr = reason;
        f.status = KeelRt.Fiber.INTERRUPTED;
        enqueue(rt, id);
    }
    static Selector ensureSelector(KeelRt rt) throws IOException {
        if (rt.netSelector == null) rt.netSelector = Selector.open();
        return rt.netSelector;
    }
    static int parkNetIo(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId, SelectableChannel ch, int op, long readMax, KeelRt.KBytes writeBuf) {
        try {
            Selector sel = ensureSelector(rt);
            SelectionKey key = ch.keyFor(sel);
            KeelRt.NetWaiter w;
            if (key == null || !key.isValid()) {
                w = new KeelRt.NetWaiter();
                key = ch.register(sel, op, w);
            } else {
                w = (KeelRt.NetWaiter) key.attachment();
                key.interestOps(key.interestOps() | op);
            }
            KeelRt.Fiber cf = rt.getFiber(rt.currentFiber);
            cf.generation++;
            int gen = cf.generation;
            if (op == SelectionKey.OP_WRITE) {
                w.outFid = rt.currentFiber;
                w.outGen = gen;
                w.writeBuf = writeBuf;
            } else {
                w.inFid = rt.currentFiber;
                w.inGen = gen;
                w.inOp = op;
                w.readMax = readMax;
            }
            cf.ioKey = key;
            cf.ioOp = op;
            cf.status = KeelRt.Fiber.IO_WAITING;
            rt.ioWaitingCount++;
            return handParked(f, dst, nextPc, spanId);
        } catch (IOException e) {
            return handOk(rt, f, dst, nextPc, spanId, KeelRt.err(KeelIo.mapNetError(e)));
        }
    }
    static void wakeIoFiber(KeelRt rt, int fid, int gen, Object res) {
        KeelRt.Fiber f = rt.getFiber(fid);
        if (f != null && f.status == KeelRt.Fiber.IO_WAITING && f.generation == gen) {
            rt.ioWaitingCount--;
            f.ioKey = null;
            f.ioOp = 0;
            f.wokenVal = res;
            f.status = KeelRt.Fiber.WOKEN;
            enqueue(rt, fid);
        }
    }
    static void pushTimer(KeelRt rt, long deadline, int fid, int gen) {
        if (rt.timerDeadlines == null) {
            rt.timerDeadlines = new long[16];
            rt.timerFids = new int[16];
            rt.timerGens = new int[16];
        } else if (rt.timerSize == rt.timerDeadlines.length) {
            int ncap = rt.timerDeadlines.length << 1;
            rt.timerDeadlines = Arrays.copyOf(rt.timerDeadlines, ncap);
            rt.timerFids = Arrays.copyOf(rt.timerFids, ncap);
            rt.timerGens = Arrays.copyOf(rt.timerGens, ncap);
        }
        int i = rt.timerSize++;
        while (i > 0) {
            int p = (i - 1) >>> 1;
            if (rt.timerDeadlines[p] - deadline <= 0L) break;
            rt.timerDeadlines[i] = rt.timerDeadlines[p];
            rt.timerFids[i] = rt.timerFids[p];
            rt.timerGens[i] = rt.timerGens[p];
            i = p;
        }
        rt.timerDeadlines[i] = deadline;
        rt.timerFids[i] = fid;
        rt.timerGens[i] = gen;
    }
    static void popTimer(KeelRt rt) {
        int n = --rt.timerSize;
        if (n <= 0) return;
        long dl = rt.timerDeadlines[n];
        int fid = rt.timerFids[n];
        int gen = rt.timerGens[n];
        int i = 0;
        int half = n >>> 1;
        while (i < half) {
            int c = (i << 1) + 1;
            int r = c + 1;
            if (r < n && rt.timerDeadlines[r] - rt.timerDeadlines[c] < 0L) c = r;
            if (dl - rt.timerDeadlines[c] <= 0L) break;
            rt.timerDeadlines[i] = rt.timerDeadlines[c];
            rt.timerFids[i] = rt.timerFids[c];
            rt.timerGens[i] = rt.timerGens[c];
            i = c;
        }
        rt.timerDeadlines[i] = dl;
        rt.timerFids[i] = fid;
        rt.timerGens[i] = gen;
    }
    static void drainTimers(KeelRt rt) {
        if (rt.timerSize == 0) return;
        long now = System.nanoTime();
        while (rt.timerSize > 0) {
            int fid = rt.timerFids[0];
            int gen = rt.timerGens[0];
            KeelRt.Fiber f = rt.getFiber(fid);
            if (f == null || f.status != KeelRt.Fiber.IO_WAITING || f.generation != gen) {
                popTimer(rt);
                continue;
            }
            if (rt.timerDeadlines[0] - now <= 0L) {
                popTimer(rt);
                wakeIoFiber(rt, fid, gen, KeelRt.ok(KeelRt.UNIT));
            } else {
                break;
            }
        }
    }
    static void pollIo(KeelRt rt) {
        drainTimers(rt);
        if (rt.readySize > 0) return;
        Selector sel = rt.netSelector;
        if (sel != null) {
            try {
                if (rt.timerSize > 0) {
                    long remNs = rt.timerDeadlines[0] - System.nanoTime();
                    if (remNs <= 0L) {
                        drainTimers(rt);
                        return;
                    }
                    long waitMs = 1L + (remNs - 1L) / 1_000_000L;
                    sel.select(waitMs);
                } else {
                    sel.select();
                }
            } catch (IOException ignored) {}
            drainTimers(rt);
        } else {
            if (rt.timerSize > 0) {
                long remNs = rt.timerDeadlines[0] - System.nanoTime();
                if (remNs > 0L) LockSupport.parkNanos(remNs);
            }
            drainTimers(rt);
            return;
        }
        Set<SelectionKey> keys = sel.selectedKeys();
        if (keys.isEmpty()) return;
        Iterator<SelectionKey> it = keys.iterator();
        while (it.hasNext()) {
            SelectionKey key = it.next();
            it.remove();
            if (!key.isValid()) continue;
            KeelRt.NetWaiter w = (KeelRt.NetWaiter) key.attachment();
            if (w == null) continue;
            int rops = key.readyOps();
            if (w.inFid >= 0 && (rops & w.inOp) != 0) {
                Object res = null;
                if (w.inOp == SelectionKey.OP_ACCEPT) {
                    res = rt.io.netTryAccept((ServerSocketChannel) key.channel());
                } else if (w.inOp == SelectionKey.OP_CONNECT) {
                    res = rt.io.netFinishConnect((SocketChannel) key.channel());
                } else if (w.inOp == SelectionKey.OP_READ) {
                    res = rt.io.netTryRead((SocketChannel) key.channel(), w.readMax);
                }
                if (res != null) {
                    int fid = w.inFid;
                    int gen = w.inGen;
                    int op = w.inOp;
                    w.inFid = -1;
                    w.inOp = 0;
                    if (key.isValid()) key.interestOps(key.interestOps() & ~op);
                    wakeIoFiber(rt, fid, gen, res);
                }
            }
            if (w.outFid >= 0 && (rops & SelectionKey.OP_WRITE) != 0 && key.isValid()) {
                Object res = rt.io.netTryWrite((SocketChannel) key.channel(), w.writeBuf);
                if (res != null) {
                    int fid = w.outFid;
                    int gen = w.outGen;
                    w.outFid = -1;
                    w.writeBuf = null;
                    if (key.isValid()) key.interestOps(key.interestOps() & ~SelectionKey.OP_WRITE);
                    wakeIoFiber(rt, fid, gen, res);
                }
            }
        }
    }
    static void suspend(KeelRt rt, int status) {
        KeelRt.Fiber f = rt.getFiber(rt.currentFiber);
        f.status = status;
        if (status == KeelRt.Fiber.WOKEN) enqueue(rt, rt.currentFiber);
        if (f.pending != null) {
            KeelRt.KFailure p = f.pending;
            f.pending = null;
            interrupt(rt, rt.currentFiber, p);
        }
        rt.setCtrlParked();
    }
    static void suspendFast(KeelRt rt, int status) {
        KeelRt.Fiber f = rt.getFiber(rt.currentFiber);
        f.status = status;
        if (status == KeelRt.Fiber.WOKEN) enqueue(rt, rt.currentFiber);
        if (f.pending != null) {
            KeelRt.KFailure p = f.pending;
            f.pending = null;
            interrupt(rt, rt.currentFiber, p);
        }
    }
    static void addFailure(KeelRt rt, KeelRt.Drain d, KeelRt.KFailure reason) {
        int extraLen = (reason.primary.equals("cancelled") ? 0 : 1) + reason.supMsgs.length;
        if (extraLen == 0) return;
        String[] em = new String[extraLen];
        int[] es = new int[extraLen];
        int pos = 0;
        if (!reason.primary.equals("cancelled")) {
            em[pos] = reason.primary;
            es[pos] = reason.spanId;
            pos++;
        }
        System.arraycopy(reason.supMsgs, 0, em, pos, reason.supMsgs.length);
        System.arraycopy(reason.supSpans, 0, es, pos, reason.supSpans.length);
        if (!d.failed) {
            d.failed = true;
            String[] tailM = Arrays.copyOfRange(em, 1, em.length);
            int[] tailS = Arrays.copyOfRange(es, 1, es.length);
            d.errVal = new KeelRt.KFailure(em[0], tailM, tailS, es[0]);
        } else {
            int n = d.errVal.supMsgs.length;
            String[] nm = Arrays.copyOf(d.errVal.supMsgs, n + em.length);
            int[] ns = Arrays.copyOf(d.errVal.supSpans, n + es.length);
            System.arraycopy(em, 0, nm, n, em.length);
            System.arraycopy(es, 0, ns, n, es.length);
            d.errVal = new KeelRt.KFailure(d.errVal.primary, nm, ns, d.errVal.spanId);
        }
    }
    static void leaveScope(KeelRt rt, boolean failed, Object okVal, KeelRt.KFailure errVal) {
        drainScope(rt, new KeelRt.Drain(failed, okVal, errVal));
    }
    static void drainScope(KeelRt rt, KeelRt.Drain d) {
        KeelRt.Fiber owner = rt.getFiber(rt.currentFiber);
        int gid = owner.group;
        KeelRt.Group g = rt.getGroup(gid);
        while (!d.batch.isEmpty() || !g.children.isEmpty()) {
            if (d.batch.isEmpty()) {
                d.batch = g.children;
                g.children = new ArrayList<Integer>();
                for (int i = d.batch.size() - 1; i >= 0; i--) {
                    interrupt(rt, d.batch.get(i).intValue(), KeelRt.failure(g.spanId, "cancelled"));
                }
            }
            int lastIdx = d.batch.size() - 1;
            int id = d.batch.get(lastIdx).intValue();
            KeelRt.Fiber child = rt.getFiber(id);
            if (child == null) {
                d.batch.remove(lastIdx);
            } else if (child.status == KeelRt.Fiber.FINISHED) {
                if (child.finFailed && !child.task.joined) addFailure(rt, d, child.finErr);
                rt.fiberArr[id] = null;
                d.batch.remove(lastIdx);
            } else {
                child.waiters.addLast(rt.currentFiber);
                owner.drain = d;
                owner.drainChild = id;
                suspend(rt, KeelRt.Fiber.DRAINING);
                return;
            }
        }
        owner.group = g.previous;
        if (gid != 0) rt.groupArr[gid] = null;
        if (d.failed) rt.setCtrlAcceptErr(d.errVal); else rt.setCtrlAcceptOk(d.okVal);
    }
    static Object joined(KeelRt.KTask h) {
        h.joined = true;
        return h.errVal != null ? KeelRt.err(h.errVal) : KeelRt.ok(h.okVal);
    }
    static int handCtrl(KeelRt.Frame f, int dst, int nextPc, int spanId) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        return KeelRt.ST_STEP;
    }
    static int handOk(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId, Object val) {
        if (dst >= 0) f.slots[dst] = val;
        f.pc = nextPc;
        f.spanId = spanId;
        return rt.bounded ? KeelRt.ST_BOUNDED_CONT : KeelRt.ST_CONTINUE;
    }
    static int handInvoke(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId,
                                  int fnId, Object[] args, int depth, KeelRt.Cont after) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        rt.invFnId = fnId;
        rt.invArgs = args;
        rt.invSpanId = spanId;
        rt.invDepth = depth;
        rt.invAfter = after;
        return KeelRt.ST_INVOKE;
    }
    static int handErr(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId, KeelRt.KFailure err) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        rt.errVal = err;
        return KeelRt.ST_ERR;
    }
    static int handParked(KeelRt.Frame f, int dst, int nextPc, int spanId) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        return KeelRt.ST_PARKED;
    }
    public static int doReturn(KeelRt rt, Object val) {
        rt.retVal = val;
        return KeelRt.ST_RETURN;
    }
    public static int doPanic(KeelRt rt, KeelRt.Frame f, Object msg, int spanId) {
        f.spanId = spanId;
        rt.errVal = KeelRt.failure(spanId, (String) msg);
        return KeelRt.ST_ERR;
    }
    public static int doUnreachable(KeelRt rt, KeelRt.Frame f, int spanId) {
        throw new IllegalStateException("unreachable terminator at span " + spanId);
    }
    public static int constGetIdxStep(KeelRt rt, KeelRt.Frame f, int idx, String name, int dst, int nextPc, int spanId) {
        Object[] cs = rt.constSlots;
        if (cs != null) return handOk(rt, f, dst, nextPc, spanId, cs[idx]);
        return constGet(rt, f, name, dst, nextPc, spanId);
    }
    public static int constGet(KeelRt rt, KeelRt.Frame f, String name, int dst, int nextPc, int spanId) {
        Object cached = rt.constCache.get(name);
        if (cached != null) {
            return handOk(rt, f, dst, nextPc, spanId, cached);
        }
        if (!rt.bounded) {
            rt.fatal = KeelRt.failure(spanId, "missing constant " + name);
            rt.setCtrlExitErr(rt.fatal);
            return handCtrl(f, dst, nextPc, spanId);
        }
        if (!rt.constActive.add(name)) {
            rt.fatal = KeelRt.failure(spanId, "cyclic constant " + name);
            rt.setCtrlExitErr(rt.fatal);
            return handCtrl(f, dst, nextPc, spanId);
        }
        int initFn = rt.constInit.get(name).intValue();
        return handInvoke(rt, f, dst, nextPc, spanId, initFn, KeelRt.EMPTY_OBJS, f.depth + 1, new KeelRt.Cont(KeelRt.Cont.INIT, name));
    }
    private static int finishInlineUnwind(KeelRt rt, ArrayList<KeelRt.Frame> stk, KeelRt.Frame f, KeelRt.Frame cf,
                                          int dst, int nextPc, int spanId, KeelRt.KFailure err) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        unwindFrame(rt, cf, err);
        if (rt.ctrlKind == KeelRt.CTRL_EXIT_ERR && stk.get(stk.size() - 1) == cf) {
            KeelRt.KFailure unwound = rt.ctrlErr;
            rt.ctrlErr = null;
            stk.remove(stk.size() - 1);
            rt.recycleFrame(cf);
            if (f.guardTop > 0 && f.guardCleanups[f.guardTop - 1] == null) {
                int gt = --f.guardTop;
                long h = f.guardHandlers[gt];
                f.pc = (int) (h >>> 32);
                int hparam = (int) h;
                if (hparam >= 0) f.slots[hparam] = unwound;
                return KeelRt.ST_CONTINUE;
            }
            return handErr(rt, f, dst, nextPc, spanId, unwound);
        }
        return KeelRt.ST_STEP;
    }
    private static int handInlineErrToCaller(KeelRt rt, ArrayList<KeelRt.Frame> stk, KeelRt.Frame f, KeelRt.Frame cf,
                                             int dst, int nextPc, int spanId, KeelRt.KFailure err, boolean checkRecover) {
        if (cf.guardTop == 0) {
            stk.remove(stk.size() - 1);
            rt.recycleFrame(cf);
            if (checkRecover && f.guardTop > 0 && f.guardCleanups[f.guardTop - 1] == null) {
                int gt = --f.guardTop;
                long h = f.guardHandlers[gt];
                f.pc = (int) (h >>> 32);
                f.spanId = spanId;
                int hparam = (int) h;
                if (hparam >= 0) f.slots[hparam] = err;
                return KeelRt.ST_CONTINUE;
            }
            return handErr(rt, f, dst, nextPc, spanId, err);
        }
        return finishInlineUnwind(rt, stk, f, cf, dst, nextPc, spanId, err);
    }
    private static int callInlineSlow(KeelRt rt, ArrayList<KeelRt.Frame> stk, KeelRt.Frame f, KeelRt.Frame cf,
                                      int fnId, int st, int dst, int nextPc, int spanId, boolean isCallDirect) {
        if (st == KeelRt.ST_CONTINUE && rt.fatal == null) {
            try {
                do {
                    st = rt.dispatch.call(fnId, rt, cf, cf.pc);
                } while (st == KeelRt.ST_CONTINUE && rt.fatal == null);
            } catch (KeelRt.GuestPanic gp) {
                return handInlineErrToCaller(rt, stk, f, cf, dst, nextPc, spanId, gp.failure, isCallDirect);
            }
            if (st == KeelRt.ST_RETURN && rt.fatal == null) {
                Object res = isCallDirect ? rt.retVal : KeelRt.UNIT;
                rt.retVal = null;
                stk.remove(stk.size() - 1);
                rt.recycleFrame(cf);
                return handOk(rt, f, dst, nextPc, spanId, res);
            }
        }
        if (st == KeelRt.ST_ERR && rt.fatal == null) {
            KeelRt.KFailure err = rt.errVal;
            rt.errVal = null;
            return handInlineErrToCaller(rt, stk, f, cf, dst, nextPc, spanId, err, isCallDirect);
        }
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        stepToCtrlFields(rt, st);
        return KeelRt.ST_STEP;
    }
    public static int callDirect(KeelRt rt, KeelRt.Frame f, int fnId, Object[] args, int dst, int nextPc, int spanId) {
        ArrayList<KeelRt.Frame> stk = rt.curStack;
        if (!rt.bounded && rt.fatal == null && f.depth < 64 && f.depth < rt.maxDepth && stk != null) {
            KeelRt.FuncInfo fi = rt.getFunc(fnId);
            if (fi != null && args.length == fi.paramSlots.length) {
                KeelRt.Frame cf = rt.borrowFrame(fnId, f.depth + 1, KeelRt.Cont.CONT_STORE, fi.slotCount, spanId);
                int[] pslots = fi.paramSlots;
                Object[] cslots = cf.slots;
                for (int i = 0; i < args.length; i++) cslots[pslots[i]] = args[i];
                stk.add(cf);
                int st;
                try {
                    do {
                        st = rt.dispatch.call(fnId, rt, cf, cf.pc);
                    } while (st == KeelRt.ST_CONTINUE && rt.fatal == null);
                } catch (KeelRt.GuestPanic gp) {
                    return handInlineErrToCaller(rt, stk, f, cf, dst, nextPc, spanId, gp.failure, true);
                }
                if (st == KeelRt.ST_RETURN && rt.fatal == null) {
                    Object res = rt.retVal;
                    rt.retVal = null;
                    stk.remove(stk.size() - 1);
                    rt.recycleFrame(cf);
                    return handOk(rt, f, dst, nextPc, spanId, res);
                }
                return callInlineSlow(rt, stk, f, cf, fnId, st, dst, nextPc, spanId, true);
            }
        }
        return handInvoke(rt, f, dst, nextPc, spanId, fnId, args, f.depth + 1, KeelRt.Cont.CONT_STORE);
    }
    public static int callIndirect(KeelRt rt, KeelRt.Frame f, Object[] args, int dst, int nextPc, int spanId) {
        KeelRt.KClosure cb = (KeelRt.KClosure) args[0];
        Object[] callArgs = KeelColOps.concatArrays(cb.caps, Arrays.copyOfRange(args, 1, args.length));
        return handInvoke(rt, f, dst, nextPc, spanId, cb.fnId, callArgs, f.depth + 1, KeelRt.Cont.CONT_STORE);
    }
    public static int callWitness(KeelRt rt, KeelRt.Frame f, String method, Object[] args, int dst, int nextPc, int spanId) {
        KeelRt.KEvidence ev = (KeelRt.KEvidence) args[0];
        String target = ev.name + "." + method;
        Integer tid = rt.funcByName.get(target);
        if (tid != null) {
            Object[] callArgs = KeelColOps.concatArrays(ev.deps, Arrays.copyOfRange(args, 1, args.length));
            return handInvoke(rt, f, dst, nextPc, spanId, tid.intValue(), callArgs, f.depth + 1, KeelRt.Cont.CONT_STORE);
        }
        if ("show".equals(method)) return handOk(rt, f, dst, nextPc, spanId, KeelValOps.scalarString(args[1]));
        if ("eq".equals(method)) return binaryEq(rt, f, 1, args[1], args[2], dst, nextPc, spanId, true);
        if ("hash".equals(method)) {
            KeelRt.KHashState hs = (KeelRt.KHashState) args[2];
            hs.hash = KeelValOps.hashValue(rt, spanId, f.depth, hs.hash, args[1]);
            return handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
        }
        throw new IllegalStateException("unknown witness method: " + target);
    }
    public static int binaryEq(KeelRt rt, KeelRt.Frame f, int positive, Object a, Object b, int dst, int nextPc, int spanId) {
        return binaryEq(rt, f, positive, a, b, dst, nextPc, spanId, false);
    }
    static int binaryEq(KeelRt rt, KeelRt.Frame f, int positive, Object a, Object b, int dst, int nextPc, int spanId, boolean asKey) {
        boolean eq = KeelValOps.compareValue(rt, spanId, f.depth, asKey, a, b);
        return handOk(rt, f, dst, nextPc, spanId, Boolean.valueOf(eq == (positive != 0)));
    }
    public static int deferRun(KeelRt rt, KeelRt.Frame f, int dst, int nextPc, int spanId) {
        int gt = --f.guardTop;
        KeelRt.KClosure cb = f.guardCleanups[gt];
        f.guardCleanups[gt] = null;
        ArrayList<KeelRt.Frame> stk = rt.curStack;
        if (!rt.bounded && rt.fatal == null && f.depth < 64 && f.depth <= rt.maxDepth && stk != null) {
            KeelRt.FuncInfo fi = rt.getFunc(cb.fnId);
            Object[] caps = cb.caps;
            if (fi != null && caps.length == fi.paramSlots.length) {
                KeelRt.Frame cf = rt.borrowFrame(cb.fnId, f.depth, KeelRt.Cont.CONT_DISCARD, fi.slotCount, spanId);
                int[] pslots = fi.paramSlots;
                Object[] cslots = cf.slots;
                for (int i = 0; i < caps.length; i++) cslots[pslots[i]] = caps[i];
                stk.add(cf);
                int st;
                try {
                    st = rt.dispatch.call(cb.fnId, rt, cf, 0);
                } catch (KeelRt.GuestPanic gp) {
                    return handInlineErrToCaller(rt, stk, f, cf, dst, nextPc, spanId, gp.failure, false);
                }
                if (st == KeelRt.ST_RETURN && rt.fatal == null) {
                    rt.retVal = null;
                    stk.remove(stk.size() - 1);
                    rt.recycleFrame(cf);
                    return handOk(rt, f, dst, nextPc, spanId, KeelRt.UNIT);
                }
                return callInlineSlow(rt, stk, f, cf, cb.fnId, st, dst, nextPc, spanId, false);
            }
        }
        return handInvoke(rt, f, dst, nextPc, spanId, cb.fnId, cb.caps, f.depth, KeelRt.Cont.CONT_DISCARD);
    }
    public static int collectionGet(KeelRt rt, KeelRt.Frame f, Object recv, Object idxObj, int dst, int nextPc, int spanId) {
        Object c = KeelColOps.unwrapContents(recv);
        if (c instanceof KeelRt.KList) {
            KeelRt.KList l = (KeelRt.KList) c;
            long idx = ((Long) idxObj).longValue();
            int sz = l.size();
            if (idx < 0L || idx >= (long) sz) return handOk(rt, f, dst, nextPc, spanId, KeelRt.OPT_NONE);
            int ii = (int) idx;
            Object res = l.kind == KeelRt.KList.KIND_I64 ? KeelRt.someI64(l.i64[ii])
                : (l.kind == KeelRt.KList.KIND_F64 ? KeelRt.someF64(l.f64[ii]) : KeelRt.some(l.items.get(ii)));
            return handOk(rt, f, dst, nextPc, spanId, res);
        }
        Object res = KeelColOps.collectionMember(rt, spanId, f.depth, "get", new Object[] { recv, idxObj });
        return handOk(rt, f, dst, nextPc, spanId, res);
    }
    public static Object fieldGetLen(int spanId, Object recv) {
        Object c = KeelColOps.unwrapContents(recv);
        if (c instanceof KeelRt.KList) return Long.valueOf((long) ((KeelRt.KList) c).size());
        if (c instanceof KeelRt.KBytes) return Long.valueOf((long) ((KeelRt.KBytes) c).len);
        if (c instanceof KeelRt.KSlice) return Long.valueOf((long) ((KeelRt.KSlice) c).len);
        return KeelValOps.fieldGet(spanId, "len", recv);
    }
    public static int collectionOpCall(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if (("map".equals(op) || "for_each".equals(op)) && args.length == 2) {
            Object recv = args[0];
            KeelRt.KList list = (KeelRt.KList) KeelColOps.unwrapContents(recv);
            KeelRt.KClosure cb = (KeelRt.KClosure) args[1];
            ArrayList<Object> mapped = "map".equals(op) ? new ArrayList<Object>() : null;
            KeelRt.IterState it = new KeelRt.IterState(recv, KeelColOps.colVersion(recv), list.boxed(), cb, mapped);
            advanceIter(rt, f, it);
            return handCtrl(f, dst, nextPc, spanId);
        }
        Object res = KeelColOps.collectionMember(rt, spanId, f.depth, op, args);
        return handOk(rt, f, dst, nextPc, spanId, res);
    }
    public static int builderOpCall(KeelRt rt, KeelRt.Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        Object res = KeelColOps.collectionMember(rt, spanId, f.depth, op, args);
        return handOk(rt, f, dst, nextPc, spanId, res);
    }
    public static int canRunFast(KeelRt rt, KeelRt.Frame f) {
        return (!rt.bounded && rt.maxDepth > 260 && f.guardTop == 0 && f.depth < 256) ? 1 : 0;
    }
    public static int canCallDirectFast(KeelRt rt, KeelRt.Frame f) {
        return (!rt.bounded && rt.maxDepth > 260 && f.depth < 255) ? 1 : 0;
    }
    public static int frameDepth(KeelRt.Frame f) { return f.depth; }
    public static void checkDepth(KeelRt rt, int depth, int spanId) {
        if (depth > rt.maxDepth) KeelRt.panicAt(spanId, "stack overflow");
    }
    private static Object finishSyncDrive(KeelRt rt, ArrayList<KeelRt.Frame> stack) {
        int resKind = drive(rt, stack);
        Object resVal = rt.ctrlVal;
        KeelRt.KFailure resErr = rt.ctrlErr;
        rt.ctrlVal = null;
        rt.ctrlErr = null;
        if (resKind == KeelRt.CTRL_EXIT_OK) return resVal;
        if (resKind == KeelRt.CTRL_EXIT_ERR) throw new KeelRt.GuestPanic(resErr);
        throw new IllegalStateException("suspended sync call");
    }
    private static Object callSyncBridgeSlow(KeelRt rt, int fnId, Object[] args, int spanId, int depth) {
        ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>(4);
        rt.setCtrlInvoke(fnId, args, spanId, depth, KeelRt.Cont.CONT_STORE);
        return finishSyncDrive(rt, stack);
    }
    private static Object callSyncBridgeFinish(KeelRt rt, KeelRt.Frame cf, int fnId, int st, KeelRt.GuestPanic caught) {
        if (caught != null) {
            if (cf.guardTop == 0) {
                rt.recycleFrame(cf);
                throw caught;
            }
            ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>(4);
            stack.add(cf);
            unwindFrame(rt, cf, caught.failure);
            return finishSyncDrive(rt, stack);
        }
        if (st == KeelRt.ST_CONTINUE && rt.fatal == null) {
            ArrayList<KeelRt.Frame> prevStack = rt.curStack;
            rt.curStack = null;
            KeelRt.GuestPanic gp2 = null;
            try {
                do {
                    st = rt.dispatch.call(fnId, rt, cf, cf.pc);
                } while (st == KeelRt.ST_CONTINUE && rt.fatal == null);
            } catch (KeelRt.GuestPanic gp) {
                st = -1;
                gp2 = gp;
            } finally {
                rt.curStack = prevStack;
            }
            if (gp2 != null) {
                if (cf.guardTop == 0) {
                    rt.recycleFrame(cf);
                    throw gp2;
                }
                ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>(4);
                stack.add(cf);
                unwindFrame(rt, cf, gp2.failure);
                return finishSyncDrive(rt, stack);
            }
            if (st == KeelRt.ST_RETURN && rt.fatal == null) {
                Object res = rt.retVal;
                rt.retVal = null;
                rt.recycleFrame(cf);
                return res;
            }
        }
        if (st == KeelRt.ST_ERR && rt.fatal == null && cf.guardTop == 0) {
            KeelRt.KFailure err = rt.errVal;
            rt.errVal = null;
            rt.recycleFrame(cf);
            throw new KeelRt.GuestPanic(err);
        }
        ArrayList<KeelRt.Frame> stack = new ArrayList<KeelRt.Frame>(4);
        stack.add(cf);
        if (rt.fatal != null) rt.setCtrlExitErr(rt.fatal);
        else stepToCtrlFields(rt, st);
        return finishSyncDrive(rt, stack);
    }
    public static Object callSyncBridge(KeelRt rt, int fnId, Object[] args, int spanId, int depth) {
        if (!rt.bounded && rt.fatal == null && depth <= rt.maxDepth) {
            KeelRt.FuncInfo fi = rt.getFunc(fnId);
            if (fi != null && args.length == fi.paramSlots.length) {
                KeelRt.Frame cf = rt.borrowFrame(fnId, depth, KeelRt.Cont.CONT_STORE, fi.slotCount, spanId);
                int[] pslots = fi.paramSlots;
                Object[] cslots = cf.slots;
                for (int i = 0; i < args.length; i++) cslots[pslots[i]] = args[i];
                ArrayList<KeelRt.Frame> prevStack = rt.curStack;
                rt.curStack = null;
                int st;
                KeelRt.GuestPanic caught = null;
                try {
                    st = rt.dispatch.call(fnId, rt, cf, 0);
                } catch (KeelRt.GuestPanic gp) {
                    st = -1;
                    caught = gp;
                } finally {
                    rt.curStack = prevStack;
                }
                if (st == KeelRt.ST_RETURN && rt.fatal == null) {
                    Object res = rt.retVal;
                    rt.retVal = null;
                    rt.recycleFrame(cf);
                    return res;
                }
                return callSyncBridgeFinish(rt, cf, fnId, st, caught);
            }
        }
        return callSyncBridgeSlow(rt, fnId, args, spanId, depth);
    }
    public static Object callIndirectSync(KeelRt rt, Object cloObj, Object[] extraArgs, int spanId, int depth) {
        KeelRt.KClosure cb = (KeelRt.KClosure) cloObj;
        Object[] callArgs = extraArgs.length == 0 ? cb.caps : KeelColOps.concatArrays(cb.caps, extraArgs);
        return callSyncBridge(rt, cb.fnId, callArgs, spanId, depth);
    }
    public static long callIndirectII_I(KeelRt rt, Object cloObj, long a, long b, int spanId, int depth) {
        if (cloObj instanceof KeelRt.KClosure) {
            KeelRt.KClosure cb = (KeelRt.KClosure) cloObj;
            if (cb.caps.length == 0 && !rt.bounded && rt.maxDepth > 260 && depth < 256) {
                int slot = rt.getFastII_ISlot(cb.fnId);
                if (slot >= 0) return rt.dispatch.callFastII_I(slot, rt, depth, a, b);
            }
        }
        return KeelRt.unboxI64(callIndirectSync(rt, cloObj, new Object[] { KeelRt.boxI64(a), KeelRt.boxI64(b) }, spanId, depth));
    }
    public static Object callWitnessSync(KeelRt rt, int depth, int spanId, String method, Object[] args) {
        KeelRt.KEvidence ev = (KeelRt.KEvidence) args[0];
        String target = ev.name + "." + method;
        Integer tid = rt.funcByName.get(target);
        if (tid != null) {
            Object[] callArgs = KeelColOps.concatArrays(ev.deps, Arrays.copyOfRange(args, 1, args.length));
            return callSyncBridge(rt, tid.intValue(), callArgs, spanId, depth + 1);
        }
        if ("show".equals(method)) return KeelValOps.scalarString(args[1]);
        if ("eq".equals(method)) return Boolean.valueOf(KeelValOps.compareValue(rt, spanId, depth, true, args[1], args[2]));
        if ("hash".equals(method)) {
            KeelRt.KHashState hs = (KeelRt.KHashState) args[2];
            hs.hash = KeelValOps.hashValue(rt, spanId, depth, hs.hash, args[1]);
            return KeelRt.UNIT;
        }
        throw new IllegalStateException("unknown witness method: " + target);
    }
    public static Object constGetSync(KeelRt rt, String name, int spanId) {
        Object cached = rt.constCache.get(name);
        if (cached != null) return cached;
        KeelRt.panicAt(spanId, "missing constant " + name);
        return KeelRt.UNIT;
    }
    public static Object constGetIdx(KeelRt rt, int idx) {
        return rt.constSlots[idx];
    }
}
