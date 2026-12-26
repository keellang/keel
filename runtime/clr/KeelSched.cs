// Keel CLR Managed Runtime Shim - Concurrency, Frames, Scheduler & Parallel Ops (ABI v1)
// Modern cross-platform .NET (CoreCLR / RyuJIT, .NET 10 / 11+) compiled via Roslyn csc.dll.
using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Buffers.Text;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Net;
using System.Net.Sockets;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.Arm;
using System.Runtime.Intrinsics.X86;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Win32.SafeHandles;

namespace Keel.Clr
{
    public sealed class MutexObj
    {
        public Val Contents;
        public Val CachedGuard;
        public bool Locked;
        public bool Poisoned;
        public MutexObj(Val contents) { Contents = contents; }
    }

    internal sealed class IntRing
    {
        private int[] _data = new int[4];
        private int _head;
        public int Count;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Enqueue(int v)
        {
            if (Count == _data.Length) Grow();
            _data[(_head + Count) & (_data.Length - 1)] = v;
            Count++;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int Dequeue()
        {
            int v = _data[_head];
            _head = (_head + 1) & (_data.Length - 1);
            Count--;
            return v;
        }

        public void Remove(int id)
        {
            int n = Count;
            if (n == 0) return;
            int mask = _data.Length - 1;
            int write = 0;
            for (int i = 0; i < n; i++)
            {
                int x = _data[(_head + i) & mask];
                if (x != id)
                {
                    _data[(_head + write) & mask] = x;
                    write++;
                }
            }
            Count = write;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void Grow()
        {
            int oldCap = _data.Length;
            int[] next = new int[oldCap * 2];
            int mask = oldCap - 1;
            for (int i = 0; i < Count; i++)
                next[i] = _data[(_head + i) & mask];
            _data = next;
            _head = 0;
        }
    }

    public sealed class ChannelObj
    {
        public long[] Longs;
        public int LongHead;
        public int LongCount;
        public Queue<Val> Messages;
        internal IntRing Readers;
        public bool Closed;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void EnqueueLong(long v)
        {
            long[] arr = Longs;
            if (arr == null || LongCount == arr.Length) arr = GrowLongs();
            arr[(LongHead + LongCount) & (arr.Length - 1)] = v;
            LongCount++;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public long DequeueLong()
        {
            long[] arr = Longs;
            long v = arr[LongHead];
            LongHead = (LongHead + 1) & (arr.Length - 1);
            LongCount--;
            return v;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private long[] GrowLongs()
        {
            if (Longs == null)
            {
                Longs = new long[8];
                LongHead = 0;
                return Longs;
            }
            int oldCap = Longs.Length;
            long[] next = new long[oldCap * 2];
            int tail = LongHead + LongCount;
            if (tail <= oldCap)
            {
                Array.Copy(Longs, LongHead, next, 0, LongCount);
            }
            else
            {
                int first = oldCap - LongHead;
                Array.Copy(Longs, LongHead, next, 0, first);
                Array.Copy(Longs, 0, next, first, LongCount - first);
            }
            Longs = next;
            LongHead = 0;
            return next;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal void EnqueueReader(int fid)
        {
            IntRing r = Readers;
            if (r == null) { r = new IntRing(); Readers = r; }
            r.Enqueue(fid);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SendBuffered(Val msg)
        {
            if (Messages == null && msg.Kind == ValKind.Int)
            {
                EnqueueLong(msg.I);
                return;
            }
            if (Messages == null) Messages = new Queue<Val>();
            Messages.Enqueue(msg);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public Val TryRecv()
        {
            if (LongCount > 0) return Val.SomeI64(DequeueLong());
            if (Messages != null && Messages.Count > 0) return Val.Some(Messages.Dequeue());
            return null;
        }
    }

    public sealed class TaskObj
    {
        public int Id;
        public bool Done;
        public bool Ok;
        public Val Value;
        public Failure Error;
        public bool Joined;
        public TaskObj(int id) { Id = id; }
    }

    public enum GuardKind { Cleanup, Handler }

    public sealed class GuardEntry
    {
        public GuardKind Kind;
        public Val Cleanup;
        public int HandlerBlock;
        public GuardEntry(Val cb) { Kind = GuardKind.Cleanup; Cleanup = cb; }
        public GuardEntry(int block) { Kind = GuardKind.Handler; HandlerBlock = block; }
    }

    public sealed class IterationState
    {
        public Val Recv;
        public int Version;
        public List<Val> Items;
        public Val Callback;
        public List<Val> Mapped;
        public int Index;
    }

    public sealed class ReduceStep
    {
        public bool IsRight;
        public int Lo;
        public int Len;
        public Val Left;
        public static ReduceStep Right(int lo, int len) { return new ReduceStep { IsRight = true, Lo = lo, Len = len }; }
        public static ReduceStep Combine(Val left) { return new ReduceStep { IsRight = false, Left = left }; }
    }

    public sealed class ReduceState
    {
        public List<Val> Items;
        public Val Callback;
        public Stack<ReduceStep> Pending = new Stack<ReduceStep>();
    }

    public enum ContKind { Store, Init, Discard, Unwind, Unlock, ScopeExit, NextItem, ReduceResume }

    public sealed class Continuation
    {
        public ContKind Kind;
        public string Name;
        public Failure Primary;
        public Val Guard;
        public IterationState Iter;
        public ReduceState Reduce;
        public static Continuation Store = new Continuation { Kind = ContKind.Store };
        public static Continuation Discard = new Continuation { Kind = ContKind.Discard };
        public static Continuation ScopeExit = new Continuation { Kind = ContKind.ScopeExit };
    }

    public sealed class Frame
    {
        public FuncInfo Code;
        public int Depth;
        public Continuation After;
        public int Block;
        public int Pc;
        public int Dst;
        public Span At;
        public Val[] Slots;
        public List<GuardEntry> Guards;

        public Frame(FuncInfo code, int depth, Continuation after, Span at)
        {
            Code = code;
            Depth = depth;
            After = after;
            Block = code.EntryBlock;
            Pc = 0;
            At = at;
            Slots = new Val[Math.Max(1, code.MaxSlot + 1)];
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Reset(FuncInfo code, int depth, Continuation after, Span at)
        {
            Code = code;
            Depth = depth;
            After = after;
            Block = code.EntryBlock;
            Pc = 0;
            Dst = 0;
            At = at;
            int need = Math.Max(1, code.MaxSlot + 1);
            if (Slots.Length < need) Slots = new Val[need];
            if (Guards != null && Guards.Count > 0) Guards.Clear();
        }

        public int get_Block() { return Block; }
        public int get_Pc() { return Pc; }
        public void JumpBlock(int blockIdx) { Block = blockIdx; Pc = 0; }

        public void SetSlot(int slot, Val v)
        {
            if (slot >= Slots.Length)
            {
                int n = Math.Max(slot + 1, Slots.Length * 2);
                Array.Resize(ref Slots, n);
            }
            Slots[slot] = v;
        }

        public Val GetSlot(int slot)
        {
            if (slot < 0 || slot >= Slots.Length || Slots[slot] == null)
                throw new InvalidOperationException("undefined SSA slot " + slot + " in " + Code.Name);
            return Slots[slot];
        }
    }

    internal sealed class GroupState
    {
        public int Previous;
        public Span At;
        public List<int> Children = new List<int>();
        public GroupState(int prev, Span at) { Previous = prev; At = at; }
    }

    internal sealed class DrainState
    {
        public bool Ok = true;
        public Val Value;
        public Failure Error;
        public List<int> Batch = new List<int>();
    }

    internal enum FiberStatus { Fresh, Running, Receiving, Woken, Joining, Draining, WaitingIo, Interrupted, Finished }

    internal sealed class Fiber
    {
        public TaskObj Task;
        public FiberStatus Status;
        public int Group;
        public IntRing Waiters;
        public Failure Pending;
        public int Generation;
        public Span FreshAt;
        public Val FreshCb;
        public ChannelObj RecvCh;
        public Val WokenVal;
        public TaskObj JoinTarget;
        public DrainState Drain;
        public int DrainChild;
        public CancellationTokenSource IoCts;
        public IoWaitState IoWait;
        public Failure InterruptReason;
        public DrainState InterruptDrain;
        public Stack<Frame> Stack = new Stack<Frame>();

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void EnqueueWaiter(int id)
        {
            IntRing w = Waiters;
            if (w == null) { w = new IntRing(); Waiters = w; }
            w.Enqueue(id);
        }
    }

    internal readonly struct QueueItem
    {
        public readonly int Id;
        public readonly int Gen;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public QueueItem(int i, int g) { Id = i; Gen = g; }
    }

    internal sealed class Scheduler
    {
        internal static readonly double TicksPerMs = Stopwatch.Frequency / 1000.0;
        internal static readonly long MaxTimerDelayTicks = long.MaxValue / 4L;
        internal static readonly long MaxTimerDelayMs = (long)(MaxTimerDelayTicks / TicksPerMs);

        public int Current;
        public Fiber[] Fibers = new Fiber[32];
        public int NextFiber = 1;
        public GroupState[] Groups = new GroupState[16];
        public int NextGroup = 1;
        public Queue<QueueItem> Ready = new Queue<QueueItem>();
        public int PendingIo;

        private long[] _timerDeadlines;
        private int[] _timerSeqs;
        private int[] _timerFids;
        private int[] _timerGens;
        public int TimerSize;
        private int _nextTimerSeq;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static bool TimerLess(long dlA, int seqA, long dlB, int seqB)
        {
            long diff = unchecked(dlA - dlB);
            return diff < 0L || (diff == 0L && unchecked(seqA - seqB) < 0);
        }

        public void PushTimer(long ms, int fid, int gen)
        {
            long delayTicks;
            if (ms >= MaxTimerDelayMs) delayTicks = MaxTimerDelayTicks;
            else delayTicks = (long)Math.Ceiling(ms * TicksPerMs);
            long deadline = unchecked(Stopwatch.GetTimestamp() + delayTicks);
            int seq = _nextTimerSeq++;
            if (_timerDeadlines == null)
            {
                _timerDeadlines = new long[16];
                _timerSeqs = new int[16];
                _timerFids = new int[16];
                _timerGens = new int[16];
            }
            else if (TimerSize == _timerDeadlines.Length)
            {
                int ncap = _timerDeadlines.Length << 1;
                Array.Resize(ref _timerDeadlines, ncap);
                Array.Resize(ref _timerSeqs, ncap);
                Array.Resize(ref _timerFids, ncap);
                Array.Resize(ref _timerGens, ncap);
            }
            int i = TimerSize++;
            while (i > 0)
            {
                int p = (i - 1) >> 1;
                if (!TimerLess(deadline, seq, _timerDeadlines[p], _timerSeqs[p])) break;
                _timerDeadlines[i] = _timerDeadlines[p];
                _timerSeqs[i] = _timerSeqs[p];
                _timerFids[i] = _timerFids[p];
                _timerGens[i] = _timerGens[p];
                i = p;
            }
            _timerDeadlines[i] = deadline;
            _timerSeqs[i] = seq;
            _timerFids[i] = fid;
            _timerGens[i] = gen;
        }

        private void PopTimer()
        {
            int n = --TimerSize;
            if (n <= 0) return;
            long dl = _timerDeadlines[n];
            int seq = _timerSeqs[n];
            int fid = _timerFids[n];
            int gen = _timerGens[n];
            int i = 0;
            int half = n >> 1;
            while (i < half)
            {
                int c = (i << 1) + 1;
                int r = c + 1;
                if (r < n && TimerLess(_timerDeadlines[r], _timerSeqs[r], _timerDeadlines[c], _timerSeqs[c])) c = r;
                if (!TimerLess(_timerDeadlines[c], _timerSeqs[c], dl, seq)) break;
                _timerDeadlines[i] = _timerDeadlines[c];
                _timerSeqs[i] = _timerSeqs[c];
                _timerFids[i] = _timerFids[c];
                _timerGens[i] = _timerGens[c];
                i = c;
            }
            _timerDeadlines[i] = dl;
            _timerSeqs[i] = seq;
            _timerFids[i] = fid;
            _timerGens[i] = gen;
        }

        public void DrainTimers()
        {
            if (TimerSize == 0) return;
            long now = Stopwatch.GetTimestamp();
            while (TimerSize > 0)
            {
                int fid = _timerFids[0];
                int gen = _timerGens[0];
                Fiber f;
                if (!TryGetFiber(fid, out f) || f.Status != FiberStatus.WaitingIo || f.Generation != gen)
                {
                    PopTimer();
                    continue;
                }
                if (unchecked(_timerDeadlines[0] - now) <= 0L)
                {
                    PopTimer();
                    PendingIo--;
                    WakeReader(fid, Val.OkUnit);
                }
                else
                {
                    break;
                }
            }
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public bool TryNextTimerWaitTicks(out long remTicks)
        {
            while (TimerSize > 0)
            {
                int fid = _timerFids[0];
                int gen = _timerGens[0];
                Fiber f;
                if (!TryGetFiber(fid, out f) || f.Status != FiberStatus.WaitingIo || f.Generation != gen)
                {
                    PopTimer();
                    continue;
                }
                remTicks = unchecked(_timerDeadlines[0] - Stopwatch.GetTimestamp());
                return true;
            }
            remTicks = 0L;
            return false;
        }

        public Scheduler(Span at)
        {
            Groups[0] = new GroupState(0, at);
            Fiber root = new Fiber();
            root.Task = new TaskObj(0);
            root.Status = FiberStatus.Running;
            root.Group = 0;
            Fibers[0] = root;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public bool TryGetFiber(int id, out Fiber f)
        {
            Fiber[] arr = Fibers;
            if ((uint)id < (uint)arr.Length)
            {
                f = arr[id];
                return f != null;
            }
            f = null;
            return false;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void SetFiber(int id, Fiber f)
        {
            if (id >= Fibers.Length) GrowFibers(id + 1);
            Fibers[id] = f;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void GrowFibers(int minCap)
        {
            int next = Fibers.Length * 2;
            while (next < minCap) next *= 2;
            Array.Resize(ref Fibers, next);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void RemoveFiber(int id)
        {
            if ((uint)id < (uint)Fibers.Length) Fibers[id] = null;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void SetGroup(int id, GroupState g)
        {
            if (id >= Groups.Length) GrowGroups(id + 1);
            Groups[id] = g;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void GrowGroups(int minCap)
        {
            int next = Groups.Length * 2;
            while (next < minCap) next *= 2;
            Array.Resize(ref Groups, next);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void RemoveGroup(int id)
        {
            if ((uint)id < (uint)Groups.Length) Groups[id] = null;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void Enqueue(int id)
        {
            Fiber t = Fibers[id];
            t.Generation++;
            Ready.Enqueue(new QueueItem(id, t.Generation));
        }

        public Val Spawn(Span at, Val cb)
        {
            int id = NextFiber++;
            int gid = Fibers[Current].Group;
            TaskObj h = new TaskObj(id);
            Fiber f = new Fiber();
            f.Task = h;
            f.Status = FiberStatus.Fresh;
            f.Group = gid;
            f.FreshAt = at;
            f.FreshCb = cb;
            SetFiber(id, f);
            Groups[gid].Children.Add(id);
            Enqueue(id);
            return Val.MakeTask(h);
        }

        public void FinishTask(int id, bool ok, Val v, Failure err)
        {
            Fiber t = Fibers[id];
            t.Task.Done = true;
            t.Task.Ok = ok;
            t.Task.Value = v;
            t.Task.Error = err;
            t.Status = FiberStatus.Finished;
            IntRing w = t.Waiters;
            if (w != null)
            {
                while (w.Count > 0) Enqueue(w.Dequeue());
            }
        }

        public void Interrupt(int id, Failure reason)
        {
            Fiber t;
            if (!TryGetFiber(id, out t)) return;
            if (t.Status == FiberStatus.Finished) return;
            if (t.Status == FiberStatus.Fresh) { FinishTask(id, false, null, reason); return; }
            if (t.Status == FiberStatus.Running || t.Status == FiberStatus.Interrupted)
            {
                t.Pending = reason;
                return;
            }
            DrainState d = null;
            if (t.Status == FiberStatus.Receiving)
            {
                if (t.RecvCh.Readers != null) t.RecvCh.Readers.Remove(id);
            }
            else if (t.Status == FiberStatus.Joining)
            {
                Fiber tf;
                if (TryGetFiber(t.JoinTarget.Id, out tf) && tf.Waiters != null) tf.Waiters.Remove(id);
            }
            else if (t.Status == FiberStatus.Draining)
            {
                Fiber cf;
                if (TryGetFiber(t.DrainChild, out cf) && cf.Waiters != null) cf.Waiters.Remove(id);
                d = t.Drain;
            }
            else if (t.Status == FiberStatus.WaitingIo)
            {
                PendingIo--;
                CancellationTokenSource cts = t.IoCts;
                t.IoCts = null;
                t.IoWait = null;
                if (cts != null) { try { cts.Cancel(); } catch { } }
            }
            t.Status = FiberStatus.Interrupted;
            t.InterruptReason = reason;
            t.InterruptDrain = d;
            Enqueue(id);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public Failure TakeCancel()
        {
            Fiber t = Fibers[Current];
            Failure p = t.Pending;
            t.Pending = null;
            return p;
        }

        public void Suspend(FiberStatus st)
        {
            Fiber t = Fibers[Current];
            t.Status = st;
            if (st == FiberStatus.Woken) Enqueue(Current);
            Failure p = TakeCancel();
            if (p != null) Interrupt(Current, p);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void WakeReader(int id, Val v)
        {
            Fiber t = Fibers[id];
            t.Status = FiberStatus.Woken;
            t.WokenVal = v;
            Enqueue(id);
        }

        public Val EnterScope(Span at)
        {
            Fiber owner = Fibers[Current];
            int id = NextGroup++;
            SetGroup(id, new GroupState(owner.Group, at));
            owner.Group = id;
            return Val.MakeScope(id);
        }

        public static void AddFailure(DrainState d, Failure reason)
        {
            List<SuppressedItem> extra = new List<SuppressedItem>();
            if (reason.Primary != "cancelled") extra.Add(new SuppressedItem(reason.Primary, reason.At));
            extra.AddRange(reason.Suppressed);
            if (extra.Count == 0) return;
            if (d.Ok)
            {
                List<SuppressedItem> rest = new List<SuppressedItem>();
                for (int i = 1; i < extra.Count; i++) rest.Add(extra[i]);
                d.Ok = false;
                d.Error = new Failure(extra[0].Message, rest, extra[0].At);
            }
            else
            {
                d.Error.Suppressed.AddRange(extra);
            }
        }

        public bool DrainScope(DrainState d, out bool resOk, out Val resVal, out Failure resErr)
        {
            Fiber owner = Fibers[Current];
            int gid = owner.Group;
            GroupState g = Groups[gid];
            while (d.Batch.Count > 0 || g.Children.Count > 0)
            {
                if (d.Batch.Count == 0)
                {
                    d.Batch = g.Children;
                    g.Children = new List<int>();
                    for (int i = d.Batch.Count - 1; i >= 0; i--)
                        Interrupt(d.Batch[i], Failure.Simple(g.At, "cancelled"));
                }
                int cid = d.Batch[d.Batch.Count - 1];
                Fiber child;
                if (!TryGetFiber(cid, out child))
                {
                    d.Batch.RemoveAt(d.Batch.Count - 1);
                }
                else if (child.Status == FiberStatus.Finished)
                {
                    if (!child.Task.Ok && !child.Task.Joined) AddFailure(d, child.Task.Error);
                    RemoveFiber(cid);
                    d.Batch.RemoveAt(d.Batch.Count - 1);
                }
                else
                {
                    child.EnqueueWaiter(Current);
                    owner.Drain = d;
                    owner.DrainChild = cid;
                    Suspend(FiberStatus.Draining);
                    resOk = false; resVal = null; resErr = null;
                    return false; // parked
                }
            }
            owner.Group = g.Previous;
            if (gid != 0) RemoveGroup(gid);
            resOk = d.Ok; resVal = d.Value; resErr = d.Error;
            return true;
        }
    }


    public sealed partial class Rt
    {
        private Val ExecParReduceTree(Rt wrt, Val cb, FuncInfo rfi, Val[] caps, List<Val> items, int start, int count, int depth, Span at, out Failure err)
        {
            err = null;
            if (count == 1) return items[start];
            int mid = count / 2;
            Val left, right;
            if (count >= 32 && Environment.ProcessorCount > 1 && depth < 16)
            {
                Failure lerr = null, rerr = null;
                Val lv = null, rv = null;
                Parallel.Invoke(
                    () => { Rt w1 = new Rt(this); lv = ExecParReduceTree(w1, cb, rfi, caps, items, start, mid, depth + 1, at, out lerr); },
                    () => { Rt w2 = new Rt(this); rv = ExecParReduceTree(w2, cb, rfi, caps, items, start + mid, count - mid, depth + 1, at, out rerr); }
                );
                if (lerr != null) { err = lerr; return null; }
                if (rerr != null) { err = rerr; return null; }
                left = lv; right = rv;
            }
            else
            {
                left = ExecParReduceTree(wrt, cb, rfi, caps, items, start, mid, depth + 1, at, out err);
                if (err != null) return null;
                right = ExecParReduceTree(wrt, cb, rfi, caps, items, start + mid, count - mid, depth + 1, at, out err);
                if (err != null) return null;
            }
            Val[] callArgs = new Val[caps.Length + 2];
            if (caps.Length > 0) Array.Copy(caps, 0, callArgs, 0, caps.Length);
            callArgs[caps.Length] = left;
            callArgs[caps.Length + 1] = right;
            if (rfi.Fast != null)
            {
                try { return rfi.Fast(wrt, depth, callArgs); }
                catch (GuestPanicException gp) { err = gp.Failure; return null; }
            }
            return wrt.ApplyPure(depth - 1, at, cb.S, callArgs, out err);
        }

        private int AdvanceIter(Frame f, IterationState it)
        {
            if (it.Index == it.Items.Count)
                return SetVal(f, it.Mapped == null ? Val.Unit : Val.MakeList(it.Mapped));
            Continuation cont = new Continuation { Kind = ContKind.NextItem, Iter = it };
            return PauseClosure(it.Callback, new Val[] { it.Items[it.Index] }, f.At, f.Depth + 1, cont);
        }

        private int StartIter(Frame f, Val recv, Val cb, bool mapping)
        {
            Val c = ColOps.Contents(recv);
            List<Val> items = c.SnapshotBoxedList();
            int ver = recv.Kind == ValKind.Mutable ? ((MutCol)recv.Obj).Version : 0;
            IterationState it = new IterationState
            {
                Recv = recv,
                Version = ver,
                Items = items,
                Callback = cb,
                Mapped = mapping ? new List<Val>() : null,
                Index = 0
            };
            return AdvanceIter(f, it);
        }

        private int ReduceStep(Frame f, ReduceState ctx, int start, int count)
        {
            int i = start, len = count;
            while (len > 1)
            {
                int n = len / 2;
                ctx.Pending.Push(Keel.Clr.ReduceStep.Right(i + n, len - n));
                len = n;
            }
            return ReduceDeliver(f, ctx, ctx.Items[i]);
        }

        private int ReduceDeliver(Frame f, ReduceState ctx, Val val)
        {
            if (ctx.Pending.Count == 0) return SetVal(f, Val.Some(val));
            ReduceStep st = ctx.Pending.Pop();
            if (st.IsRight)
            {
                ctx.Pending.Push(Keel.Clr.ReduceStep.Combine(val));
                return ReduceStep(f, ctx, st.Lo, st.Len);
            }
            Continuation cont = new Continuation { Kind = ContKind.ReduceResume, Reduce = ctx };
            return PauseClosure(ctx.Callback, new Val[] { st.Left, val }, f.At, f.Depth + 1, cont);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private int ExecMutexWithLock(Frame f, Val muVal, Val cb, Span at)
        {
            MutexObj m = (MutexObj)muVal.Obj;
            if (m.Poisoned) return PauseErr(Failure.Simple(at, "mutex poisoned"));
            if (m.Locked) return PauseErr(Failure.Simple(at, "mutex already locked"));
            if (!_bounded && _maxDepth > 260 && f.Depth + 1 < 256)
            {
                FuncInfo mfi = ResolveClosureFunc(this, cb);
                if (mfi.Fast != null)
                {
                    m.Locked = true;
                    Val guard = m.CachedGuard ?? (m.CachedGuard = Val.MakeGuard(m));
                    Val[] caps = cb.ClosureCaps();
                    Val[] callArgs;
                    if (caps.Length == 0) { callArgs = _lockArg1; callArgs[0] = guard; }
                    else if (caps.Length == 1) { callArgs = _lockArg2; callArgs[0] = caps[0]; callArgs[1] = guard; }
                    else
                    {
                        callArgs = new Val[caps.Length + 1];
                        Array.Copy(caps, 0, callArgs, 0, caps.Length);
                        callArgs[caps.Length] = guard;
                    }
                    try
                    {
                        Val res = mfi.Fast(this, f.Depth + 1, callArgs);
                        m.Locked = false;
                        return SetVal(f, res);
                    }
                    catch (GuestPanicException gp)
                    {
                        m.Locked = false;
                        m.Poisoned = true;
                        return PauseErr(gp.Failure);
                    }
                }
            }
            m.Locked = true;
            Val guardSlow = m.CachedGuard ?? (m.CachedGuard = Val.MakeGuard(m));
            Continuation cont = new Continuation { Kind = ContKind.Unlock, Guard = guardSlow };
            return PauseClosure(cb, new Val[] { guardSlow }, at, f.Depth + 1, cont);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private int MapPrimitive<T>(Frame f, T[] input, int len, Func<Rt, int, T, T> map)
        {
            int depth = f.Depth + 1;
            T[] output = new T[len];
            if (len < 16 || Environment.ProcessorCount == 1)
            {
                try
                {
                    for (int i = 0; i < len; i++) output[i] = map(this, depth, input[i]);
                }
                catch (GuestPanicException gp) { return PauseErr(gp.Failure); }
            }
            else
            {
                int workers = Math.Min(Environment.ProcessorCount, (len + 7) / 8);
                int chunk = (len + workers - 1) / workers;
                Failure[] errors = new Failure[workers];
                Parallel.For(0, workers, w =>
                {
                    int lo = w * chunk;
                    int hi = Math.Min(len, lo + chunk);
                    Rt worker = new Rt(this);
                    try
                    {
                        for (int i = lo; i < hi; i++) output[i] = map(worker, depth, input[i]);
                    }
                    catch (GuestPanicException gp) { errors[w] = gp.Failure; }
                });
                // Each chunk stops at its first panic. Report the lowest input index.
                foreach (Failure error in errors) if (error != null) return PauseErr(error);
            }
            return SetVal(f, new Val { Kind = ValKind.List, PKind = (byte)(typeof(T) == typeof(long) ? 1 : 2), Obj = output, TagInt = len });
        }

        private int ExecParMap(Frame f, Val listVal, Val cb, Span at)
        {
            if (!_bounded && _maxDepth > 260 && f.Depth + 1 < 256)
            {
                FuncInfo pfi = ResolveClosureFunc(this, cb);
                Val c = ColOps.Contents(listVal);
                int len = c.ListLen();
                if (len == 0) return SetVal(f, Val.MakeList(new List<Val>(0)));
                if (c.PKind == 1 && pfi.MapI64 != null)
                    return MapPrimitive<long>(f, (long[])c.Obj, len, pfi.MapI64.Invoke);
                if (c.PKind == 2 && pfi.MapF64 != null)
                    return MapPrimitive<double>(f, (double[])c.Obj, len, pfi.MapF64.Invoke);
                Val[] caps = cb.ClosureCaps();
                int nextDepth = f.Depth + 1;
                if (len >= 16 && Environment.ProcessorCount > 1)
                {
                    Val[] results = new Val[len];
                    Failure[] errs = new Failure[len];
                    int hasErr = 0;
                    int workers = Math.Min(Environment.ProcessorCount, (len + 7) / 8);
                    int chunk = (len + workers - 1) / workers;
                    long[] ia = c.PKind == 1 ? (long[])c.Obj : null;
                    double[] da = c.PKind == 2 ? (double[])c.Obj : null;
                    List<Val> items = c.PKind == 0 ? (List<Val>)c.Obj : null;
                    Parallel.For(0, workers, w =>
                    {
                        int lo = w * chunk;
                        int hi = Math.Min(len, lo + chunk);
                        if (lo >= hi) return;
                        Rt wrt = new Rt(this);
                        Val[] callArgs = new Val[caps.Length + 1];
                        if (caps.Length > 0) Array.Copy(caps, 0, callArgs, 0, caps.Length);
                        for (int pi = lo; pi < hi; pi++)
                        {
                            callArgs[caps.Length] = ia != null ? Val.MakeInt(ia[pi])
                                : (da != null ? ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(da[pi])) : items[pi]);
                            if (pfi.Fast != null)
                            {
                                try { results[pi] = pfi.Fast(wrt, nextDepth, callArgs); }
                                catch (GuestPanicException gp) { errs[pi] = gp.Failure; Volatile.Write(ref hasErr, 1); break; }
                            }
                            else
                            {
                                Failure perr;
                                Val rv = wrt.ApplyPure(f.Depth, at, cb.S, callArgs, out perr);
                                if (perr != null) { errs[pi] = perr; Volatile.Write(ref hasErr, 1); break; }
                                results[pi] = rv;
                            }
                        }
                    });
                    if (hasErr != 0)
                    {
                        for (int ei = 0; ei < len; ei++)
                            if (errs[ei] != null) return PauseErr(errs[ei]);
                    }
                    return SetVal(f, Val.MakeList(new List<Val>(results)));
                }
                if (pfi.Fast != null)
                {
                    Val[] callArgs = new Val[caps.Length + 1];
                    if (caps.Length > 0) Array.Copy(caps, 0, callArgs, 0, caps.Length);
                    List<Val> mapped = new List<Val>(len);
                    try
                    {
                        if (c.PKind == 1)
                        {
                            long[] ia = (long[])c.Obj;
                            for (int pi = 0; pi < len; pi++)
                            {
                                callArgs[caps.Length] = Val.MakeInt(ia[pi]);
                                mapped.Add(pfi.Fast(this, nextDepth, callArgs));
                            }
                        }
                        else if (c.PKind == 2)
                        {
                            double[] da = (double[])c.Obj;
                            for (int pi = 0; pi < len; pi++)
                            {
                                callArgs[caps.Length] = ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(da[pi]));
                                mapped.Add(pfi.Fast(this, nextDepth, callArgs));
                            }
                        }
                        else
                        {
                            List<Val> items = (List<Val>)c.Obj;
                            for (int pi = 0; pi < len; pi++)
                            {
                                callArgs[caps.Length] = items[pi];
                                mapped.Add(pfi.Fast(this, nextDepth, callArgs));
                            }
                        }
                    }
                    catch (GuestPanicException gp)
                    {
                        return PauseErr(gp.Failure);
                    }
                    return SetVal(f, Val.MakeList(mapped));
                }
            }
            return StartIter(f, listVal, cb, true);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private int ExecParReduce(Frame f, Val listVal, Val cb, Span at)
        {
            List<Val> items = listVal.SnapshotBoxedList();
            if (items.Count == 0) return SetVal(f, Val.NoneVal);
            if (!_bounded && _maxDepth > 260 && f.Depth + 1 < 256 && items.Count >= 16)
            {
                FuncInfo rfi = ResolveClosureFunc(this, cb);
                Failure rerr;
                Val rres = ExecParReduceTree(this, cb, rfi, cb.ClosureCaps(), items, 0, items.Count, f.Depth + 1, at, out rerr);
                if (rerr != null) return PauseErr(rerr);
                return SetVal(f, Val.Some(rres));
            }
            ReduceState rs = new ReduceState { Items = items, Callback = cb };
            return ReduceStep(f, rs, 0, items.Count);
        }

        private void Resume(Frame f, Continuation after, bool ok, Val val, Failure err)
        {
            switch (after.Kind)
            {
                case ContKind.Store:
                    _ctrl = ok ? CtrlKind.AcceptOk : CtrlKind.AcceptErr;
                    _ctrlVal = val; _ctrlErr = err;
                    return;
                case ContKind.Init:
                    _constActive.Remove(after.Name);
                    if (ok)
                    {
                        _constCache[after.Name] = val;
                        int cid;
                        if (_constSlots != null && _constIdByName.TryGetValue(after.Name, out cid))
                            _constSlots[cid] = val;
                    }
                    _ctrl = ok ? CtrlKind.AcceptOk : CtrlKind.AcceptErr;
                    _ctrlVal = val; _ctrlErr = err;
                    return;
                case ContKind.Discard:
                    if (ok) { _ctrl = CtrlKind.AcceptOk; _ctrlVal = Val.Unit; }
                    else { _ctrl = CtrlKind.AcceptErr; _ctrlErr = err; }
                    return;
                case ContKind.Unwind:
                    Failure combined = after.Primary;
                    if (!ok)
                    {
                        List<SuppressedItem> sups = new List<SuppressedItem>(combined.Suppressed);
                        sups.Add(new SuppressedItem(err.Primary, err.At));
                        sups.AddRange(err.Suppressed);
                        combined = new Failure(combined.Primary, sups, combined.At);
                    }
                    Unwind(f, combined);
                    return;
                case ContKind.Unlock:
                    MutexObj m = (MutexObj)after.Guard.Obj;
                    m.Locked = false;
                    if (!ok) m.Poisoned = true;
                    _ctrl = ok ? CtrlKind.AcceptOk : CtrlKind.AcceptErr;
                    _ctrlVal = val; _ctrlErr = err;
                    return;
                case ContKind.ScopeExit:
                    {
                        DrainState d = new DrainState { Ok = ok, Value = val, Error = err };
                        bool rOk; Val rVal; Failure rErr;
                        if (_sched.DrainScope(d, out rOk, out rVal, out rErr))
                        {
                            _ctrl = rOk ? CtrlKind.AcceptOk : CtrlKind.AcceptErr;
                            _ctrlVal = rVal; _ctrlErr = rErr;
                        }
                        else _ctrl = CtrlKind.Parked;
                        return;
                    }
                case ContKind.NextItem:
                    if (!ok) { _ctrl = CtrlKind.AcceptErr; _ctrlErr = err; return; }
                    {
                        IterationState it = after.Iter;
                        int curVer = it.Recv.Kind == ValKind.Mutable ? ((MutCol)it.Recv.Obj).Version : 0;
                        if (curVer != it.Version) { _ctrl = CtrlKind.AcceptErr; _ctrlErr = Failure.Simple(f.At, "collection modified during iteration"); return; }
                        if (it.Mapped != null) it.Mapped.Add(val);
                        it.Index++;
                        if (AdvanceIter(f, it) == 0)
                        {
                            _ctrl = CtrlKind.AcceptOk;
                            _ctrlVal = f.GetSlot(f.Dst);
                        }
                        return;
                    }
                case ContKind.ReduceResume:
                    if (!ok) { _ctrl = CtrlKind.AcceptErr; _ctrlErr = err; return; }
                    if (ReduceDeliver(f, after.Reduce, val) == 0)
                    {
                        _ctrl = CtrlKind.AcceptOk;
                        _ctrlVal = f.GetSlot(f.Dst);
                    }
                    return;
            }
        }

        private void Unwind(Frame f, Failure failure)
        {
            if (f.Guards == null || f.Guards.Count == 0)
            {
                _ctrl = CtrlKind.ExitErr;
                _ctrlErr = failure;
                return;
            }
            GuardEntry g = f.Guards[f.Guards.Count - 1];
            f.Guards.RemoveAt(f.Guards.Count - 1);
            if (g.Kind == GuardKind.Handler)
            {
                f.Block = g.HandlerBlock;
                f.Pc = 0;
                int slot = f.Code.Step != null ? 0 : 0;
                // Handler block always expects its single Failure parameter in slot 0 or declared slot.
                // We resolve handler param slot via a tiny convention: Pass via _handlerSlot or frame slot!
                // Wait: clr_emit emits RecoverEnter handler entry expecting Failure in the block's param slot.
                // Handled directly by SetHandlerParam helper registered by clr_emit.
                Val fv = Val.MakeFailure(failure);
                int hSlot = GetHandlerSlot(f.Code.Name, g.HandlerBlock);
                f.SetSlot(hSlot, fv);
                _ctrl = CtrlKind.None;
                return;
            }
            Continuation cont = new Continuation { Kind = ContKind.Unwind, Primary = failure };
            PauseClosure(g.Cleanup, Val.EmptyVals, failure.At, f.Depth, cont);
        }

        private readonly Dictionary<string, int> _handlerSlots = new Dictionary<string, int>();
        public void AddHandlerSlot(int blockIdx, int slot) { _handlerSlots[_curFunc.Name + ":" + blockIdx] = slot; }
        private int GetHandlerSlot(string fnName, int blockIdx)
        {
            int s;
            if (_handlerSlots.TryGetValue(fnName + ":" + blockIdx, out s)) return s;
            throw new InvalidOperationException("missing handler slot for " + fnName + ":" + blockIdx);
        }

        [MethodImpl(MethodImplOptions.AggressiveOptimization)]
        private bool Drive(Stack<Frame> stack, out bool exitOk, out Val exitVal, out Failure exitErr)
        {
            while (true)
            {
                if (_fatal != null) { exitOk = false; exitVal = null; exitErr = _fatal; return true; }
                if (_ctrl == CtrlKind.None)
                {
                    Frame f = stack.Peek();
                    int paused;
                    try
                    {
                        paused = f.Code.Step(f, this);
                    }
                    catch (GuestPanicException gp)
                    {
                        Unwind(f, gp.Failure);
                        continue;
                    }
                    if (paused != 0 && _ctrl == CtrlKind.Parked)
                    {
                        _ctrl = CtrlKind.None;
                        exitOk = false; exitVal = null; exitErr = null;
                        return false;
                    }
                    if (paused == 0 && _ctrl == CtrlKind.None) continue;
                    continue;
                }
                if (_ctrl == CtrlKind.Invoke)
                {
                    string fn = _ctrlFn; Val[] args = _ctrlArgs; Span at = _ctrlAt; int depth = _ctrlDepth; Continuation after = _ctrlAfter;
                    _ctrl = CtrlKind.None;
                    if (depth > _maxDepth)
                    {
                        if (_bounded) { _fatal = Failure.Simple(at, "constant evaluation call depth budget exceeded"); exitOk = false; exitVal = null; exitErr = _fatal; return true; }
                        Failure ov = Failure.Simple(at, "stack overflow");
                        if (stack.Count == 0) { exitOk = false; exitVal = null; exitErr = ov; return true; }
                        Resume(stack.Peek(), after, false, null, ov);
                        continue;
                    }
                    FuncInfo code;
                    if (!_funcs.TryGetValue(fn, out code))
                    {
                        _fatal = Failure.Simple(at, "unknown function " + fn);
                        exitOk = false; exitVal = null; exitErr = _fatal; return true;
                    }
                    if (args.Length != code.ParamCount)
                    {
                        _fatal = Failure.Simple(at, "wrong number of arguments for " + fn);
                        exitOk = false; exitVal = null; exitErr = _fatal; return true;
                    }
                    if (!_bounded && _maxDepth > 260 && depth < 256 && code.Fast != null)
                    {
                        try
                        {
                            Val fastVal = code.Fast(this, depth, args);
                            if (stack.Count == 0) { exitOk = true; exitVal = fastVal; exitErr = null; return true; }
                            Resume(stack.Peek(), after, true, fastVal, null);
                        }
                        catch (GuestPanicException gp)
                        {
                            if (stack.Count == 0) { exitOk = false; exitVal = null; exitErr = gp.Failure; return true; }
                            Resume(stack.Peek(), after, false, null, gp.Failure);
                        }
                        continue;
                    }
                    Frame nf = RentFrame(code, depth, after, at);
                    for (int i = 0; i < code.EntryParamSlots.Count; i++) nf.SetSlot(code.EntryParamSlots[i], args[i]);
                    stack.Push(nf);
                    continue;
                }
                if (_ctrl == CtrlKind.AcceptOk)
                {
                    Val v = _ctrlVal; _ctrl = CtrlKind.None;
                    if (stack.Count == 0) { exitOk = true; exitVal = v; exitErr = null; return true; }
                    stack.Peek().SetSlot(stack.Peek().Dst, v);
                    continue;
                }
                if (_ctrl == CtrlKind.AcceptErr)
                {
                    Failure e = _ctrlErr; _ctrl = CtrlKind.None;
                    if (stack.Count == 0) { exitOk = false; exitVal = null; exitErr = e; return true; }
                    Unwind(stack.Peek(), e);
                    continue;
                }
                if (_ctrl == CtrlKind.ExitOk || _ctrl == CtrlKind.ExitErr)
                {
                    bool ok = _ctrl == CtrlKind.ExitOk;
                    Val v = _ctrlVal; Failure e = _ctrlErr;
                    _ctrl = CtrlKind.None;
                    Frame popped = stack.Pop();
                    Continuation poppedAfter = popped.After;
                    ReturnFrame(popped);
                    if (stack.Count == 0) { exitOk = ok; exitVal = v; exitErr = e; return true; }
                    Resume(stack.Peek(), poppedAfter, ok, v, e);
                    continue;
                }
                if (_ctrl == CtrlKind.Parked)
                {
                    _ctrl = CtrlKind.None;
                    exitOk = false; exitVal = null; exitErr = null;
                    return false;
                }
            }
        }
    }
}
