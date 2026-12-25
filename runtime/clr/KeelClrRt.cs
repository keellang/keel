// Keel CLR Managed Runtime Shim (ABI v1)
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
    public delegate void InitFn(Rt rt);
    public delegate int StepFn(Frame f, Rt rt);
    public delegate Val FastFn(Rt rt, int depth, Val[] args);
    public delegate Val Fast0_VFn(Rt rt, int depth);
    public delegate Val FastV_VFn(Rt rt, int depth, Val a0);
    public delegate long FastII_IFn(Rt rt, int depth, long a0, long a1);
    public delegate long MapI64Fn(Rt rt, int depth, long value);
    public delegate double MapF64Fn(Rt rt, int depth, double value);

    public struct Span
    {
        public string Source;
        public int Start;
        public int Stop;
        public int Line;
        public int Col;

        public Span(string source, int start, int stop, int line, int col)
        {
            Source = source ?? "";
            Start = start;
            Stop = stop;
            Line = line;
            Col = col;
        }

        public static Span None = new Span("", 0, 0, 0, 0);
    }

    public sealed class SuppressedItem
    {
        public string Message;
        public Span At;

        public SuppressedItem(string message, Span at)
        {
            Message = message;
            At = at;
        }
    }

    public sealed class Failure
    {
        public string Primary;
        public List<SuppressedItem> Suppressed;
        public Span At;

        public Failure(string primary, List<SuppressedItem> suppressed, Span at)
        {
            Primary = primary;
            Suppressed = suppressed ?? new List<SuppressedItem>();
            At = at;
        }

        public static Failure Simple(Span at, string msg)
        {
            return new Failure(msg, new List<SuppressedItem>(), at);
        }
    }

    public sealed class Box<T>
    {
        public T Value;
        public Box(T value) { Value = value; }
    }

    public struct TableNode
    {
        public long Hash;
        public long KeyI64;
        public long ItemI64;
        public Val Key;
        public Val Item;
        public int BucketNext;
        public int OrderPrev;
        public int OrderNext;

        [MethodImpl((MethodImplOptions)256)]
        public Val KeyVal() { return Key ?? Val.MakeInt(KeyI64); }
        [MethodImpl((MethodImplOptions)256)]
        public Val ItemVal() { return Item ?? Val.MakeInt(ItemI64); }
        [MethodImpl((MethodImplOptions)256)]
        public Val SomeItemVal() { return Item == null ? Val.SomeI64(ItemI64) : Val.Some(Item); }
    }

    public sealed class Table
    {
        public int[] Buckets;
        public TableNode[] Nodes;
        public int Count;
        public int HighWater;
        public int FreeHead;
        public int OrderHead;
        public int OrderTail;
        private bool _shared;

        [MethodImpl((MethodImplOptions)256)]
        public Table()
        {
            FreeHead = -1;
            OrderHead = -1;
            OrderTail = -1;
        }

        private Table(Table source)
        {
            Buckets = source.Buckets;
            Nodes = source.Nodes;
            Count = source.Count;
            HighWater = source.HighWater;
            FreeHead = source.FreeHead;
            OrderHead = source.OrderHead;
            OrderTail = source.OrderTail;
            _shared = true;
        }

        [MethodImpl((MethodImplOptions)256)]
        public int FirstInBucket(long h)
        {
            int[] b = Buckets;
            return b == null ? -1 : b[(int)h & (b.Length - 1)];
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void InitStorage()
        {
            int[] b = new int[8];
            Array.Fill(b, -1);
            Buckets = b;
            Nodes = new TableNode[8];
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void Rehash(int newCap)
        {
            int[] nb = new int[newCap];
            Array.Fill(nb, -1);
            int mask = newCap - 1;
            TableNode[] nodes = Nodes;
            for (int cur = OrderHead; cur >= 0; cur = nodes[cur].OrderNext)
            {
                int idx = (int)nodes[cur].Hash & mask;
                nodes[cur].BucketNext = nb[idx];
                nb[idx] = cur;
            }
            Buckets = nb;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void GrowNodes()
        {
            Array.Resize(ref Nodes, Nodes.Length * 2);
        }

        [MethodImpl((MethodImplOptions)256)]
        private void AddRaw(long h, long keyI64, Val keyObj, long itemI64, Val itemObj)
        {
            if (_shared) Detach();
            int[] b = Buckets;
            if (b == null)
            {
                InitStorage();
                b = Buckets;
            }
            else if (Count >= b.Length)
            {
                Rehash(b.Length * 2);
                b = Buckets;
            }
            int slot;
            if (FreeHead >= 0)
            {
                slot = FreeHead;
                FreeHead = Nodes[slot].BucketNext;
            }
            else
            {
                if (HighWater == Nodes.Length) GrowNodes();
                slot = HighWater++;
            }
            int bIdx = (int)h & (b.Length - 1);
            ref TableNode n = ref Nodes[slot];
            n.Hash = h;
            n.KeyI64 = keyI64;
            n.Key = keyObj;
            n.ItemI64 = itemI64;
            n.Item = itemObj;
            n.BucketNext = b[bIdx];
            b[bIdx] = slot;
            int tail = OrderTail;
            n.OrderPrev = tail;
            n.OrderNext = -1;
            if (tail < 0) OrderHead = slot;
            else Nodes[tail].OrderNext = slot;
            OrderTail = slot;
            Count++;
        }

        [MethodImpl((MethodImplOptions)256)]
        public void Add(long h, Val key, Val item)
        {
            bool kInt = key.Kind == ValKind.Int;
            bool vInt = item.Kind == ValKind.Int;
            AddRaw(h, kInt ? key.I : 0L, kInt ? null : key, vInt ? item.I : 0L, vInt ? null : item);
        }

        [MethodImpl((MethodImplOptions)256)]
        public void AddI64Val(long h, long key, Val item)
        {
            bool vInt = item.Kind == ValKind.Int;
            AddRaw(h, key, null, vInt ? item.I : 0L, vInt ? null : item);
        }

        [MethodImpl((MethodImplOptions)256)]
        public void AddI64I64(long h, long key, long item)
        {
            AddRaw(h, key, null, item, null);
        }

        [MethodImpl((MethodImplOptions)256)]
        public void RemoveAt(int slot)
        {
            if (_shared) Detach();
            int[] b = Buckets;
            TableNode[] nodes = Nodes;
            int bIdx = (int)nodes[slot].Hash & (b.Length - 1);
            int prev = -1;
            int cur = b[bIdx];
            while (cur >= 0)
            {
                if (cur == slot)
                {
                    if (prev < 0) b[bIdx] = nodes[cur].BucketNext;
                    else nodes[prev].BucketNext = nodes[cur].BucketNext;
                    break;
                }
                prev = cur;
                cur = nodes[cur].BucketNext;
            }
            int op = nodes[slot].OrderPrev;
            int on = nodes[slot].OrderNext;
            if (op < 0) OrderHead = on; else nodes[op].OrderNext = on;
            if (on < 0) OrderTail = op; else nodes[on].OrderPrev = op;
            nodes[slot].Key = null;
            nodes[slot].Item = null;
            nodes[slot].BucketNext = FreeHead;
            FreeHead = slot;
            Count--;
        }

        public Table Clone()
        {
            _shared = true;
            return new Table(this);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void Detach()
        {
            if (Count == 0 || Buckets == null)
            {
                Buckets = null;
                Nodes = null;
                HighWater = 0;
                FreeHead = -1;
                OrderHead = -1;
                OrderTail = -1;
                _shared = false;
                return;
            }
            Buckets = (int[])Buckets.Clone();
            TableNode[] copyNodes = new TableNode[Nodes.Length];
            Array.Copy(Nodes, 0, copyNodes, 0, HighWater);
            Nodes = copyNodes;
            _shared = false;
        }

        [MethodImpl((MethodImplOptions)256)]
        internal void ReplaceAt(int slot, Val item)
        {
            if (_shared) Detach();
            ref TableNode n = ref Nodes[slot];
            if (item.Kind == ValKind.Int)
            {
                n.ItemI64 = item.I;
                n.Item = null;
            }
            else
            {
                n.Item = item;
                n.ItemI64 = 0L;
            }
        }

        [MethodImpl((MethodImplOptions)256)]
        internal void ReplaceAtI64(int slot, long item)
        {
            if (_shared) Detach();
            ref TableNode n = ref Nodes[slot];
            n.ItemI64 = item;
            n.Item = null;
        }
    }

    public readonly struct SimdI64x2
    {
        public readonly Vector128<long> V;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdI64x2(Vector128<long> v) { V = v; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdI64x2(long lo, long hi) { V = Vector128.Create(lo, hi); }
        public long Lo { [MethodImpl(MethodImplOptions.AggressiveInlining)] get { return V.GetElement(0); } }
        public long Hi { [MethodImpl(MethodImplOptions.AggressiveInlining)] get { return V.GetElement(1); } }
    }

    public readonly struct SimdF64x2
    {
        public readonly Vector128<double> V;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdF64x2(Vector128<double> v) { V = v; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdF64x2(double lo, double hi) { V = Vector128.Create(lo, hi); }
        public double Lo { [MethodImpl(MethodImplOptions.AggressiveInlining)] get { return V.GetElement(0); } }
        public double Hi { [MethodImpl(MethodImplOptions.AggressiveInlining)] get { return V.GetElement(1); } }
    }

    public readonly struct SimdU8x16
    {
        public readonly Vector128<byte> V;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdU8x16(Vector128<byte> v) { V = v; }
    }

    public readonly struct SimdI32x4
    {
        public readonly Vector128<int> V;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public SimdI32x4(Vector128<int> v) { V = v; }
    }

    public struct UnboxGuardSlot
    {
        public int Kind; // >0: 1-based handlerOrd; 0: Val closure in Val0; -1: 0-cap Fid; -2: 1-cap (Fid, Val0)
        public int Fid;
        public Val Val0;
    }

    public struct UnboxGuard
    {
        public int Count;
        public UnboxGuardSlot S0;
        public UnboxGuardSlot S1;
        public UnboxGuardSlot S2;
        public UnboxGuardSlot S3;
        public UnboxGuardSlot[] Overflow;
    }

    public sealed class FastListI64
    {
        public long[] Arr;
        public int Len;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public FastListI64()
        {
            Arr = new long[8];
            Len = 0;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private long[] Grow(long[] ia, int n)
        {
            long[] next = new long[ia.Length == 0 ? 8 : ia.Length * 2];
            if (n > 0) Array.Copy(ia, 0, next, 0, n);
            Arr = next;
            return next;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Push(long v)
        {
            long[] ia = Arr;
            int n = Len;
            if ((uint)n >= (uint)ia.Length) ia = Grow(ia, n);
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(ia), (nint)(uint)n) = v;
            Len = n + 1;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public long Get(Rt rt, long idx, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)Len) Rt.ThrowOobPub(rt, spanId);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)idx);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void Set(Rt rt, long idx, long val, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)Len) Rt.ThrowOobPub(rt, spanId);
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)idx) = val;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public long GetUnchecked(long idx)
        {
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)idx);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetUnchecked(long idx, long val)
        {
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)idx) = val;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public Val GetOpt(long idx)
        {
            if ((ulong)idx >= (ulong)(uint)Len) return Val.NoneVal;
            return Val.SomeI64(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)idx));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PopDiscard()
        {
            if (Len != 0) Len--;
        }

        public Val Pop()
        {
            int n = Len;
            if (n == 0) return Val.NoneVal;
            n--;
            Len = n;
            return Val.SomeI64(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Arr), (nint)(uint)n));
        }

        public Val Snapshot()
        {
            int n = Len;
            long[] cp = new long[n];
            if (n > 0) Array.Copy(Arr, 0, cp, 0, n);
            return new Val { Kind = ValKind.List, PKind = 1, Obj = cp, TagInt = n };
        }
    }

    public sealed class ClassData
    {
        public string[] Names;
        public Val[] Arr;
        public long[] PrimBits;
        public byte[] PrimKinds;
    }

    public sealed class ByteBuf
    {
        [ThreadStatic]
        private static byte[] _tlsScratch;

        public byte[] Data;
        public int Len;
        public bool Frozen;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public ByteBuf(int cap)
        {
            byte[] s = _tlsScratch;
            if (s != null && s.Length >= cap)
            {
                _tlsScratch = null;
                Data = s;
            }
            else
            {
                Data = GC.AllocateUninitializedArray<byte>(cap > 4096 ? cap : 4096);
            }
            Len = 0;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        public static void ThrowFrozen()
        {
            throw new InvalidOperationException("frozen builder");
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private byte[] Grow(int minCap)
        {
            if (Frozen) ThrowFrozen();
            int next = Data.Length * 2;
            if (next < minCap) next = minCap;
            byte[] nd = GC.AllocateUninitializedArray<byte>(next);
            if (Len > 0) Buffer.BlockCopy(Data, 0, nd, 0, Len);
            Data = nd;
            return nd;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushByte(byte b)
        {
            byte[] d = Data;
            int pos = Len;
            if ((uint)pos >= (uint)d.Length) d = Grow(pos + 1);
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(d), (nint)(uint)pos) = b;
            Len = pos + 1;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushBytes8(byte b0, byte b1, byte b2, byte b3, byte b4, byte b5, byte b6, byte b7)
        {
            byte[] d = Data;
            int pos = Len;
            if ((uint)(pos + 8) > (uint)d.Length) d = Grow(pos + 8);
            ref byte r = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(d), (nint)(uint)pos);
            r = b0;
            Unsafe.Add(ref r, 1) = b1;
            Unsafe.Add(ref r, 2) = b2;
            Unsafe.Add(ref r, 3) = b3;
            Unsafe.Add(ref r, 4) = b4;
            Unsafe.Add(ref r, 5) = b5;
            Unsafe.Add(ref r, 6) = b6;
            Unsafe.Add(ref r, 7) = b7;
            Len = pos + 8;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushU64LE(long v)
        {
            byte[] d = Data;
            int pos = Len;
            if ((uint)(pos + 8) > (uint)d.Length) d = Grow(pos + 8);
            long le = BitConverter.IsLittleEndian ? v : BinaryPrimitives.ReverseEndianness(v);
            Unsafe.WriteUnaligned(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(d), (nint)(uint)pos), le);
            Len = pos + 8;
        }

        public void PushString(string s)
        {
            int slen = s.Length;
            if (slen == 0) { if (Frozen) ThrowFrozen(); return; }
            int pos = Len;
            if (pos + slen > Data.Length) Grow(pos + slen);
            byte[] dst = Data;
            for (int i = 0; i < slen; i++)
            {
                char c = s[i];
                if (c >= 0x80)
                {
                    Len = pos + i;
                    PushStringUtf8Tail(s, i);
                    return;
                }
                dst[pos + i] = (byte)c;
            }
            Len = pos + slen;
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void PushStringUtf8Tail(string s, int startChar)
        {
            ReadOnlySpan<char> tail = s.AsSpan(startChar);
            int need = ScalarOps.StrictUtf8.GetByteCount(tail);
            if (Len + need > Data.Length) Grow(Len + need);
            Len += ScalarOps.StrictUtf8.GetBytes(tail, Data.AsSpan(Len));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushI64(long v)
        {
            if (Len + 24 > Data.Length) Grow(Len + 24);
            int written;
            Utf8Formatter.TryFormat(v, Data.AsSpan(Len), out written);
            Len += written;
        }

        public void PushBytes(byte[] src)
        {
            int n = src.Length;
            if (n == 0) { if (Frozen) ThrowFrozen(); return; }
            if (Len + n > Data.Length) Grow(Len + n);
            Buffer.BlockCopy(src, 0, Data, Len, n);
            Len += n;
        }

        public byte[] Freeze()
        {
            if (Frozen) ThrowFrozen();
            byte[] d = Data;
            int n = Len;
            Frozen = true;
            Data = Val.EmptyBytes;
            Len = 0;
            if (n == 0)
            {
                if (d.Length <= 524288 && (_tlsScratch == null || d.Length > _tlsScratch.Length)) _tlsScratch = d;
                return Val.EmptyBytes;
            }
            if (d.Length <= 524288 && (_tlsScratch == null || d.Length > _tlsScratch.Length))
            {
                byte[] copy = GC.AllocateUninitializedArray<byte>(n);
                Buffer.BlockCopy(d, 0, copy, 0, n);
                _tlsScratch = d;
                return copy;
            }
            if (n == d.Length) return d;
            byte[] res = GC.AllocateUninitializedArray<byte>(n);
            Buffer.BlockCopy(d, 0, res, 0, n);
            return res;
        }

        public byte[] ToArrayCopy()
        {
            if (Frozen) ThrowFrozen();
            if (Len == 0) return Val.EmptyBytes;
            byte[] res = GC.AllocateUninitializedArray<byte>(Len);
            Buffer.BlockCopy(Data, 0, res, 0, Len);
            return res;
        }
    }

    public sealed class MutCol
    {
        public Val Content;
        public int Version;
        public MutCol(Val content) { Content = content; Version = 0; }
    }

    public sealed class MutexObj
    {
        public Val Contents;
        public Val CachedGuard;
        public bool Locked;
        public bool Poisoned;
        public MutexObj(Val contents) { Contents = contents; }
    }

    public sealed class ChannelObj
    {
        public Queue<Val> Messages = new Queue<Val>();
        public Queue<int> Readers = new Queue<int>();
        public bool Closed;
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

    public enum ValKind : byte
    {
        Unit, Bool, Int, Float, NaN, Rune, String, Bytes, Range, Simd, Failure,
        Tuple, Variant, Record, Class, List, Set, Map, Mutable, Builder,
        ByteBuilder, Slice, Cell, Closure, Evidence, Atomic, Mutex, Guard,
        Channel, Task, Scope, HashState
    }

    public sealed class RecordData
    {
        public string[] Names;
        public Val[] Arr;
        public RecordData(string[] names, Val[] arr) { Names = names; Arr = arr; }
    }

    public sealed class ClosureData
    {
        public FuncInfo FastInfo;
        public Val[] Caps;
        public ClosureData(FuncInfo fi, Val[] caps) { FastInfo = fi; Caps = caps; }
    }

    public sealed class VariantExt
    {
        public string Owner;
        public Val V2;
        public Val[] Arr;
    }

    public sealed class GuestPanicException : Exception
    {
        public readonly Failure Failure;
        public GuestPanicException(Failure failure) { Failure = failure; }
    }

    public sealed class Val
    {
        // Compact Wave 3 64-byte cache-line layout on x64 CLR (16B header + 32B refs + 8B Int64 + 8B tags):
        // - Variant & Tuple inline PKind:
        //   0 = >=4-arg Variant (VariantExt in Obj) or 0/>=4-arg Tuple (Val[] in Obj)
        //   1 = 1 boxed Val in V0 (Variant: S=tag, Obj=owner)
        //   2 = 1 unboxed Int64 in I (Variant: S=tag, Obj=owner)
        //   3 = 1 unboxed Float64 IEEE-754 bits in I (Variant: S=tag, Obj=owner)
        //   4 = 2 boxed Vals in (V0, V1) (Variant: S=tag, Obj=owner)
        //   5 = 2 unboxed Int64s in (I, (long)TagInt)
        //   6 = (Val V0, Val V1, Int64 I) (e.g. Tree.Node(l, r, tag); Variant: S=tag, Obj=owner)
        //   7 = 3 boxed Vals: Tuple (V0, V1, (Val)Obj) or Variant (V0, V1, VariantExt{Owner,V2} in Obj)
        //   8 = 2 unboxed Int64s in (I, V0.I) when second lane overflows Int32
        //   9 = 0-arg Variant (S=tag, Obj=owner)
        // - Float/NaN: IEEE-754 bits in I; List PKind: 0=List<Val>, 1=long[], 2=double[] in Obj (TagInt=len)
        public string S;
        public object Obj;
        public Val V0;
        public Val V1;
        public long I;
        public int TagInt;
        public ValKind Kind;
        public byte PKind;
        public bool B;

        [MethodImpl((MethodImplOptions)256)]
        public double FloatVal() { return BitConverter.Int64BitsToDouble(I); }
        [MethodImpl((MethodImplOptions)256)]
        public long RangeHi() { return PKind == 0 ? (long)TagInt : ((Box<long>)Obj).Value; }
        [MethodImpl((MethodImplOptions)256)]
        public long SimdHi() { return PKind == 0 ? 0L : ((Box<long>)Obj).Value; }
        [MethodImpl((MethodImplOptions)256)]
        public byte[] RawBytes() { return (byte[])Obj; }
        [MethodImpl((MethodImplOptions)256)]
        public string[] RecordNames() { return ((RecordData)Obj).Names; }
        [MethodImpl((MethodImplOptions)256)]
        public Val[] RecordVals() { return ((RecordData)Obj).Arr; }
        [MethodImpl((MethodImplOptions)256)]
        public Val[] ClosureCaps() { return ((ClosureData)Obj).Caps; }
        [MethodImpl((MethodImplOptions)256)]
        public Val[] EvidenceDeps() { return (Val[])Obj; }
        [MethodImpl((MethodImplOptions)256)]
        public ClassData ClassInfo() { return (ClassData)Obj; }
        [MethodImpl((MethodImplOptions)256)]
        public string VarOwner() { return (PKind == 0 || PKind == 7) ? ((VariantExt)Obj).Owner : (string)Obj; }

        [MethodImpl((MethodImplOptions)256)]
        public int ArityCount()
        {
            switch (PKind)
            {
                case 0: return Kind == ValKind.Variant ? ((VariantExt)Obj).Arr.Length : ((Val[])Obj).Length;
                case 1:
                case 2:
                case 3: return 1;
                case 4:
                case 5:
                case 8: return 2;
                case 6:
                case 7: return 3;
                default: return 0;
            }
        }

        [MethodImpl((MethodImplOptions)256)]
        public Val PayloadVal(int idx)
        {
            switch (PKind)
            {
                case 0: return Kind == ValKind.Variant ? ((VariantExt)Obj).Arr[idx] : ((Val[])Obj)[idx];
                case 1: return V0;
                case 2: return MakeInt(I);
                case 3: return ScalarOps.FloatFromBits(I);
                case 4: return idx == 0 ? V0 : V1;
                case 5: return MakeInt(idx == 0 ? I : (long)TagInt);
                case 6: return idx == 0 ? V0 : (idx == 1 ? V1 : MakeInt(I));
                case 7: return idx == 0 ? V0 : (idx == 1 ? V1 : (Kind == ValKind.Variant ? ((VariantExt)Obj).V2 : (Val)Obj));
                case 8: return idx == 0 ? MakeInt(I) : V0;
                default: return EmptyVals[idx];
            }
        }

        [MethodImpl((MethodImplOptions)256)]
        public long PayloadI64(int idx)
        {
            if (idx == 0 && (PKind == 2 || PKind == 5 || PKind == 8)) return I;
            if (idx == 1 && PKind == 5) return (long)TagInt;
            if (idx == 1 && PKind == 8) return V0.I;
            if (idx == 2 && PKind == 6) return I;
            return PayloadVal(idx).I;
        }

        [MethodImpl((MethodImplOptions)256)]
        public double PayloadF64(int idx)
        {
            if (idx == 0 && PKind == 3) return BitConverter.Int64BitsToDouble(I);
            return BitConverter.Int64BitsToDouble(PayloadVal(idx).I);
        }

        public Val[] EnsureArr()
        {
            switch (PKind)
            {
                case 0: return Kind == ValKind.Variant ? ((VariantExt)Obj).Arr : (Val[])Obj;
                case 1: return new Val[] { V0 };
                case 2: return new Val[] { MakeInt(I) };
                case 3: return new Val[] { ScalarOps.FloatFromBits(I) };
                case 4: return new Val[] { V0, V1 };
                case 5: return new Val[] { MakeInt(I), MakeInt((long)TagInt) };
                case 6: return new Val[] { V0, V1, MakeInt(I) };
                case 7: return new Val[] { V0, V1, Kind == ValKind.Variant ? ((VariantExt)Obj).V2 : (Val)Obj };
                case 8: return new Val[] { MakeInt(I), V0 };
                default: return EmptyVals;
            }
        }

        [MethodImpl((MethodImplOptions)256)]
        public Val GetClassField(int idx)
        {
            ClassData cd = (ClassData)Obj;
            byte k = cd.PrimKinds[idx];
            if (k == 0) return cd.Arr[idx];
            if (k == 1) return MakeInt(cd.PrimBits[idx]);
            return ScalarOps.FloatFromBits(cd.PrimBits[idx]);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public long GetClassFieldI64(int idx)
        {
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(((ClassData)Obj).PrimBits), idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public double GetClassFieldF64(int idx)
        {
            return Unsafe.As<long, double>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(((ClassData)Obj).PrimBits), idx));
        }
        [MethodImpl((MethodImplOptions)256)]
        public void SetClassFieldObj(int idx, Val v)
        {
            ClassData cd = (ClassData)Obj;
            if (v.Kind == ValKind.Int)
            {
                cd.PrimBits[idx] = v.I;
                cd.PrimKinds[idx] = 1;
                cd.Arr[idx] = null;
                return;
            }
            if (v.Kind == ValKind.Float || v.Kind == ValKind.NaN)
            {
                cd.PrimBits[idx] = v.I;
                cd.PrimKinds[idx] = 2;
                cd.Arr[idx] = null;
                return;
            }
            cd.PrimKinds[idx] = 0;
            cd.Arr[idx] = v;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetClassFieldI64(int idx, long v)
        {
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(((ClassData)Obj).PrimBits), idx) = v;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void SetClassFieldF64(int idx, double v)
        {
            Unsafe.As<long, double>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(((ClassData)Obj).PrimBits), idx)) = v;
        }

        public static Val MakeListI64(int cap)
        {
            return new Val { Kind = ValKind.List, PKind = 1, Obj = new long[cap > 0 ? cap : 8], TagInt = 0 };
        }
        public static Val MakeListF64(int cap)
        {
            return new Val { Kind = ValKind.List, PKind = 2, Obj = new double[cap > 0 ? cap : 8], TagInt = 0 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public int ListLen()
        {
            return PKind == 0 ? ((List<Val>)Obj).Count : TagInt;
        }
        public List<Val> SnapshotBoxedList()
        {
            byte pk = Volatile.Read(ref PKind);
            object obj = Volatile.Read(ref Obj);
            if (pk == 0) return (List<Val>)obj;
            int n = TagInt;
            List<Val> xs = new List<Val>(n);
            if (pk == 1)
            {
                long[] ia = (long[])obj;
                for (int i = 0; i < n; i++) xs.Add(MakeInt(ia[i]));
            }
            else
            {
                double[] da = (double[])obj;
                for (int i = 0; i < n; i++) xs.Add(ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(da[i])));
            }
            return xs;
        }
        public List<Val> EnsureBoxedList()
        {
            if (PKind == 0) return (List<Val>)Obj;
            List<Val> xs = SnapshotBoxedList();
            Obj = xs;
            PKind = 0;
            return xs;
        }
        [MethodImpl((MethodImplOptions)256)]
        public Val ListGetVal(int idx)
        {
            if (PKind == 0) return ((List<Val>)Obj)[idx];
            if (PKind == 1) return MakeInt(((long[])Obj)[idx]);
            return ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(((double[])Obj)[idx]));
        }
        [MethodImpl((MethodImplOptions)256)]
        public long ListGetI64(int idx)
        {
            return PKind == 1 ? ((long[])Obj)[idx] : ((List<Val>)Obj)[idx].I;
        }
        [MethodImpl((MethodImplOptions)256)]
        public double ListGetF64(int idx)
        {
            if (PKind == 2) return ((double[])Obj)[idx];
            return BitConverter.Int64BitsToDouble(((List<Val>)Obj)[idx].I);
        }
        public void ListPushVal(Val v)
        {
            if (PKind == 1 && v.Kind == ValKind.Int) { ListPushI64(v.I); return; }
            if (PKind == 2 && (v.Kind == ValKind.Float || v.Kind == ValKind.NaN))
            {
                ListPushF64(BitConverter.Int64BitsToDouble(v.I));
                return;
            }
            EnsureBoxedList().Add(v);
        }
        [MethodImpl((MethodImplOptions)256)]
        public void ListPushI64(long v)
        {
            if (PKind == 1)
            {
                long[] ia = (long[])Obj;
                int n = TagInt;
                if (n == ia.Length) ia = GrowListI64(ia, n);
                ia[n] = v;
                TagInt = n + 1;
                return;
            }
            EnsureBoxedList().Add(MakeInt(v));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private long[] GrowListI64(long[] ia, int n)
        {
            long[] next = new long[ia.Length == 0 ? 8 : ia.Length * 2];
            if (n > 0) Array.Copy(ia, 0, next, 0, n);
            Obj = next;
            return next;
        }
        [MethodImpl((MethodImplOptions)256)]
        public void ListPushF64(double v)
        {
            if (PKind == 2)
            {
                double[] da = (double[])Obj;
                int n = TagInt;
                if (n == da.Length) da = GrowListF64(da, n);
                da[n] = v;
                TagInt = n + 1;
                return;
            }
            EnsureBoxedList().Add(ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v)));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private double[] GrowListF64(double[] da, int n)
        {
            double[] next = new double[da.Length == 0 ? 8 : da.Length * 2];
            if (n > 0) Array.Copy(da, 0, next, 0, n);
            Obj = next;
            return next;
        }
        public void ListSetVal(int idx, Val v)
        {
            if (PKind == 1 && v.Kind == ValKind.Int) { ((long[])Obj)[idx] = v.I; return; }
            if (PKind == 2 && (v.Kind == ValKind.Float || v.Kind == ValKind.NaN))
            {
                ((double[])Obj)[idx] = BitConverter.Int64BitsToDouble(v.I);
                return;
            }
            EnsureBoxedList()[idx] = v;
        }
        [MethodImpl((MethodImplOptions)256)]
        public void ListSetI64(int idx, long v)
        {
            if (PKind == 1) { ((long[])Obj)[idx] = v; return; }
            EnsureBoxedList()[idx] = MakeInt(v);
        }
        [MethodImpl((MethodImplOptions)256)]
        public void ListSetF64(int idx, double v)
        {
            if (PKind == 2) { ((double[])Obj)[idx] = v; return; }
            EnsureBoxedList()[idx] = ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v));
        }
        public Val ListPopVal()
        {
            if (PKind == 0)
            {
                List<Val> xs = (List<Val>)Obj;
                if (xs.Count == 0) return null;
                Val last = xs[xs.Count - 1];
                xs.RemoveAt(xs.Count - 1);
                return last;
            }
            if (TagInt == 0) return null;
            TagInt--;
            return PKind == 1 ? MakeInt(((long[])Obj)[TagInt]) : ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(((double[])Obj)[TagInt]));
        }
        public Val ListCopy()
        {
            if (PKind == 1)
            {
                long[] cp = new long[TagInt];
                Array.Copy((long[])Obj, 0, cp, 0, TagInt);
                return new Val { Kind = ValKind.List, PKind = 1, Obj = cp, TagInt = TagInt };
            }
            if (PKind == 2)
            {
                double[] cp = new double[TagInt];
                Array.Copy((double[])Obj, 0, cp, 0, TagInt);
                return new Val { Kind = ValKind.List, PKind = 2, Obj = cp, TagInt = TagInt };
            }
            return MakeList(new List<Val>((List<Val>)Obj));
        }

        public static readonly Val[] EmptyVals = new Val[0];
        public static readonly byte[] EmptyBytes = new byte[0];
        public static readonly Val Unit = new Val { Kind = ValKind.Unit };
        public static readonly Val True = new Val { Kind = ValKind.Bool, B = true };
        public static readonly Val False = new Val { Kind = ValKind.Bool, B = false };
        public static readonly Val EmptyStr = new Val { Kind = ValKind.String, S = "" };
        public static readonly Val EmptyBytesVal = new Val { Kind = ValKind.Bytes, Obj = EmptyBytes };
        public static readonly Val NoneVal = new Val { Kind = ValKind.Variant, PKind = 9, S = "None", Obj = "Option", TagInt = 1 };
        public static readonly Val OkEmptyStr = new Val { Kind = ValKind.Variant, PKind = 1, S = "Ok", Obj = "Result", V0 = EmptyStr, TagInt = 1 };
        private static readonly Val[] IntCache = InitIntCache();
        private static readonly Val[] AsciiRunes = InitAsciiRunes();

        private static Val[] InitIntCache()
        {
            Val[] c = new Val[384];
            for (int i = 0; i < 384; i++) c[i] = new Val { Kind = ValKind.Int, I = (long)(i - 128) };
            return c;
        }
        private static Val[] InitAsciiRunes()
        {
            Val[] c = new Val[128];
            for (int i = 0; i < 128; i++) c[i] = new Val { Kind = ValKind.Rune, TagInt = i };
            return c;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeBool(bool b) { return b ? True : False; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeInt(long n)
        {
            if (n >= -128L && n < 256L) return IntCache[(int)n + 128];
            return new Val { Kind = ValKind.Int, I = n };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeFloat(double d) { return new Val { Kind = ValKind.Float, I = BitConverter.DoubleToInt64Bits(d) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeFloatBits(long bits) { return new Val { Kind = ValKind.Float, I = bits }; }
        public static Val MakeNaN(long bits) { return new Val { Kind = ValKind.NaN, I = bits }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeRune(int cp)
        {
            if ((uint)cp < 128U) return AsciiRunes[cp];
            return new Val { Kind = ValKind.Rune, TagInt = cp };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeString(string s)
        {
            if (string.IsNullOrEmpty(s)) return EmptyStr;
            return new Val { Kind = ValKind.String, S = s };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeBytes(byte[] b)
        {
            if (b == null || b.Length == 0) return EmptyBytesVal;
            return new Val { Kind = ValKind.Bytes, Obj = b };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeRange(long a, long b, bool incl)
        {
            if (b == (long)(int)b) return new Val { Kind = ValKind.Range, PKind = 0, I = a, TagInt = (int)b, B = incl };
            return new Val { Kind = ValKind.Range, PKind = 1, I = a, Obj = new Box<long>(b), B = incl };
        }
        public static Val MakeSimd(int kind, long lo, long hi)
        {
            if (hi == 0L) return new Val { Kind = ValKind.Simd, PKind = 0, TagInt = kind, I = lo };
            return new Val { Kind = ValKind.Simd, PKind = 1, TagInt = kind, I = lo, Obj = new Box<long>(hi) };
        }
        public static Val MakeFailure(Failure f) { return new Val { Kind = ValKind.Failure, Obj = f }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeTuple(Val[] items)
        {
            int n = items.Length;
            if (n == 2) return new Val { Kind = ValKind.Tuple, PKind = 4, V0 = items[0], V1 = items[1] };
            if (n == 3) return new Val { Kind = ValKind.Tuple, PKind = 7, V0 = items[0], V1 = items[1], Obj = items[2] };
            if (n == 1) return new Val { Kind = ValKind.Tuple, PKind = 1, V0 = items[0] };
            return new Val { Kind = ValKind.Tuple, PKind = 0, Obj = items };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeTuple2(Val a0, Val a1) { return new Val { Kind = ValKind.Tuple, PKind = 4, V0 = a0, V1 = a1 }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeTupleII(long a0, long a1)
        {
            if (a1 == (long)(int)a1) return new Val { Kind = ValKind.Tuple, PKind = 5, I = a0, TagInt = (int)a1 };
            return new Val { Kind = ValKind.Tuple, PKind = 8, I = a0, V0 = MakeInt(a1) };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeTuple3(Val a0, Val a1, Val a2) { return new Val { Kind = ValKind.Tuple, PKind = 7, V0 = a0, V1 = a1, Obj = a2 }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant(string owner, string tag, Val[] args)
        {
            return MakeVariantTag(owner, tag, 0, args);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariantTag(string owner, string tag, int tid, Val[] args)
        {
            if (args == null || args.Length == 0) return MakeVariant0Tag(owner, tag, tid);
            int n = args.Length;
            if (n == 1) return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 1, V0 = args[0], TagInt = tid };
            if (n == 2) return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 4, V0 = args[0], V1 = args[1], TagInt = tid };
            if (n == 3) return new Val { Kind = ValKind.Variant, S = tag, Obj = new VariantExt { Owner = owner, V2 = args[2] }, PKind = 7, V0 = args[0], V1 = args[1], TagInt = tid };
            return new Val { Kind = ValKind.Variant, S = tag, Obj = new VariantExt { Owner = owner, Arr = args }, PKind = 0, TagInt = tid };
        }
        [ThreadStatic]
        private static Dictionary<string, Val> _var0Cache;
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MakeVariant0(string owner, string tag)
        {
            return MakeVariant0Tag(owner, tag, 0);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MakeVariant0Tag(string owner, string tag, int tid)
        {
            if (object.ReferenceEquals(tag, "None") && object.ReferenceEquals(owner, "Option")) return NoneVal;
            return MakeVariant0Cached(owner, tag, tid);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static Val MakeVariant0Cached(string owner, string tag, int tid)
        {
            Dictionary<string, Val> c = _var0Cache;
            if (c == null) { c = new Dictionary<string, Val>(32, StringComparer.Ordinal); _var0Cache = c; }
            string key = owner + "\0" + tag;
            Val v;
            if (c.TryGetValue(key, out v))
            {
                if (tid != 0 && v.TagInt == 0) v.TagInt = tid;
                return v;
            }
            v = new Val { Kind = ValKind.Variant, PKind = 9, S = tag, Obj = owner, TagInt = tid };
            if (c.Count < 1024) c[key] = v;
            return v;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1(string owner, string tag, Val a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 1, V0 = a0 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1Tag(string owner, string tag, int tid, Val a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 1, V0 = a0, TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1I64(string owner, string tag, long a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 2, I = a0 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1I64Tag(string owner, string tag, int tid, long a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 2, I = a0, TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1F64(string owner, string tag, double a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 3, I = BitConverter.DoubleToInt64Bits(a0) };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant1F64Tag(string owner, string tag, int tid, double a0)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 3, I = BitConverter.DoubleToInt64Bits(a0), TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant2(string owner, string tag, Val a0, Val a1)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 4, V0 = a0, V1 = a1 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant2Tag(string owner, string tag, int tid, Val a0, Val a1)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 4, V0 = a0, V1 = a1, TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant3(string owner, string tag, Val a0, Val a1, Val a2)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = new VariantExt { Owner = owner, V2 = a2 }, PKind = 7, V0 = a0, V1 = a1 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariant3Tag(string owner, string tag, int tid, Val a0, Val a1, Val a2)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = new VariantExt { Owner = owner, V2 = a2 }, PKind = 7, V0 = a0, V1 = a1, TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariantVVI64(string owner, string tag, Val a0, Val a1, long a2)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 6, V0 = a0, V1 = a1, I = a2 };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeVariantVVI64Tag(string owner, string tag, int tid, Val a0, Val a1, long a2)
        {
            return new Val { Kind = ValKind.Variant, S = tag, Obj = owner, PKind = 6, V0 = a0, V1 = a1, I = a2, TagInt = tid };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeRecord(string owner, string[] names, Val[] vals)
        {
            return new Val { Kind = ValKind.Record, S = owner, Obj = new RecordData(names, vals) };
        }
        public static Val MakeClass(string owner, string[] names, Val[] vals)
        {
            int n = vals.Length;
            long[] pbits = new long[n];
            byte[] pkinds = new byte[n];
            for (int i = 0; i < n; i++)
            {
                Val fv = vals[i];
                if (fv != null)
                {
                    if (fv.Kind == ValKind.Int) { pbits[i] = fv.I; pkinds[i] = 1; vals[i] = null; }
                    else if (fv.Kind == ValKind.Float || fv.Kind == ValKind.NaN) { pbits[i] = fv.I; pkinds[i] = 2; vals[i] = null; }
                }
            }
            ClassData cd = new ClassData { Names = names, Arr = vals, PrimBits = pbits, PrimKinds = pkinds };
            return new Val { Kind = ValKind.Class, S = owner, Obj = cd };
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeList(List<Val> items) { return new Val { Kind = ValKind.List, Obj = items }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeSet(Table t) { return new Val { Kind = ValKind.Set, Obj = t }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeMap(Table t) { return new Val { Kind = ValKind.Map, Obj = t }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeMutable(Val content) { return new Val { Kind = ValKind.Mutable, Obj = new MutCol(content) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeBuilder(Val content) { return new Val { Kind = ValKind.Builder, Obj = new Box<Val>(content) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeByteBuilder() { return new Val { Kind = ValKind.ByteBuilder, Obj = new ByteBuf(64) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeSlice(byte[] b) { return new Val { Kind = ValKind.Slice, Obj = b ?? EmptyBytes }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeCell(Val init) { return new Val { Kind = ValKind.Cell, Obj = new Box<Val>(init) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeClosure(string fn, Val[] caps) { return new Val { Kind = ValKind.Closure, S = fn, Obj = new ClosureData(null, caps ?? EmptyVals) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeClosureInfo(FuncInfo fi, Val[] caps) { return new Val { Kind = ValKind.Closure, S = fi.Name, Obj = new ClosureData(fi, caps ?? EmptyVals) }; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val MakeEvidence(string name, Val[] deps) { return new Val { Kind = ValKind.Evidence, S = name, Obj = deps ?? EmptyVals }; }
        public static Val MakeAtomic(Val init) { return new Val { Kind = ValKind.Atomic, Obj = new Box<Val>(init) }; }
        public static Val MakeMutex(Val init) { return new Val { Kind = ValKind.Mutex, Obj = new MutexObj(init) }; }
        public static Val MakeGuard(MutexObj m) { return new Val { Kind = ValKind.Guard, Obj = m }; }
        public static Val MakeChannel(ChannelObj ch) { return new Val { Kind = ValKind.Channel, Obj = ch }; }
        public static Val MakeTask(TaskObj t) { return new Val { Kind = ValKind.Task, Obj = t }; }
        public static Val MakeScope(int id) { return new Val { Kind = ValKind.Scope, TagInt = id }; }
        public static Val MakeHashState(long seed) { return new Val { Kind = ValKind.HashState, Obj = new Box<long>(seed) }; }

        [MethodImpl((MethodImplOptions)256)]
        public static Val Some(Val x) { return MakeVariant1Tag("Option", "Some", 2, x); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val SomeI64(long x) { return MakeVariant1I64Tag("Option", "Some", 2, x); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Ok(Val x) { return MakeVariant1Tag("Result", "Ok", 1, x); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Err(Val x) { return MakeVariant1Tag("Result", "Err", 2, x); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Option(Val x) { return x == null ? NoneVal : Some(x); }
    }

    public sealed class SchemaInfo
    {
        public string Name;
        public int Kind; // 0 = Record, 1 = Class, 2 = Enum
        public List<string> Fields = new List<string>();
        public List<bool> MutFlags = new List<bool>();
        public string[] FieldNames;
        public Dictionary<string, int> EnumTags;
    }

    public sealed class FuncInfo
    {
        public string Name;
        public int ParamCount;
        public int EntryBlock;
        public int MaxSlot;
        public StepFn Step;
        public FastFn Fast;
        public Fast0_VFn Fast0_V;
        public FastV_VFn FastV_V;
        public FastII_IFn FastII_I;
        public MapI64Fn MapI64;
        public MapF64Fn MapF64;
        public Val ZeroCapClosure;
        public List<int> EntryParamSlots = new List<int>();
        public List<string> Effects = new List<string>();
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

    // ---- Exact IEEE-754 binary64 dyadic formatter (mirrors runtime/native/keel_float.c) ----
    internal static class FloatFmt
    {
        private const uint Base = 1000000000U;
        private const int MaxLimbs = 160;
        private static readonly uint[] Pow10Small = new uint[] { 1U, 10U, 100U, 1000U, 10000U, 100000U, 1000000U, 10000000U, 100000000U };

        private struct BigUint
        {
            public int Len;
            public uint[] Limbs;
        }

        private static BigUint FromU64(ulong n)
        {
            BigUint a = new BigUint { Limbs = new uint[MaxLimbs] };
            if (n == 0) { a.Len = 1; return a; }
            while (n > 0)
            {
                a.Limbs[a.Len++] = (uint)(n % Base);
                n /= Base;
            }
            return a;
        }

        private static BigUint Copy(BigUint src)
        {
            BigUint dst = new BigUint { Len = src.Len, Limbs = new uint[MaxLimbs] };
            Array.Copy(src.Limbs, dst.Limbs, src.Len);
            return dst;
        }

        private static void Trim(ref BigUint a)
        {
            while (a.Len > 1 && a.Limbs[a.Len - 1] == 0) a.Len--;
        }

        private static void MulSmall(ref BigUint a, uint k)
        {
            if (k == 0) { a.Len = 1; a.Limbs[0] = 0; return; }
            if (k == 1) return;
            ulong carry = 0;
            for (int i = 0; i < a.Len; i++)
            {
                ulong v = (ulong)a.Limbs[i] * (ulong)k + carry;
                a.Limbs[i] = (uint)(v % Base);
                carry = v / Base;
            }
            while (carry > 0)
            {
                a.Limbs[a.Len++] = (uint)(carry % Base);
                carry /= Base;
            }
            Trim(ref a);
        }

        private static void MulPow2(ref BigUint a, int n)
        {
            while (n > 0)
            {
                int step = n > 28 ? 28 : n;
                MulSmall(ref a, 1U << step);
                n -= step;
            }
        }

        private static void MulPow10(ref BigUint a, int n)
        {
            if (n <= 0) return;
            if (a.Len == 1 && a.Limbs[0] == 0) return;
            int k9 = n / 9;
            int rem = n % 9;
            if (rem > 0) MulSmall(ref a, Pow10Small[rem]);
            if (k9 > 0)
            {
                Array.Copy(a.Limbs, 0, a.Limbs, k9, a.Len);
                Array.Clear(a.Limbs, 0, k9);
                a.Len += k9;
            }
        }

        private static int Cmp(BigUint a, BigUint b)
        {
            if (a.Len != b.Len) return a.Len < b.Len ? -1 : 1;
            for (int i = a.Len - 1; i >= 0; i--)
            {
                if (a.Limbs[i] != b.Limbs[i]) return a.Limbs[i] < b.Limbs[i] ? -1 : 1;
            }
            return 0;
        }

        private static void SubInplace(ref BigUint a, BigUint b)
        {
            long borrow = 0;
            for (int i = 0; i < a.Len; i++)
            {
                long bi = i < b.Len ? (long)b.Limbs[i] : 0;
                long d = (long)a.Limbs[i] - bi - borrow;
                if (d < 0)
                {
                    a.Limbs[i] = (uint)(d + (long)Base);
                    borrow = 1;
                }
                else
                {
                    a.Limbs[i] = (uint)d;
                    borrow = 0;
                }
            }
            Trim(ref a);
        }

        public static string Format(double f)
        {
            if (double.IsNaN(f)) return "NaN";
            if (double.IsPositiveInfinity(f)) return "+inf";
            if (double.IsNegativeInfinity(f)) return "-inf";
            if (f == 0.0)
            {
                ulong zbits = (ulong)BitConverter.DoubleToInt64Bits(f);
                return (zbits >> 63) != 0 ? "-0." : "0.";
            }
            string sign = f < 0.0 ? "-" : "";
            double absF = Math.Abs(f);
            ulong bits = (ulong)BitConverter.DoubleToInt64Bits(absF);
            int rawExp = (int)((bits >> 52) & 0x7ffUL);
            ulong frac = bits & ((1UL << 52) - 1UL);
            ulong mant = rawExp == 0 ? frac : ((1UL << 52) | frac);
            int e2 = rawExp == 0 ? -1074 : (rawExp - 1075);

            int exp10 = (int)Math.Floor(Math.Log10(absF));
            int p10 = 11 - exp10;

            BigUint num = FromU64(mant);
            BigUint den = FromU64(1UL);
            if (e2 >= 0) MulPow2(ref num, e2); else MulPow2(ref den, -e2);
            if (p10 >= 0) MulPow10(ref num, p10); else MulPow10(ref den, -p10);

            BigUint den12;
            while (true)
            {
                den12 = Copy(den);
                MulPow10(ref den12, 12);
                if (Cmp(num, den12) >= 0)
                {
                    exp10++;
                    MulSmall(ref den, 10U);
                }
                else break;
            }
            BigUint den11;
            while (true)
            {
                den11 = Copy(den);
                MulPow10(ref den11, 11);
                if (Cmp(num, den11) < 0)
                {
                    exp10--;
                    MulSmall(ref num, 10U);
                }
                else break;
            }

            BigUint rem = Copy(num);
            ulong q = 0;
            for (int i = 0; i <= 11; i++)
            {
                if (i > 0) MulSmall(ref rem, 10U);
                uint d = 0;
                while (Cmp(rem, den11) >= 0)
                {
                    SubInplace(ref rem, den11);
                    d++;
                }
                q = q * 10UL + d;
            }
            BigUint twice = Copy(rem);
            MulSmall(ref twice, 2U);
            int cmpHalf = Cmp(twice, den11);
            if (cmpHalf > 0 || (cmpHalf == 0 && (q & 1UL) == 1UL)) q++;

            if (q == 1000000000000UL)
            {
                q = 100000000000UL;
                exp10++;
            }

            string raw = q.ToString(CultureInfo.InvariantCulture);
            int mlen = raw.Length;
            while (mlen > 1 && raw[mlen - 1] == '0') mlen--;
            raw = raw.Substring(0, mlen);

            if (exp10 < -4 || exp10 >= 12)
            {
                string es = exp10 >= 0 ? "+" : "-";
                int ea = Math.Abs(exp10);
                string expStr = ea < 10 ? ("0" + ea.ToString(CultureInfo.InvariantCulture)) : ea.ToString(CultureInfo.InvariantCulture);
                if (mlen == 1) return sign + raw[0] + "e" + es + expStr;
                return sign + raw[0] + "." + raw.Substring(1) + "e" + es + expStr;
            }
            if (exp10 < 0)
            {
                return sign + "0." + new string('0', -exp10 - 1) + raw;
            }
            if (exp10 + 1 >= mlen)
            {
                return sign + raw + new string('0', (exp10 + 1) - mlen) + ".";
            }
            int split = exp10 + 1;
            return sign + raw.Substring(0, split) + "." + raw.Substring(split);
        }
    }

    internal static class ScalarOps
    {
        public static readonly UTF8Encoding StrictUtf8 = new UTF8Encoding(false, true);

        public static Val FloatFromBits(long bits)
        {
            long exp = (int)(((ulong)bits >> 52) & 2047UL);
            long frac = bits & 0x000fffffffffffffL;
            if (exp == 2047 && frac != 0) return Val.MakeNaN(bits);
            return Val.MakeFloatBits(bits);
        }

        public static long BitsOf(Val v)
        {
            if (v.Kind == ValKind.NaN || v.Kind == ValKind.Float) return v.I;
            throw new InvalidOperationException("expected Float");
        }

        public static string RuneString(int cp)
        {
            if (cp < 0 || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff))
                throw new InvalidOperationException("invalid Rune");
            return char.ConvertFromUtf32(cp);
        }

        public static string QuoteBytes(byte[] raw)
        {
            StringBuilder sb = new StringBuilder(raw.Length + 2);
            sb.Append('"');
            for (int i = 0; i < raw.Length; i++)
            {
                int b = raw[i];
                if (b == 34) sb.Append("\\\"");
                else if (b == 92) sb.Append("\\\\");
                else if (b == 8) sb.Append("\\b");
                else if (b == 9) sb.Append("\\t");
                else if (b == 10) sb.Append("\\n");
                else if (b == 13) sb.Append("\\r");
                else if (b >= 32 && b <= 126) sb.Append((char)b);
                else
                {
                    sb.Append('\\');
                    sb.Append((char)('0' + b / 100));
                    sb.Append((char)('0' + (b / 10) % 10));
                    sb.Append((char)('0' + b % 10));
                }
            }
            sb.Append('"');
            return sb.ToString();
        }

        public static string ShowSimd(int kind, long lo, long hi)
        {
            if (kind == 0)
            {
                string[] parts = new string[16];
                for (int i = 0; i < 16; i++)
                {
                    ulong w = (ulong)(i < 8 ? lo : hi);
                    parts[i] = ((w >> ((i & 7) * 8)) & 0xffUL).ToString(CultureInfo.InvariantCulture);
                }
                return "U8x16(" + string.Join(", ", parts) + ")";
            }
            if (kind == 1)
            {
                string[] parts = new string[4];
                for (int i = 0; i < 4; i++)
                {
                    ulong w = (ulong)(i < 2 ? lo : hi);
                    int lane = (int)((w >> ((i & 1) * 32)) & 0xffffffffUL);
                    parts[i] = lane.ToString(CultureInfo.InvariantCulture);
                }
                return "I32x4(" + string.Join(", ", parts) + ")";
            }
            if (kind == 2)
                return "I64x2(" + lo.ToString(CultureInfo.InvariantCulture) + ", " + hi.ToString(CultureInfo.InvariantCulture) + ")";
            Val a = FloatFromBits(lo);
            Val b = FloatFromBits(hi);
            string sa = a.Kind == ValKind.Float ? FloatFmt.Format(a.FloatVal()) : "NaN";
            string sb = b.Kind == ValKind.Float ? FloatFmt.Format(b.FloatVal()) : "NaN";
            return "F64x2(" + sa + ", " + sb + ")";
        }

        public static string ShowScalar(Val v)
        {
            switch (v.Kind)
            {
                case ValKind.Unit: return "unit";
                case ValKind.Bool: return v.B ? "true" : "false";
                case ValKind.Int: return v.I.ToString(CultureInfo.InvariantCulture);
                case ValKind.Float: return FloatFmt.Format(v.FloatVal());
                case ValKind.NaN: return "NaN";
                case ValKind.Rune: return RuneString(v.TagInt);
                case ValKind.String: return v.S;
                case ValKind.Simd: return ShowSimd(v.TagInt, v.I, v.SimdHi());
                default: throw new InvalidOperationException("invalid Show scalar");
            }
        }

        public static string ShowValue(Val v)
        {
            switch (v.Kind)
            {
                case ValKind.Unit: return "unit";
                case ValKind.Bool: return v.B ? "true" : "false";
                case ValKind.Int: return v.I.ToString(CultureInfo.InvariantCulture);
                case ValKind.Float: return FloatFmt.Format(v.FloatVal());
                case ValKind.NaN: return "NaN";
                case ValKind.Rune: return "'" + RuneString(v.TagInt) + "'";
                case ValKind.String: return QuoteBytes(StrictUtf8.GetBytes(v.S));
                case ValKind.Bytes: return "Bytes(" + QuoteBytes(v.RawBytes()) + ")";
                case ValKind.Simd: return ShowSimd(v.TagInt, v.I, v.SimdHi());
                case ValKind.Range: return v.I.ToString(CultureInfo.InvariantCulture) + (v.B ? ".." : "..<") + v.RangeHi().ToString(CultureInfo.InvariantCulture);
                case ValKind.Failure:
                    {
                        Failure f = (Failure)v.Obj;
                        string[] sups = new string[f.Suppressed.Count];
                        for (int i = 0; i < sups.Length; i++) sups[i] = QuoteBytes(StrictUtf8.GetBytes(f.Suppressed[i].Message));
                        return "Failure(" + QuoteBytes(StrictUtf8.GetBytes(f.Primary)) + ", [" + string.Join(", ", sups) + "])";
                    }
                case ValKind.Tuple: return "(" + JoinValues(v.EnsureArr()) + ")";
                case ValKind.Variant:
                    {
                        Val[] va = v.EnsureArr();
                        return va.Length == 0 ? ("." + v.S) : ("." + v.S + "(" + JoinValues(va) + ")");
                    }
                case ValKind.Record:
                    {
                        string[] names = v.RecordNames();
                        Val[] rv = v.RecordVals();
                        string[] fs = new string[names.Length];
                        for (int i = 0; i < fs.Length; i++) fs[i] = names[i] + " = " + ShowValue(rv[i]);
                        return "{" + string.Join(", ", fs) + "}";
                    }
                case ValKind.List:
                    {
                        List<Val> xs = v.SnapshotBoxedList();
                        return "[" + JoinValues(xs.ToArray()) + "]";
                    }
                case ValKind.Set:
                    {
                        Table t = (Table)v.Obj;
                        Val[] ks = new Val[t.Count];
                        TableNode[] nodes = t.Nodes;
                        int k = 0;
                        for (int cur = t.OrderHead; cur >= 0; cur = nodes[cur].OrderNext) ks[k++] = nodes[cur].KeyVal();
                        return "Set[" + JoinValues(ks) + "]";
                    }
                case ValKind.Map:
                    {
                        Table t = (Table)v.Obj;
                        Val[] es = new Val[t.Count];
                        TableNode[] nodes = t.Nodes;
                        int k = 0;
                        for (int cur = t.OrderHead; cur >= 0; cur = nodes[cur].OrderNext)
                            es[k++] = Val.MakeTuple2(nodes[cur].KeyVal(), nodes[cur].ItemVal());
                        return "Map[" + JoinValues(es) + "]";
                    }
                case ValKind.Class: return "<" + v.S + ">";
                case ValKind.Mutable: return "<mutable collection>";
                case ValKind.Builder:
                case ValKind.ByteBuilder: return "<builder>";
                case ValKind.Slice: return "<ByteSlice>";
                case ValKind.Closure: return "<fn " + v.S + ">";
                case ValKind.Evidence: return "<witness " + v.S + ">";
                case ValKind.Cell: return "<cell>";
                case ValKind.Atomic: return "<Atomic>";
                case ValKind.Mutex: return "<Mutex>";
                case ValKind.Guard: return "<MutexGuard>";
                case ValKind.Channel: return "<Channel>";
                case ValKind.Task: return "<Task>";
                case ValKind.Scope: return "<scope>";
                case ValKind.HashState: return "<HashState>";
                default: return "<val>";
            }
        }

        private static string JoinValues(Val[] xs)
        {
            string[] parts = new string[xs.Length];
            for (int i = 0; i < xs.Length; i++) parts[i] = ShowValue(xs[i]);
            return string.Join(", ", parts);
        }

        public static bool CheckedAdd(long a, long b, out long r)
        {
            if ((b > 0 && a > long.MaxValue - b) || (b < 0 && a < long.MinValue - b)) { r = 0; return false; }
            r = unchecked(a + b); return true;
        }
        public static bool CheckedSub(long a, long b, out long r)
        {
            if ((b < 0 && a > long.MaxValue + b) || (b > 0 && a < long.MinValue + b)) { r = 0; return false; }
            r = unchecked(a - b); return true;
        }
        public static bool CheckedMul(long a, long b, out long r)
        {
            if (a == 0 || b == 0) { r = 0; return true; }
            if (a == long.MinValue && b == -1) { r = 0; return false; }
            if (b == long.MinValue && a == -1) { r = 0; return false; }
            long prod = unchecked(a * b);
            if (prod / b != a) { r = 0; return false; }
            r = prod; return true;
        }
        public static bool CheckedNeg(long a, out long r)
        {
            if (a == long.MinValue) { r = 0; return false; }
            r = -a; return true;
        }
        public static bool CheckedDiv(long a, long b, out long r)
        {
            if (b == 0 || (a == long.MinValue && b == -1)) { r = 0; return false; }
            r = a / b; return true;
        }
        public static bool CheckedRem(long a, long b, out long r)
        {
            if (b == 0 || (a == long.MinValue && b == -1)) { r = 0; return false; }
            r = a % b; return true;
        }
        public static long WrappingDiv(long a, long b)
        {
            if (a == long.MinValue && b == -1) return long.MinValue;
            return a / b;
        }
        public static long WrappingRem(long a, long b)
        {
            if (a == long.MinValue && b == -1) return 0;
            return a % b;
        }
        public static long SaturatingAdd(long a, long b)
        {
            long r;
            if (CheckedAdd(a, b, out r)) return r;
            return b > 0 ? long.MaxValue : long.MinValue;
        }
        public static long SaturatingSub(long a, long b)
        {
            long r;
            if (CheckedSub(a, b, out r)) return r;
            return b > 0 ? long.MinValue : long.MaxValue;
        }
        public static long SaturatingMul(long a, long b)
        {
            long r;
            if (CheckedMul(a, b, out r)) return r;
            return (a < 0) == (b < 0) ? long.MaxValue : long.MinValue;
        }
        public static long SaturatingDiv(long a, long b)
        {
            if (a == long.MinValue && b == -1) return long.MaxValue;
            return a / b;
        }
        public static Val IntOpt(bool ok, long v) { return ok ? Val.SomeI64(v) : Val.NoneVal; }

        public static int CompareUtf8Ordinal(string a, string b)
        {
            byte[] ba = StrictUtf8.GetBytes(a);
            byte[] bb = StrictUtf8.GetBytes(b);
            int n = Math.Min(ba.Length, bb.Length);
            for (int i = 0; i < n; i++)
            {
                if (ba[i] != bb[i]) return ba[i] < bb[i] ? -1 : 1;
            }
            if (ba.Length == bb.Length) return 0;
            return ba.Length < bb.Length ? -1 : 1;
        }

        public static Val Ordered(string op, bool lt, bool eq, bool gt)
        {
            switch (op)
            {
                case "<": return Val.MakeBool(lt);
                case "<=": return Val.MakeBool(lt || eq);
                case ">": return Val.MakeBool(gt);
                case ">=": return Val.MakeBool(gt || eq);
                default: throw new InvalidOperationException("invalid ordered op: " + op);
            }
        }

        public static Val Unary(Span at, string op, Val a, out Failure err)
        {
            err = null;
            if (op == "-" && a.Kind == ValKind.Int)
            {
                long r;
                if (!CheckedNeg(a.I, out r)) { err = Failure.Simple(at, "integer overflow"); return null; }
                return Val.MakeInt(r);
            }
            if (op == "-" && a.Kind == ValKind.Float) return Val.MakeFloat(-a.FloatVal());
            if (op == "-" && a.Kind == ValKind.NaN) return Val.MakeNaN(a.I ^ unchecked((long)0x8000000000000000UL));
            if (op == "~" && a.Kind == ValKind.Int) return Val.MakeInt(~a.I);
            if (op == "!" && a.Kind == ValKind.Bool) return Val.MakeBool(!a.B);
            throw new InvalidOperationException("invalid unary op: " + op);
        }

        private static Val NaNBinary(string op, long bits)
        {
            if (op == "+" || op == "-" || op == "*" || op == "/")
                return Val.MakeNaN(bits | 0x0008000000000000L);
            return Ordered(op, false, false, false);
        }

        public static Val Binary(Span at, string op, Val a, Val b, out Failure err)
        {
            err = null;
            if (a.Kind == ValKind.Bool && b.Kind == ValKind.Bool)
            {
                if (op == "&&") return Val.MakeBool(a.B && b.B);
                if (op == "||") return Val.MakeBool(a.B || b.B);
            }
            if (a.Kind == ValKind.Int && b.Kind == ValKind.Int)
            {
                long x = a.I, y = b.I, r;
                switch (op)
                {
                    case "+": if (!CheckedAdd(x, y, out r)) { err = Failure.Simple(at, "integer overflow"); return null; } return Val.MakeInt(r);
                    case "-": if (!CheckedSub(x, y, out r)) { err = Failure.Simple(at, "integer overflow"); return null; } return Val.MakeInt(r);
                    case "*": if (!CheckedMul(x, y, out r)) { err = Failure.Simple(at, "integer overflow"); return null; } return Val.MakeInt(r);
                    case "/":
                        if (y == 0) { err = Failure.Simple(at, "division by zero"); return null; }
                        if (!CheckedDiv(x, y, out r)) { err = Failure.Simple(at, "integer overflow"); return null; }
                        return Val.MakeInt(r);
                    case "%":
                        if (y == 0) { err = Failure.Simple(at, "division by zero"); return null; }
                        return Val.MakeInt(WrappingRem(x, y));
                    case "|": return Val.MakeInt(x | y);
                    case "&": return Val.MakeInt(x & y);
                    case "^": return Val.MakeInt(x ^ y);
                    case "<<":
                        if (y < 0 || y >= 64) { err = Failure.Simple(at, "shift count out of range"); return null; }
                        return Val.MakeInt(unchecked(x << (int)y));
                    case ">>":
                        if (y < 0 || y >= 64) { err = Failure.Simple(at, "shift count out of range"); return null; }
                        return Val.MakeInt(x >> (int)y);
                    case ">>>":
                        if (y < 0 || y >= 64) { err = Failure.Simple(at, "shift count out of range"); return null; }
                        return Val.MakeInt(unchecked((long)((ulong)x >> (int)y)));
                    case "..": return Val.MakeRange(x, y, true);
                    case "..<": return Val.MakeRange(x, y, false);
                    default: return Ordered(op, x < y, x == y, x > y);
                }
            }
            if (a.Kind == ValKind.NaN && (b.Kind == ValKind.Float || b.Kind == ValKind.NaN))
                return NaNBinary(op, a.I);
            if (a.Kind == ValKind.Float && b.Kind == ValKind.NaN)
            {
                double af = a.FloatVal();
                long bits = double.IsNaN(af) ? a.I : b.I;
                return NaNBinary(op, bits);
            }
            if (a.Kind == ValKind.Float && b.Kind == ValKind.Float)
            {
                double x = a.FloatVal(), y = b.FloatVal();
                switch (op)
                {
                    case "+": return Val.MakeFloat(x + y);
                    case "-": return Val.MakeFloat(x - y);
                    case "*": return Val.MakeFloat(x * y);
                    case "/": return Val.MakeFloat(x / y);
                    default: return Ordered(op, x < y, x == y, x > y);
                }
            }
            if (a.Kind == ValKind.Rune && b.Kind == ValKind.Rune)
                return Ordered(op, a.TagInt < b.TagInt, a.TagInt == b.TagInt, a.TagInt > b.TagInt);
            if (a.Kind == ValKind.String && b.Kind == ValKind.String)
            {
                int c = CompareUtf8Ordinal(a.S, b.S);
                return Ordered(op, c < 0, c == 0, c > 0);
            }
            throw new InvalidOperationException("invalid binary op: " + op);
        }

        public static Val IntOp(Span at, string op, Val[] args, out Failure err)
        {
            err = null;
            if (args.Length == 2)
            {
                long x = args[0].I, y = args[1].I, r;
                switch (op)
                {
                    case "checked_add": return IntOpt(CheckedAdd(x, y, out r), r);
                    case "checked_sub": return IntOpt(CheckedSub(x, y, out r), r);
                    case "checked_mul": return IntOpt(CheckedMul(x, y, out r), r);
                    case "checked_div": return IntOpt(CheckedDiv(x, y, out r), r);
                    case "checked_rem": return IntOpt(CheckedRem(x, y, out r), r);
                    case "checked_shl": return IntOpt(y >= 0 && y < 64, y >= 0 && y < 64 ? unchecked(x << (int)y) : 0);
                    case "checked_shr": return IntOpt(y >= 0 && y < 64, y >= 0 && y < 64 ? (x >> (int)y) : 0);
                    case "checked_ushr": return IntOpt(y >= 0 && y < 64, y >= 0 && y < 64 ? unchecked((long)((ulong)x >> (int)y)) : 0);
                    case "wrapping_add": return Val.MakeInt(unchecked(x + y));
                    case "wrapping_sub": return Val.MakeInt(unchecked(x - y));
                    case "wrapping_mul": return Val.MakeInt(unchecked(x * y));
                    case "wrapping_div": if (y == 0) { err = Failure.Simple(at, "division by zero"); return null; } return Val.MakeInt(WrappingDiv(x, y));
                    case "wrapping_rem": if (y == 0) { err = Failure.Simple(at, "division by zero"); return null; } return Val.MakeInt(WrappingRem(x, y));
                    case "wrapping_shl": return Val.MakeInt(unchecked(x << (int)(y & 63)));
                    case "wrapping_shr": return Val.MakeInt(x >> (int)(y & 63));
                    case "wrapping_ushr": return Val.MakeInt(unchecked((long)((ulong)x >> (int)(y & 63))));
                    case "saturating_add": return Val.MakeInt(SaturatingAdd(x, y));
                    case "saturating_sub": return Val.MakeInt(SaturatingSub(x, y));
                    case "saturating_mul": return Val.MakeInt(SaturatingMul(x, y));
                    case "saturating_div": if (y == 0) { err = Failure.Simple(at, "division by zero"); return null; } return Val.MakeInt(SaturatingDiv(x, y));
                    default: throw new InvalidOperationException("invalid IntOp: " + op);
                }
            }
            Val a = args[0];
            long nr;
            switch (op)
            {
                case "to_int":
                    if (a.Kind == ValKind.NaN) { err = Failure.Simple(at, "float to int out of range"); return null; }
                    double f = a.FloatVal();
                    double limit = 9223372036854775808.0;
                    if (double.IsNaN(f) || f < -limit || f >= limit)
                    {
                        err = Failure.Simple(at, "float to int out of range");
                        return null;
                    }
                    return Val.MakeInt((long)f);
                case "to_bits": return Val.MakeInt(BitsOf(a));
                case "to_string": return Val.MakeString(ShowScalar(a));
                case "to_float": return Val.MakeFloat((double)a.I);
                case "checked_neg": return IntOpt(CheckedNeg(a.I, out nr), nr);
                case "wrapping_neg": return Val.MakeInt(unchecked(-a.I));
                case "saturating_neg": return Val.MakeInt(a.I == long.MinValue ? long.MaxValue : -a.I);
                default: throw new InvalidOperationException("invalid IntOp: " + op);
            }
        }
    }

    internal static class SimdOps
    {
        private const long QNaNBits = 0x7ff8000000000000L;
        private const long NegZeroBits = unchecked((long)0x8000000000000000UL);

        public static bool IsNaNBits(long b)
        {
            return (b & 0x7ff0000000000000L) == 0x7ff0000000000000L && (b & 0x000fffffffffffffL) != 0;
        }

        public static bool F64EqBits(long a, long b)
        {
            if (IsNaNBits(a) || IsNaNBits(b)) return false;
            if ((a & 0x7fffffffffffffffL) == 0 && (b & 0x7fffffffffffffffL) == 0) return true;
            return a == b;
        }

        private static long U8Get(long lo, long hi, int idx)
        {
            int i = idx & 15;
            ulong w = (ulong)(i < 8 ? lo : hi);
            return (long)((w >> ((i & 7) * 8)) & 0xffUL);
        }

        private static void U8Set(ref long lo, ref long hi, int idx, long val)
        {
            int i = idx & 15;
            int sh = (i & 7) * 8;
            long mask = ~(0xffL << sh);
            long put = (val & 0xffL) << sh;
            if (i < 8) lo = (lo & mask) | put; else hi = (hi & mask) | put;
        }

        private static long I32Get(long lo, long hi, int idx)
        {
            int i = idx & 3;
            ulong w = (ulong)(i < 2 ? lo : hi);
            long raw = (long)((w >> ((i & 1) * 32)) & 0xffffffffUL);
            return (raw << 32) >> 32;
        }

        private static void I32Set(ref long lo, ref long hi, int idx, long val)
        {
            int i = idx & 3;
            int sh = (i & 1) * 32;
            long mask = ~(0xffffffffL << sh);
            long put = (val & 0xffffffffL) << sh;
            if (i < 2) lo = (lo & mask) | put; else hi = (hi & mask) | put;
        }

        private static long I64Get(long lo, long hi, int idx) { return (idx & 1) == 0 ? lo : hi; }
        private static void I64Set(ref long lo, ref long hi, int idx, long val) { if ((idx & 1) == 0) lo = val; else hi = val; }

        private static long SqrtF64Bits(long bits)
        {
            if ((bits & 0x7ff0000000000000L) == 0x7ff0000000000000L)
            {
                if ((bits & 0x000fffffffffffffL) != 0) return QNaNBits;
                if (bits < 0) return QNaNBits;
                return bits;
            }
            if ((bits & 0x7fffffffffffffffL) == 0) return bits;
            if (bits < 0) return QNaNBits;
            int exp = (int)(((ulong)bits >> 52) & 0x7ffUL);
            ulong mant = (ulong)(bits & 0x000fffffffffffffL);
            ulong imp = 1UL << 52;
            if (exp == 0)
            {
                exp = 1;
                while ((mant & imp) == 0) { mant <<= 1; exp--; }
            }
            else mant |= imp;
            int e = exp - 1023;
            if ((e & 1) != 0) { e--; mant <<= 1; }
            long outExp = (e / 2) + 1023;
            ulong q = 0, rem = 0;
            for (int i = 0; i < 54; i++)
            {
                ulong top2 = i < 27 ? ((mant >> (52 - 2 * i)) & 3UL) : 0UL;
                rem = (rem << 2) | top2;
                ulong trial = (q << 2) + 1UL;
                if (rem >= trial) { rem -= trial; q = (q << 1) + 1UL; }
                else q <<= 1;
            }
            ulong sig = q >> 1;
            if ((q & 1UL) != 0 && (rem > 0 || (sig & 1UL) != 0))
            {
                sig++;
                if (sig == (1UL << 53)) { sig = imp; outExp++; }
            }
            return (outExp << 52) | (long)(sig & 0x000fffffffffffffUL);
        }

        private static long SatU8(long x) { return x < 0 ? 0 : (x > 255 ? 255 : x); }
        private static long SatI32(long x) { return x < -2147483648L ? -2147483648L : (x > 2147483647L ? 2147483647L : x); }

        private static long F64Bin(Span at, string op, long a, long b, out Failure err)
        {
            if (op == "min")
            {
                err = null;
                if (IsNaNBits(a) || IsNaNBits(b)) return QNaNBits;
                if ((a & 0x7fffffffffffffffL) == 0 && (b & 0x7fffffffffffffffL) == 0)
                    return (a < 0 || b < 0) ? NegZeroBits : 0;
                return ScalarOps.Binary(at, "<", ScalarOps.FloatFromBits(a), ScalarOps.FloatFromBits(b), out err).B ? a : b;
            }
            if (op == "max")
            {
                err = null;
                if (IsNaNBits(a) || IsNaNBits(b)) return QNaNBits;
                if ((a & 0x7fffffffffffffffL) == 0 && (b & 0x7fffffffffffffffL) == 0)
                    return (a >= 0 || b >= 0) ? 0 : NegZeroBits;
                return ScalarOps.Binary(at, ">", ScalarOps.FloatFromBits(a), ScalarOps.FloatFromBits(b), out err).B ? a : b;
            }
            string sym = op == "add" ? "+" : op == "sub" ? "-" : op == "mul" ? "*" : "/";
            return ScalarOps.BitsOf(ScalarOps.Binary(at, sym, ScalarOps.FloatFromBits(a), ScalarOps.FloatFromBits(b), out err));
        }

        private static long F64Cmp(Span at, string method, long a, long b, out Failure err)
        {
            string op = method == "eq_mask" ? "==" : method == "lt_mask" ? "<" : method == "le_mask" ? "<=" : method == "gt_mask" ? ">" : ">=";
            Val res = ScalarOps.Binary(at, op, ScalarOps.FloatFromBits(a), ScalarOps.FloatFromBits(b), out err);
            return res.B ? -1L : 0L;
        }

        public static Val Eval(Span at, string op, Val[] args, out Failure err)
        {
            err = null;
            int dot = op.IndexOf('.');
            string prefix = op.Substring(0, dot);
            string method = op.Substring(dot + 1);
            int kind = prefix == "u8x16" ? 0 : prefix == "i32x4" ? 1 : prefix == "i64x2" ? 2 : 3;

            if (method == "load_bytes" || method == "load_slice")
            {
                byte[] bs = args[0].RawBytes();
                long off = args[1].I;
                if (off < 0 || off > bs.Length || (bs.Length - off) < 16)
                {
                    err = Failure.Simple(at, "index out of bounds");
                    return null;
                }
                long rlo = 0, rhi = 0;
                for (int i = 0; i < 8; i++)
                {
                    rlo |= ((long)(bs[(int)off + i] & 0xff)) << (i * 8);
                    rhi |= ((long)(bs[(int)off + 8 + i] & 0xff)) << (i * 8);
                }
                return Val.MakeSimd(kind, rlo, rhi);
            }
            if (method == "from_bits") return Val.MakeSimd(3, args[0].I, args[0].SimdHi());
            if (method == "splat")
            {
                if (kind == 0)
                {
                    long b = args[0].I & 0xffL;
                    long w = 0;
                    for (int i = 0; i < 8; i++) w |= b << (i * 8);
                    return Val.MakeSimd(0, w, w);
                }
                if (kind == 1)
                {
                    long x = args[0].I & 0xffffffffL;
                    long w = x | (x << 32);
                    return Val.MakeSimd(1, w, w);
                }
                long v = kind == 2 ? args[0].I : ScalarOps.BitsOf(args[0]);
                return Val.MakeSimd(kind, v, v);
            }
            if (method == "from_lanes")
            {
                if (kind == 0)
                {
                    long rlo = 0, rhi = 0;
                    for (int i = 0; i < 8; i++)
                    {
                        rlo |= (args[i].I & 0xffL) << (i * 8);
                        rhi |= (args[8 + i].I & 0xffL) << (i * 8);
                    }
                    return Val.MakeSimd(0, rlo, rhi);
                }
                if (kind == 1)
                {
                    long rlo = (args[0].I & 0xffffffffL) | ((args[1].I & 0xffffffffL) << 32);
                    long rhi = (args[2].I & 0xffffffffL) | ((args[3].I & 0xffffffffL) << 32);
                    return Val.MakeSimd(1, rlo, rhi);
                }
                if (kind == 2) return Val.MakeSimd(2, args[0].I, args[1].I);
                return Val.MakeSimd(3, ScalarOps.BitsOf(args[0]), ScalarOps.BitsOf(args[1]));
            }

            long lo = args[0].I, hi = args[0].SimdHi();
            switch (method)
            {
                case "to_bytes":
                    {
                        byte[] bs = new byte[16];
                        for (int i = 0; i < 8; i++)
                        {
                            bs[i] = (byte)(((ulong)lo >> (i * 8)) & 0xffUL);
                            bs[8 + i] = (byte)(((ulong)hi >> (i * 8)) & 0xffUL);
                        }
                        return Val.MakeBytes(bs);
                    }
                case "to_u8x16": return Val.MakeSimd(0, lo, hi);
                case "to_i32x4": return Val.MakeSimd(1, lo, hi);
                case "to_i64x2":
                case "to_bits": return Val.MakeSimd(2, lo, hi);
                case "to_f64x2": return Val.MakeSimd(3, lo, hi);
                case "not": return Val.MakeSimd(kind, ~lo, ~hi);
                case "and": return Val.MakeSimd(kind, lo & args[1].I, hi & args[1].SimdHi());
                case "or": return Val.MakeSimd(kind, lo | args[1].I, hi | args[1].SimdHi());
                case "xor": return Val.MakeSimd(kind, lo ^ args[1].I, hi ^ args[1].SimdHi());
                case "bitselect":
                    return Val.MakeSimd(kind, (lo & args[1].I) | ((~lo) & args[2].I), (hi & args[1].SimdHi()) | ((~hi) & args[2].SimdHi()));
                case "extract":
                    {
                        int idx = (int)args[1].I;
                        if (kind == 0) return Val.MakeInt(U8Get(lo, hi, idx));
                        if (kind == 1) return Val.MakeInt(I32Get(lo, hi, idx));
                        if (kind == 2) return Val.MakeInt(I64Get(lo, hi, idx));
                        return ScalarOps.FloatFromBits(I64Get(lo, hi, idx));
                    }
                case "replace":
                    {
                        int idx = (int)args[1].I;
                        long nlo = lo, nhi = hi;
                        if (kind == 0) U8Set(ref nlo, ref nhi, idx, args[2].I);
                        else if (kind == 1) I32Set(ref nlo, ref nhi, idx, args[2].I);
                        else if (kind == 2) I64Set(ref nlo, ref nhi, idx, args[2].I);
                        else I64Set(ref nlo, ref nhi, idx, ScalarOps.BitsOf(args[2]));
                        return Val.MakeSimd(kind, nlo, nhi);
                    }
            }

            if (kind == 0)
            {
                if (method == "sum_u64" || method == "wrapping_sum")
                {
                    long s = 0;
                    for (int i = 0; i < 16; i++) s += U8Get(lo, hi, i);
                    return Val.MakeInt(method == "wrapping_sum" ? (s & 0xffL) : s);
                }
                long nlo = 0, nhi = 0;
                if (method == "shl" || method == "shr")
                {
                    int sh = (int)(args[1].I & 7);
                    for (int i = 0; i < 16; i++)
                    {
                        long lane = U8Get(lo, hi, i);
                        long r = method == "shl" ? ((lane << sh) & 0xffL) : (long)(((ulong)lane >> sh) & 0xffUL);
                        U8Set(ref nlo, ref nhi, i, r);
                    }
                    return Val.MakeSimd(0, nlo, nhi);
                }
                for (int i = 0; i < 16; i++)
                {
                    long a = U8Get(lo, hi, i), b = U8Get(args[1].I, args[1].SimdHi(), i), r;
                    switch (method)
                    {
                        case "add": r = (a + b) & 0xffL; break;
                        case "sub": r = (a - b) & 0xffL; break;
                        case "mul": r = (a * b) & 0xffL; break;
                        case "sat_add": r = SatU8(a + b); break;
                        case "sat_sub": r = SatU8(a - b); break;
                        case "min": r = a < b ? a : b; break;
                        case "max": r = a > b ? a : b; break;
                        case "eq_mask": r = a == b ? 0xffL : 0; break;
                        case "lt_mask": r = a < b ? 0xffL : 0; break;
                        case "le_mask": r = a <= b ? 0xffL : 0; break;
                        case "gt_mask": r = a > b ? 0xffL : 0; break;
                        case "ge_mask": r = a >= b ? 0xffL : 0; break;
                        default: throw new InvalidOperationException("invalid u8x16 op: " + method);
                    }
                    U8Set(ref nlo, ref nhi, i, r);
                }
                return Val.MakeSimd(0, nlo, nhi);
            }

            if (kind == 1)
            {
                if (method == "wrapping_sum" || method == "sum_i64")
                {
                    long s = 0;
                    for (int i = 0; i < 4; i++)
                    {
                        long lane = I32Get(lo, hi, i);
                        s = method == "wrapping_sum" ? (((unchecked(s + lane) & 0xffffffffL) << 32) >> 32) : unchecked(s + lane);
                    }
                    return Val.MakeInt(s);
                }
                long nlo = 0, nhi = 0;
                if (method == "neg")
                {
                    for (int i = 0; i < 4; i++) I32Set(ref nlo, ref nhi, i, unchecked(0 - I32Get(lo, hi, i)));
                    return Val.MakeSimd(1, nlo, nhi);
                }
                if (method == "shl" || method == "shr" || method == "ushr")
                {
                    int sh = (int)(args[1].I & 31);
                    for (int i = 0; i < 4; i++)
                    {
                        long lane = I32Get(lo, hi, i);
                        long r = method == "shl" ? unchecked(lane << sh) : method == "shr" ? (lane >> sh) : (long)((ulong)(lane & 0xffffffffL) >> sh);
                        I32Set(ref nlo, ref nhi, i, r);
                    }
                    return Val.MakeSimd(1, nlo, nhi);
                }
                for (int i = 0; i < 4; i++)
                {
                    long a = I32Get(lo, hi, i), b = I32Get(args[1].I, args[1].SimdHi(), i), r;
                    switch (method)
                    {
                        case "add": r = unchecked(a + b); break;
                        case "sub": r = unchecked(a - b); break;
                        case "mul": r = unchecked(a * b); break;
                        case "sat_add": r = SatI32(a + b); break;
                        case "sat_sub": r = SatI32(a - b); break;
                        case "min": r = a < b ? a : b; break;
                        case "max": r = a > b ? a : b; break;
                        case "eq_mask": r = a == b ? -1L : 0; break;
                        case "lt_mask": r = a < b ? -1L : 0; break;
                        case "le_mask": r = a <= b ? -1L : 0; break;
                        case "gt_mask": r = a > b ? -1L : 0; break;
                        case "ge_mask": r = a >= b ? -1L : 0; break;
                        default: throw new InvalidOperationException("invalid i32x4 op: " + method);
                    }
                    I32Set(ref nlo, ref nhi, i, r);
                }
                return Val.MakeSimd(1, nlo, nhi);
            }

            if (kind == 2)
            {
                if (method == "wrapping_sum") return Val.MakeInt(unchecked(lo + hi));
                if (method == "neg") return Val.MakeSimd(2, unchecked(0 - lo), unchecked(0 - hi));
                if (method == "shl" || method == "shr" || method == "ushr")
                {
                    int sh = (int)(args[1].I & 63);
                    if (method == "shl") return Val.MakeSimd(2, unchecked(lo << sh), unchecked(hi << sh));
                    if (method == "shr") return Val.MakeSimd(2, lo >> sh, hi >> sh);
                    return Val.MakeSimd(2, unchecked((long)((ulong)lo >> sh)), unchecked((long)((ulong)hi >> sh)));
                }
                long rlo = args[1].I, rhi = args[1].SimdHi();
                switch (method)
                {
                    case "add": return Val.MakeSimd(2, unchecked(lo + rlo), unchecked(hi + rhi));
                    case "sub": return Val.MakeSimd(2, unchecked(lo - rlo), unchecked(hi - rhi));
                    case "mul": return Val.MakeSimd(2, unchecked(lo * rlo), unchecked(hi * rhi));
                    case "eq_mask": return Val.MakeSimd(2, lo == rlo ? -1L : 0, hi == rhi ? -1L : 0);
                    case "lt_mask": return Val.MakeSimd(2, lo < rlo ? -1L : 0, hi < rhi ? -1L : 0);
                    case "le_mask": return Val.MakeSimd(2, lo <= rlo ? -1L : 0, hi <= rhi ? -1L : 0);
                    case "gt_mask": return Val.MakeSimd(2, lo > rlo ? -1L : 0, hi > rhi ? -1L : 0);
                    case "ge_mask": return Val.MakeSimd(2, lo >= rlo ? -1L : 0, hi >= rhi ? -1L : 0);
                    default: throw new InvalidOperationException("invalid i64x2 op: " + method);
                }
            }

            // kind == 3 (F64x2)
            switch (method)
            {
                case "sum": return ScalarOps.Binary(at, "+", ScalarOps.FloatFromBits(lo), ScalarOps.FloatFromBits(hi), out err);
                case "neg": return Val.MakeSimd(3, lo ^ NegZeroBits, hi ^ NegZeroBits);
                case "abs": return Val.MakeSimd(3, lo & 0x7fffffffffffffffL, hi & 0x7fffffffffffffffL);
                case "sqrt": return Val.MakeSimd(3, SqrtF64Bits(lo), SqrtF64Bits(hi));
            }
            if (method == "eq_mask" || method == "lt_mask" || method == "le_mask" || method == "gt_mask" || method == "ge_mask")
            {
                long c0 = F64Cmp(at, method, lo, args[1].I, out err);
                long c1 = F64Cmp(at, method, hi, args[1].SimdHi(), out err);
                return Val.MakeSimd(2, c0, c1);
            }
            long b0 = F64Bin(at, method, lo, args[1].I, out err);
            long b1 = F64Bin(at, method, hi, args[1].SimdHi(), out err);
            return Val.MakeSimd(3, b0, b1);
        }
    }
}

namespace Keel.Clr
{
    internal static class KeyOps
    {
        public const long FnvOffset = unchecked((long)0xcbf29ce484222325UL);
        private const long FnvPrime = 0x100000001b3L;

        public static long WriteByte(long h, long b)
        {
            return unchecked((h ^ (b & 255L)) * FnvPrime);
        }

        public static long WriteWord(long h, long n)
        {
            long state = h;
            for (int sh = 0; sh < 64; sh += 8)
                state = WriteByte(state, (long)((ulong)n >> sh));
            return state;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static long WriteInt(long h, long n)
        {
            long s = unchecked((h ^ 3L) * FnvPrime);
            ulong u = (ulong)n;
            s = unchecked((s ^ (long)(u & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 8) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 16) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 24) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 32) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 40) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 48) & 255UL)) * FnvPrime);
            s = unchecked((s ^ (long)((u >> 56) & 255UL)) * FnvPrime);
            return s;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static long HashString(long h, string s)
        {
            int n = s.Length;
            bool ascii = true;
            for (int i = 0; i < n; i++)
            {
                if (s[i] >= 0x80) { ascii = false; break; }
            }
            if (ascii)
            {
                long state = WriteWord(WriteByte(h, 0x53L), (long)n);
                for (int i = 0; i < n; i++)
                    state = unchecked((state ^ (long)s[i]) * FnvPrime);
                return state;
            }
            return HashStringUtf8Slow(h, s);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private static long HashStringUtf8Slow(long h, string s)
        {
            int byteLen = ScalarOps.StrictUtf8.GetByteCount(s);
            long state = WriteWord(WriteByte(h, 0x53L), (long)byteLen);
            int n = s.Length;
            for (int i = 0; i < n; i++)
            {
                int c = s[i];
                if (c < 0x80)
                {
                    state = unchecked((state ^ (long)c) * FnvPrime);
                }
                else if (c < 0x800)
                {
                    state = unchecked((state ^ (long)(0xc0 | (c >> 6))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | (c & 0x3f))) * FnvPrime);
                }
                else if (c >= 0xd800 && c <= 0xdbff && i + 1 < n)
                {
                    int lo = s[++i];
                    int cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
                    state = unchecked((state ^ (long)(0xf0 | (cp >> 18))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | ((cp >> 12) & 0x3f))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | ((cp >> 6) & 0x3f))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | (cp & 0x3f))) * FnvPrime);
                }
                else
                {
                    state = unchecked((state ^ (long)(0xe0 | (c >> 12))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | ((c >> 6) & 0x3f))) * FnvPrime);
                    state = unchecked((state ^ (long)(0x80 | (c & 0x3f))) * FnvPrime);
                }
            }
            return state;
        }

        public static long WriteBytes(long h, long tag, byte[] data)
        {
            long state = WriteWord(WriteByte(h, tag), data.Length);
            for (int i = 0; i < data.Length; i++) state = WriteByte(state, data[i]);
            return state;
        }

        public static long WriteView(long h, byte[] data) { return WriteBytes(h, 0x42, data); }

        public static long Hash(Rt rt, int depth, Span at, long h, Val key, out Failure err)
        {
            err = null;
            switch (key.Kind)
            {
                case ValKind.Unit: return WriteByte(h, 1);
                case ValKind.Bool: return WriteByte(WriteByte(h, 2), key.B ? 1 : 0);
                case ValKind.Int: return WriteInt(h, key.I);
                case ValKind.Rune: return WriteWord(WriteByte(h, 5), key.TagInt);
                case ValKind.String: return HashString(h, key.S);
                case ValKind.Bytes: return WriteView(h, key.RawBytes());
                case ValKind.Simd:
                    if (key.TagInt == 3) throw new InvalidOperationException("F64x2 has no inherent Hashable");
                    return WriteWord(WriteWord(WriteByte(h, 0x30 + key.TagInt), key.I), key.SimdHi());
                case ValKind.Tuple:
                    if (key.PKind == 5 || key.PKind == 8)
                    {
                        long s2 = WriteWord(WriteByte(h, 0x18), 2L);
                        return WriteInt(WriteInt(s2, key.I), key.PayloadI64(1));
                    }
                    return SeqHashVal(rt, depth, at, h, 0x18, key, out err);
                case ValKind.List:
                    if (key.PKind == 1)
                    {
                        int n = key.TagInt;
                        long[] ia = (long[])key.Obj;
                        long s = WriteWord(WriteByte(h, 0x14), n);
                        for (int i = 0; i < n; i++) s = WriteInt(s, ia[i]);
                        return s;
                    }
                    return SeqHashArr(rt, depth, at, h, 0x14, key.SnapshotBoxedList(), out err);
                case ValKind.Variant:
                    {
                        string kOwner = key.VarOwner(), kTag = key.S;
                        if (kOwner == "Option" && kTag == "None") return WriteByte(h, 0x10);
                        if (kOwner == "Option" && kTag == "Some")
                            return key.PKind == 2 ? WriteInt(WriteByte(h, 0x11), key.I) : Hash(rt, depth, at, WriteByte(h, 0x11), key.PayloadVal(0), out err);
                        if (kOwner == "Result" && kTag == "Ok")
                            return key.PKind == 2 ? WriteInt(WriteByte(h, 0x12), key.I) : Hash(rt, depth, at, WriteByte(h, 0x12), key.PayloadVal(0), out err);
                        if (kOwner == "Result" && kTag == "Err")
                            return key.PKind == 2 ? WriteInt(WriteByte(h, 0x13), key.I) : Hash(rt, depth, at, WriteByte(h, 0x13), key.PayloadVal(0), out err);
                        return NominalHash(rt, depth, at, h, kOwner, key, out err);
                    }
                case ValKind.Record:
                    return NominalHash(rt, depth, at, h, key.S, key, out err);
                case ValKind.Map:
                    return TableHash(rt, depth, at, h, (Table)key.Obj, true, out err);
                case ValKind.Set:
                    return TableHash(rt, depth, at, h, (Table)key.Obj, false, out err);
                default:
                    throw new InvalidOperationException("value has no inherent Hashable: " + key.Kind);
            }
        }

        private static long SeqHashVal(Rt rt, int depth, Span at, long h, long tag, Val tup, out Failure err)
        {
            err = null;
            int n = tup.ArityCount();
            long state = WriteWord(WriteByte(h, tag), n);
            for (int i = 0; i < n; i++)
            {
                state = Hash(rt, depth, at, state, tup.PayloadVal(i), out err);
                if (err != null) return 0;
            }
            return state;
        }

        private static long SeqHashArr(Rt rt, int depth, Span at, long h, long tag, List<Val> xs, out Failure err)
        {
            err = null;
            long state = WriteWord(WriteByte(h, tag), xs.Count);
            for (int i = 0; i < xs.Count; i++)
            {
                state = Hash(rt, depth, at, state, xs[i], out err);
                if (err != null) return 0;
            }
            return state;
        }

        private static long TableHash(Rt rt, int depth, Span at, long h, Table t, bool isMap, out Failure err)
        {
            err = null;
            long sum = 0;
            TableNode[] nodes = t.Nodes;
            for (int cur = t.OrderHead; cur >= 0; cur = nodes[cur].OrderNext)
            {
                ref TableNode e = ref nodes[cur];
                long entry = isMap
                    ? (e.Item == null ? WriteInt(WriteWord(FnvOffset, e.Hash), e.ItemI64) : Hash(rt, depth, at, WriteWord(FnvOffset, e.Hash), e.Item, out err))
                    : e.Hash;
                if (err != null) return 0;
                sum = unchecked(sum + entry);
            }
            return WriteWord(WriteWord(WriteByte(h, isMap ? 0x16 : 0x15), t.Count), sum);
        }

        private static long NominalHash(Rt rt, int depth, Span at, long h, string owner, Val key, out Failure err)
        {
            Val hs = Val.MakeHashState(h);
            rt.ApplyPure(depth, at, owner + ".hash", new Val[] { key, hs }, out err);
            if (err != null) return 0;
            return ((Box<long>)hs.Obj).Value;
        }

        private static bool NominalEq(Rt rt, int depth, Span at, string owner, Val a, Val b, out Failure err)
        {
            Val res = rt.ApplyPure(depth, at, owner + ".eq", new Val[] { a, b }, out err);
            if (err != null) return false;
            return res.B;
        }

        public static bool Compare(Rt rt, int depth, Span at, bool asKey, Val a, Val b, out Failure err)
        {
            err = null;
            if (a.Kind == ValKind.NaN || b.Kind == ValKind.NaN) return false;
            if (a.Kind != b.Kind) return false;
            switch (a.Kind)
            {
                case ValKind.Unit: return true;
                case ValKind.Bool: return a.B == b.B;
                case ValKind.Int: return a.I == b.I;
                case ValKind.Float: return a.FloatVal() == b.FloatVal();
                case ValKind.Rune: return a.TagInt == b.TagInt;
                case ValKind.String: return string.Equals(a.S, b.S, StringComparison.Ordinal);
                case ValKind.Bytes:
                    {
                        byte[] ar = a.RawBytes(), br = b.RawBytes();
                        if (ar.Length != br.Length) return false;
                        for (int i = 0; i < ar.Length; i++) if (ar[i] != br[i]) return false;
                        return true;
                    }
                case ValKind.Simd:
                    if (a.TagInt != b.TagInt) return false;
                    if (a.TagInt == 3) return SimdOps.F64EqBits(a.I, b.I) && SimdOps.F64EqBits(a.SimdHi(), b.SimdHi());
                    return a.I == b.I && a.SimdHi() == b.SimdHi();
                case ValKind.Range: return a.I == b.I && a.RangeHi() == b.RangeHi() && a.B == b.B;
                case ValKind.Failure:
                    {
                        Failure x = (Failure)a.Obj, y = (Failure)b.Obj;
                        if (x.Primary != y.Primary || x.Suppressed.Count != y.Suppressed.Count) return false;
                        for (int i = 0; i < x.Suppressed.Count; i++)
                            if (x.Suppressed[i].Message != y.Suppressed[i].Message) return false;
                        return true;
                    }
                case ValKind.Tuple:
                    if ((a.PKind == 5 || a.PKind == 8) && (b.PKind == 5 || b.PKind == 8)) return a.I == b.I && a.PayloadI64(1) == b.PayloadI64(1);
                    return SeqEqVal(rt, depth, at, asKey, a, b, out err);
                case ValKind.List:
                    if (a.PKind == 1 && b.PKind == 1)
                    {
                        if (a.TagInt != b.TagInt) return false;
                        long[] xa = (long[])a.Obj, ya = (long[])b.Obj;
                        for (int i = 0; i < a.TagInt; i++) if (xa[i] != ya[i]) return false;
                        return true;
                    }
                    return SeqEqList(rt, depth, at, asKey, a, b, out err);
                case ValKind.Set: return TablesEq(rt, depth, at, asKey, false, (Table)a.Obj, (Table)b.Obj, out err);
                case ValKind.Map: return TablesEq(rt, depth, at, asKey, true, (Table)a.Obj, (Table)b.Obj, out err);
                case ValKind.Variant:
                    {
                        string aOwner = a.VarOwner(), bOwner = b.VarOwner();
                        if (!string.Equals(aOwner, bOwner, StringComparison.Ordinal)) return false;
                        if (asKey && aOwner != "Option" && aOwner != "Result") return NominalEq(rt, depth, at, aOwner, a, b, out err);
                        if (!string.Equals(a.S, b.S, StringComparison.Ordinal)) return false;
                        if (a.PKind == 2 && b.PKind == 2) return a.I == b.I;
                        return SeqEqVal(rt, depth, at, asKey, a, b, out err);
                    }
                case ValKind.Record:
                    if (!string.Equals(a.S, b.S, StringComparison.Ordinal)) return false;
                    if (asKey && a.S != "Option" && a.S != "Result") return NominalEq(rt, depth, at, a.S, a, b, out err);
                    {
                        string[] an = a.RecordNames(), bn = b.RecordNames();
                        if (an.Length != bn.Length) return false;
                        Val[] av = a.RecordVals(), bv = b.RecordVals();
                        for (int i = 0; i < an.Length; i++)
                        {
                            if (an[i] != bn[i]) return false;
                            if (!Compare(rt, depth, at, asKey, av[i], bv[i], out err) || err != null) return false;
                        }
                        return true;
                    }
                default: return false;
            }
        }

        private static bool SeqEqVal(Rt rt, int depth, Span at, bool asKey, Val a, Val b, out Failure err)
        {
            err = null;
            int na = a.ArityCount();
            if (na != b.ArityCount()) return false;
            for (int i = 0; i < na; i++)
            {
                if (!Compare(rt, depth, at, asKey, a.PayloadVal(i), b.PayloadVal(i), out err) || err != null) return false;
            }
            return true;
        }

        private static bool SeqEqList(Rt rt, int depth, Span at, bool asKey, Val a, Val b, out Failure err)
        {
            err = null;
            int na = a.ListLen();
            if (na != b.ListLen()) return false;
            for (int i = 0; i < na; i++)
            {
                if (!Compare(rt, depth, at, asKey, a.ListGetVal(i), b.ListGetVal(i), out err) || err != null) return false;
            }
            return true;
        }

        private static bool TablesEq(Rt rt, int depth, Span at, bool asKey, bool values, Table x, Table y, out Failure err)
        {
            err = null;
            if (x.Count != y.Count) return false;
            TableNode[] xNodes = x.Nodes;
            TableNode[] yNodes = y.Nodes;
            for (int cur = x.OrderHead; cur >= 0; cur = xNodes[cur].OrderNext)
            {
                ref TableNode e = ref xNodes[cur];
                int other = e.Key == null
                    ? LookupI64(y, e.Hash, e.KeyI64)
                    : Lookup(rt, depth, at, y, e.Hash, e.Key, out err);
                if (err != null) return false;
                if (other < 0) return false;
                if (values)
                {
                    ref TableNode o = ref yNodes[other];
                    if (e.Item == null || o.Item == null)
                    {
                        if (e.Item != null || o.Item != null || e.ItemI64 != o.ItemI64) return false;
                    }
                    else if (!Compare(rt, depth, at, asKey, e.Item, o.Item, out err) || err != null) return false;
                }
            }
            return true;
        }

        public static int Lookup(Rt rt, int depth, Span at, Table t, long h, Val key, out Failure err)
        {
            err = null;
            if (key.Kind == ValKind.Int) return LookupI64(t, h, key.I);
            if (key.Kind == ValKind.String) return LookupStr(t, h, key.S);
            int cur = t.FirstInBucket(h);
            TableNode[] nodes = t.Nodes;
            while (cur >= 0)
            {
                ref TableNode n = ref nodes[cur];
                if (n.Hash == h && n.Key != null)
                {
                    if (Compare(rt, depth, at, true, n.Key, key, out err)) return cur;
                    if (err != null) return -1;
                }
                cur = n.BucketNext;
            }
            return -1;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static int LookupStr(Table t, long h, string s)
        {
            int[] b = t.Buckets;
            if (b == null) return -1;
            TableNode[] nodes = t.Nodes;
            int cur = b[(int)h & (b.Length - 1)];
            while (cur >= 0)
            {
                ref TableNode n = ref nodes[cur];
                if (n.Hash == h && n.Key != null && n.Key.Kind == ValKind.String && string.Equals(n.Key.S, s, StringComparison.Ordinal))
                    return cur;
                cur = n.BucketNext;
            }
            return -1;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static int LookupI64(Table t, long h, long k)
        {
            int[] b = t.Buckets;
            if (b == null) return -1;
            TableNode[] nodes = t.Nodes;
            int cur = b[(int)h & (b.Length - 1)];
            while (cur >= 0)
            {
                ref TableNode n = ref nodes[cur];
                if (n.Key == null && n.KeyI64 == k) return cur;
                cur = n.BucketNext;
            }
            return -1;
        }

        public static Val Member(Rt rt, int depth, Span at, Table t, bool isMap, string op, Val[] args, out bool changed, out Failure err)
        {
            changed = false;
            Val key = args[0];
            long h = Hash(rt, depth, at, FnvOffset, key, out err);
            if (err != null) return null;
            int found = Lookup(rt, depth, at, t, h, key, out err);
            if (err != null) return null;
            bool present = found >= 0;
            Val prev = present && op != "insert_discard" ? t.Nodes[found].SomeItemVal() : Val.NoneVal;
            switch (op)
            {
                case "get": return prev;
                case "contains": return Val.MakeBool(present);
                case "insert_discard":
                case "insert":
                    if (isMap)
                    {
                        if (!present) t.Add(h, key, args[1]); else t.ReplaceAt(found, args[1]);
                        changed = true;
                        return prev;
                    }
                    if (!present) { t.Add(h, key, Val.Unit); changed = true; }
                    return Val.MakeBool(!present);
                case "remove":
                    if (present) { t.RemoveAt(found); changed = true; }
                    return isMap ? prev : Val.MakeBool(present);
                default: throw new InvalidOperationException("invalid table op: " + op);
            }
        }
    }

    internal static class ColOps
    {
        [MethodImpl((MethodImplOptions)256)]
        public static Val Contents(Val recv)
        {
            if (recv.Kind == ValKind.Mutable) return ((MutCol)recv.Obj).Content;
            if (recv.Kind == ValKind.ByteBuilder)
            {
                if (((ByteBuf)recv.Obj).Frozen) ByteBuf.ThrowFrozen();
                return recv;
            }
            if (recv.Kind == ValKind.Builder)
            {
                Val v = ((Box<Val>)recv.Obj).Value;
                if (v == null) ByteBuf.ThrowFrozen();
                return v;
            }
            return recv;
        }

        public static Val Create(string tyCode)
        {
            switch (tyCode)
            {
                case "bytes": return Val.MakeBytes(new byte[0]);
                case "list": return Val.MakeList(new List<Val>());
                case "list_i64": return Val.MakeListI64(8);
                case "list_f64": return Val.MakeListF64(8);
                case "mut_list": return Val.MakeMutable(Val.MakeList(new List<Val>()));
                case "mut_list_i64": return Val.MakeMutable(Val.MakeListI64(8));
                case "mut_list_f64": return Val.MakeMutable(Val.MakeListF64(8));
                case "set": return Val.MakeSet(new Table());
                case "mut_set": return Val.MakeMutable(Val.MakeSet(new Table()));
                case "map": return Val.MakeMap(new Table());
                case "mut_map": return Val.MakeMutable(Val.MakeMap(new Table()));
                default: throw new InvalidOperationException("invalid collection type: " + tyCode);
            }
        }

        public static Val CreateBuilder(string tyCode, Val[] args)
        {
            switch (tyCode)
            {
                case "builder_bytes": return Val.MakeByteBuilder();
                case "builder_list": return Val.MakeBuilder(Val.MakeList(new List<Val>()));
                case "builder_list_i64": return Val.MakeBuilder(Val.MakeListI64(8));
                case "builder_list_f64": return Val.MakeBuilder(Val.MakeListF64(8));
                case "builder_set": return Val.MakeBuilder(Val.MakeSet(new Table()));
                case "builder_map": return Val.MakeBuilder(Val.MakeMap(new Table()));
                case "builder_record": return Val.MakeBuilder(args[0]);
                default: throw new InvalidOperationException("invalid builder type: " + tyCode);
            }
        }

        public static Val Freeze(Val recv)
        {
            if (recv.Kind == ValKind.ByteBuilder)
                return Val.MakeBytes(((ByteBuf)recv.Obj).Freeze());
            Box<Val> b = (Box<Val>)recv.Obj;
            Val x = b.Value;
            if (x == null) ByteBuf.ThrowFrozen();
            b.Value = null;
            if (x.Kind == ValKind.ByteBuilder) return Val.MakeBytes(((ByteBuf)x.Obj).Freeze());
            return x;
        }

        [MethodImpl((MethodImplOptions)256)]
        public static byte[] AsView(Val recv)
        {
            Val c = Contents(recv);
            if (c.Kind == ValKind.Bytes || c.Kind == ValKind.Slice) return c.RawBytes();
            if (c.Kind == ValKind.ByteBuilder) return ((ByteBuf)c.Obj).ToArrayCopy();
            throw new InvalidOperationException("expected byte view");
        }

        public static long LengthOf(Val x)
        {
            switch (x.Kind)
            {
                case ValKind.List: return x.ListLen();
                case ValKind.Set:
                case ValKind.Map: return ((Table)x.Obj).Count;
                case ValKind.Bytes:
                case ValKind.Slice: return x.RawBytes().Length;
                case ValKind.ByteBuilder: return ((ByteBuf)x.Obj).Len;
                default: throw new InvalidOperationException("invalid len target");
            }
        }

        public static Val FieldGet(Span at, string name, Val recv, out Failure err)
        {
            err = null;
            Val c = Contents(recv);
            if (c.Kind == ValKind.Record)
            {
                string[] names = c.RecordNames();
                Val[] rv = c.RecordVals();
                for (int i = 0; i < names.Length; i++)
                    if (names[i] == name) return rv[i];
                throw new InvalidOperationException("unknown field " + name);
            }
            if (c.Kind == ValKind.Class)
            {
                string[] names = c.ClassInfo().Names;
                for (int i = 0; i < names.Length; i++)
                    if (names[i] == name) return c.GetClassField(i);
                throw new InvalidOperationException("unknown field " + name);
            }
            if (c.Kind == ValKind.Failure)
            {
                Failure f = (Failure)c.Obj;
                if (name == "primary") return Val.MakeString(f.Primary);
                if (name == "suppressed")
                {
                    List<Val> ls = new List<Val>(f.Suppressed.Count);
                    for (int i = 0; i < f.Suppressed.Count; i++) ls.Add(Val.MakeString(f.Suppressed[i].Message));
                    return Val.MakeList(ls);
                }
            }
            if (c.Kind == ValKind.Range)
            {
                long rhi = c.RangeHi();
                if (name == "start") return Val.MakeInt(c.I);
                if (name == "stop") return Val.MakeInt(rhi);
                if (name == "inclusive") return Val.MakeBool(c.B);
                if (name == "len")
                {
                    if (rhi < c.I) { err = Failure.Simple(at, "range length overflow"); return null; }
                    long diff;
                    if (!ScalarOps.CheckedSub(rhi, c.I, out diff)) { err = Failure.Simple(at, "range length overflow"); return null; }
                    if (c.B)
                    {
                        long len;
                        if (!ScalarOps.CheckedAdd(diff, 1, out len)) { err = Failure.Simple(at, "range length overflow"); return null; }
                        return Val.MakeInt(len);
                    }
                    return Val.MakeInt(diff);
                }
            }
            if (name == "len") return Val.MakeInt(LengthOf(c));
            throw new InvalidOperationException("invalid field_get: " + name);
        }

        public static void FieldSet(string name, Val recv, Val val)
        {
            if (recv.Kind == ValKind.Builder)
            {
                Box<Val> b = (Box<Val>)recv.Obj;
                Val rec = b.Value;
                if (rec == null || rec.Kind != ValKind.Record) throw new InvalidOperationException("invalid builder field_set");
                string[] names = rec.RecordNames();
                Val[] next = (Val[])rec.RecordVals().Clone();
                for (int i = 0; i < names.Length; i++) if (names[i] == name) { next[i] = val; break; }
                b.Value = Val.MakeRecord(rec.S, names, next);
                return;
            }
            if (recv.Kind == ValKind.Class)
            {
                string[] names = recv.ClassInfo().Names;
                for (int i = 0; i < names.Length; i++) if (names[i] == name) { recv.SetClassFieldObj(i, val); return; }
            }
            throw new InvalidOperationException("invalid field_set: " + name);
        }

        public static int CheckIndex(Span at, int n, long i, out Failure err)
        {
            err = null;
            if (i < 0 || i >= n) { err = Failure.Simple(at, "index out of bounds"); return -1; }
            return (int)i;
        }

        public static int CheckStop(Span at, int n, long a, long b, bool incl, out Failure err)
        {
            err = null;
            if (a < 0 || a > b || b > n || (incl && b == n))
            {
                err = Failure.Simple(at, "slice range out of bounds");
                return -1;
            }
            return (int)(incl ? b + 1 : b);
        }

        public static byte[] SliceBytes(Span at, byte[] view, long a, long b, bool incl, out Failure err)
        {
            int end = CheckStop(at, view.Length, a, b, incl, out err);
            if (err != null) return null;
            byte[] res = new byte[end - (int)a];
            Array.Copy(view, (int)a, res, 0, res.Length);
            return res;
        }

        public static Val Subscript(Span at, Val recv, Val sub, out Failure err)
        {
            err = null;
            Val c = Contents(recv);
            if (c.Kind == ValKind.List)
            {
                int sz = c.ListLen();
                if (sub.Kind == ValKind.Int)
                {
                    int idx = CheckIndex(at, sz, sub.I, out err);
                    return err != null ? null : c.ListGetVal(idx);
                }
                if (sub.Kind == ValKind.Range)
                {
                    int end = CheckStop(at, sz, sub.I, sub.RangeHi(), sub.B, out err);
                    if (err != null) return null;
                    List<Val> res = new List<Val>(end - (int)sub.I);
                    for (int i = (int)sub.I; i < end; i++) res.Add(c.ListGetVal(i));
                    return Val.MakeList(res);
                }
            }
            if (c.Kind == ValKind.Bytes)
            {
                byte[] raw = c.RawBytes();
                if (sub.Kind == ValKind.Int)
                {
                    int idx = CheckIndex(at, raw.Length, sub.I, out err);
                    return err != null ? null : Val.MakeInt(raw[idx]);
                }
                if (sub.Kind == ValKind.Range)
                {
                    byte[] s = SliceBytes(at, raw, sub.I, sub.RangeHi(), sub.B, out err);
                    return err != null ? null : Val.MakeBytes(s);
                }
            }
            throw new InvalidOperationException("invalid Index");
        }

        private static Val DecodeRunes(string s, bool spans)
        {
            byte[] data = ScalarOps.StrictUtf8.GetBytes(s);
            List<Val> res = new List<Val>();
            int i = 0;
            while (i < data.Length)
            {
                int b = data[i];
                int w = b < 0x80 ? 1 : b < 0xe0 ? 2 : b < 0xf0 ? 3 : 4;
                int end = i + w;
                int cp = w == 1 ? b : (b & (0x7f >> w));
                for (int j = i + 1; j < end; j++) cp = (cp << 6) | (data[j] & 63);
                Val r = Val.MakeRune(cp);
                res.Add(spans ? Val.MakeTuple(new Val[] { r, Val.MakeInt(i), Val.MakeInt(end) }) : r);
                i = end;
            }
            return Val.MakeList(res);
        }

        private static int ValidByte(Span at, Val x, out Failure err)
        {
            err = null;
            if (x.I < 0 || x.I > 255) { err = Failure.Simple(at, "byte out of range"); return -1; }
            return (int)x.I;
        }

        public static Val StringOp(Span at, string op, Val[] args, out Failure err)
        {
            err = null;
            if (op == "empty") return Val.MakeBytes(new byte[0]);
            Val recv = Contents(args[0]);
            switch (op)
            {
                case "from_string":
                case "bytes": return Val.MakeBytes(ScalarOps.StrictUtf8.GetBytes(recv.S));
                case "byte_len": return Val.MakeInt(ScalarOps.StrictUtf8.GetByteCount(recv.S));
                case "concat": return Val.MakeString(recv.S + args[1].S);
                case "runes": return DecodeRunes(recv.S, false);
                case "rune_spans": return DecodeRunes(recv.S, true);
                case "to_string":
                    return Rt.BytesToStringFast(recv);
                case "len": return Val.MakeInt(LengthOf(recv));
                case "byte_at":
                    {
                        byte[] view = AsView(recv);
                        int idx = CheckIndex(at, view.Length, args[1].I, out err);
                        return err != null ? null : Val.MakeInt(view[idx]);
                    }
                case "push_byte":
                    {
                        int bv = ValidByte(at, args[1], out err);
                        if (err != null) return null;
                        ((ByteBuf)recv.Obj).PushByte((byte)bv);
                        return Val.Unit;
                    }
                case "set_byte":
                    {
                        int bv = ValidByte(at, args[2], out err);
                        if (err != null) return null;
                        ByteBuf buf = (ByteBuf)recv.Obj;
                        int idx = CheckIndex(at, buf.Len, args[1].I, out err);
                        if (err != null) return null;
                        buf.Data[idx] = (byte)bv;
                        return Val.Unit;
                    }
                case "push_string":
                    ((ByteBuf)recv.Obj).PushString(args[1].S);
                    return Val.Unit;
                case "push_slice":
                    ((ByteBuf)recv.Obj).PushBytes(AsView(args[1]));
                    return Val.Unit;
                default: throw new InvalidOperationException("invalid string op: " + op);
            }
        }

        public static void Changed(Val recv)
        {
            if (recv.Kind == ValKind.Mutable) ((MutCol)recv.Obj).Version++;
        }

        public static Val Member(Rt rt, int depth, Span at, string op, Val[] args, out Failure err)
        {
            err = null;
            if (args.Length == 0) return StringOp(at, op, args, out err);
            Val recv = args[0];
            Val c = Contents(recv);
            if (op == "len") return Val.MakeInt(LengthOf(c));
            if (c.Kind == ValKind.List)
            {
                switch (op)
                {
                    case "get":
                        {
                            long idx = args[1].I;
                            return (idx < 0 || idx >= c.ListLen()) ? Val.NoneVal : Val.Some(c.ListGetVal((int)idx));
                        }
                    case "join":
                        {
                            int sz = c.ListLen();
                            string[] parts = new string[sz];
                            for (int i = 0; i < sz; i++) parts[i] = c.ListGetVal(i).S;
                            return Val.MakeString(string.Join(args[1].S, parts));
                        }
                    case "push":
                        c.ListPushVal(args[1]); Changed(recv); return Val.Unit;
                    case "pop":
                        {
                            Val last = c.ListPopVal();
                            if (last == null) return Val.NoneVal;
                            Changed(recv);
                            return Val.Some(last);
                        }
                    case "set":
                        {
                            int idx = CheckIndex(at, c.ListLen(), args[1].I, out err);
                            if (err != null) return null;
                            c.ListSetVal(idx, args[2]);
                            Changed(recv);
                            return Val.Unit;
                        }
                    case "snapshot":
                        return c.ListCopy();
                }
            }
            if (c.Kind == ValKind.Map)
            {
                Table t = (Table)c.Obj;
                if (op == "entries") return Rt.MapEntriesFromTable(t);
                if (op == "snapshot") return Val.MakeMap(t.Clone());
                Val[] rest = SliceArgs(args);
                bool ch;
                Val r = KeyOps.Member(rt, depth, at, t, true, op, rest, out ch, out err);
                if (err == null && ch) Changed(recv);
                return r;
            }
            if (c.Kind == ValKind.Set)
            {
                Table t = (Table)c.Obj;
                if (op == "snapshot") return Val.MakeSet(t.Clone());
                Val[] rest = SliceArgs(args);
                bool ch;
                Val r = KeyOps.Member(rt, depth, at, t, false, op, rest, out ch, out err);
                if (err == null && ch) Changed(recv);
                return r;
            }
            return StringOp(at, op, args, out err);
        }

        private static Val[] SliceArgs(Val[] args)
        {
            Val[] rest = new Val[args.Length - 1];
            Array.Copy(args, 1, rest, 0, rest.Length);
            return rest;
        }
    }

    internal static class HostOps
    {
        private static readonly Stopwatch Sw = Stopwatch.StartNew();

        private static bool IsReservedEnv(string name)
        {
            if (name == null) return false;
            StringComparison cmp = Environment.OSVersion.Platform == PlatformID.Win32NT
                ? StringComparison.OrdinalIgnoreCase
                : StringComparison.Ordinal;
            return name.StartsWith("KEEL_RT_", cmp);
        }

        private static string MapIoError(Exception ex)
        {
            if (ex is FileNotFoundException || ex is DirectoryNotFoundException) return "missing";
            if (ex is UnauthorizedAccessException) return "denied";
            if (ex is DecoderFallbackException || ex is EncoderFallbackException) return "invalid UTF-8";
            return "io error";
        }

        private static byte[] ReadAllBytesFast(string path)
        {
            using (SafeFileHandle h = File.OpenHandle(path, FileMode.Open, FileAccess.Read, FileShare.Read, FileOptions.SequentialScan))
            {
                long len64 = RandomAccess.GetLength(h);
                if (len64 == 0L) return Val.EmptyBytes;
                int len = checked((int)len64);
                byte[] buf = GC.AllocateUninitializedArray<byte>(len);
                int off = 0;
                while (off < len)
                {
                    int n = RandomAccess.Read(h, buf.AsSpan(off), off);
                    if (n == 0) break;
                    off += n;
                }
                if (off == len) return buf;
                byte[] exact = GC.AllocateUninitializedArray<byte>(off);
                Buffer.BlockCopy(buf, 0, exact, 0, off);
                return exact;
            }
        }

        private static void WriteAllBytesFast(string path, ReadOnlySpan<byte> data)
        {
            using (SafeFileHandle h = File.OpenHandle(path, FileMode.Create, FileAccess.Write, FileShare.None, FileOptions.None))
            {
                if (data.Length > 0) RandomAccess.Write(h, data, 0);
            }
        }

        public static Val Exec(string op, Val[] xs)
        {
            try
            {
                switch (op)
                {
                    case "println":
                        {
                            byte[] raw = ScalarOps.StrictUtf8.GetBytes(xs[0].S + "\n");
                            Stream stdout = Console.OpenStandardOutput();
                            stdout.Write(raw, 0, raw.Length);
                            stdout.Flush();
                            return Val.Ok(Val.Unit);
                        }
                    case "eprintln":
                        {
                            byte[] raw = ScalarOps.StrictUtf8.GetBytes(xs[0].S + "\n");
                            Stream stderr = Console.OpenStandardError();
                            stderr.Write(raw, 0, raw.Length);
                            stderr.Flush();
                            return Val.Ok(Val.Unit);
                        }
                    case "write_stdout_bytes":
                        {
                            byte[] raw = xs[0].RawBytes();
                            Stream stdout = Console.OpenStandardOutput();
                            stdout.Write(raw, 0, raw.Length);
                            stdout.Flush();
                            return Val.Ok(Val.Unit);
                        }
                    case "read_stdin":
                        using (MemoryStream ms = new MemoryStream())
                        {
                            Console.OpenStandardInput().CopyTo(ms);
                            return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(ms.ToArray())));
                        }
                    case "read_file":
                        return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(ReadAllBytesFast(xs[0].S))));
                    case "write_file":
                        WriteAllBytesFast(xs[0].S, ScalarOps.StrictUtf8.GetBytes(xs[1].S));
                        return Val.Ok(Val.Unit);
                    case "read_file_bytes":
                        return Val.Ok(Val.MakeBytes(ReadAllBytesFast(xs[0].S)));
                    case "write_file_bytes":
                        WriteAllBytesFast(xs[0].S, xs[1].RawBytes());
                        return Val.Ok(Val.Unit);
                    case "create_file_excl":
                        using (SafeFileHandle h = File.OpenHandle(xs[0].S, FileMode.CreateNew, FileAccess.Write, FileShare.None, FileOptions.None))
                        {
                            byte[] raw = xs[1].RawBytes();
                            if (raw.Length > 0) RandomAccess.Write(h, raw, 0);
                        }
                        return Val.Ok(Val.Unit);
                    case "realpath":
                        return Val.Ok(Val.MakeString(Path.GetFullPath(xs[0].S)));
                    case "executable_path":
                        return Val.Ok(Val.MakeString(Process.GetCurrentProcess().MainModule.FileName));
                    case "platform":
                        {
                            string os = Environment.OSVersion.Platform == PlatformID.Win32NT ? "windows" :
                                (Environment.OSVersion.Platform == PlatformID.MacOSX ? "macos" : "linux");
                            string arch = Environment.Is64BitProcess ? "x86_64" : "x86";
                            return Val.MakeTuple(new Val[] { Val.MakeString(os), Val.MakeString(arch) });
                        }
                    case "pid":
                        return Val.MakeInt(Process.GetCurrentProcess().Id);
                    case "monotonic_ns":
                        return Val.MakeInt((long)(Sw.ElapsedTicks * (1000000000.0 / Stopwatch.Frequency)));
                    case "get_env":
                        if (IsReservedEnv(xs[0].S)) return Val.Ok(Val.NoneVal);
                        string val = Environment.GetEnvironmentVariable(xs[0].S);
                        return Val.Ok(val == null ? Val.NoneVal : Val.Some(Val.MakeString(val)));
                    case "all_env":
                        {
                            List<Val> outList = new List<Val>();
                            foreach (System.Collections.DictionaryEntry de in Environment.GetEnvironmentVariables())
                            {
                                string k = Convert.ToString(de.Key);
                                if (!IsReservedEnv(k))
                                    outList.Add(Val.MakeTuple(new Val[] { Val.MakeString(k), Val.MakeString(Convert.ToString(de.Value) ?? "") }));
                            }
                            return Val.Ok(Val.MakeList(outList));
                        }
                    case "current_dir":
                        return Val.Ok(Val.MakeString(Directory.GetCurrentDirectory()));
                    case "read_dir":
                        {
                            string[] entries = Directory.GetFileSystemEntries(xs[0].S);
                            List<string> names = new List<string>(entries.Length);
                            for (int i = 0; i < entries.Length; i++) names.Add(Path.GetFileName(entries[i]));
                            names.Sort(ScalarOps.CompareUtf8Ordinal);
                            List<Val> outList = new List<Val>(names.Count);
                            for (int i = 0; i < names.Count; i++) outList.Add(Val.MakeString(names[i]));
                            return Val.Ok(Val.MakeList(outList));
                        }
                    case "create_dir":
                        if (Directory.Exists(xs[0].S) || File.Exists(xs[0].S)) return Val.Err(Val.MakeString("exists"));
                        Directory.CreateDirectory(xs[0].S);
                        return Val.Ok(Val.Unit);
                    case "remove_dir":
                        if (!Directory.Exists(xs[0].S)) return Val.Err(Val.MakeString(File.Exists(xs[0].S) ? "not a directory" : "missing"));
                        if (Directory.GetFileSystemEntries(xs[0].S).Length > 0) return Val.Err(Val.MakeString("not empty"));
                        Directory.Delete(xs[0].S);
                        return Val.Ok(Val.Unit);
                    case "remove_file":
                        if (!File.Exists(xs[0].S)) return Val.Err(Val.MakeString("missing"));
                        File.Delete(xs[0].S);
                        return Val.Ok(Val.Unit);
                    case "rename":
                        if (!File.Exists(xs[0].S) && !Directory.Exists(xs[0].S)) return Val.Err(Val.MakeString("missing"));
                        if (File.Exists(xs[1].S)) File.Delete(xs[1].S);
                        if (File.Exists(xs[0].S)) File.Move(xs[0].S, xs[1].S); else Directory.Move(xs[0].S, xs[1].S);
                        return Val.Ok(Val.Unit);
                    case "metadata":
                        if (File.Exists(xs[0].S)) return Val.Ok(Val.MakeTuple(new Val[] { Val.MakeString("file"), Val.MakeInt(new FileInfo(xs[0].S).Length) }));
                        if (Directory.Exists(xs[0].S)) return Val.Ok(Val.MakeTuple(new Val[] { Val.MakeString("dir"), Val.MakeInt(0) }));
                        return Val.Err(Val.MakeString("missing"));
                    default:
                        return Val.Err(Val.MakeString("unsupported"));
                }
            }
            catch (IOException ex)
            {
                if (ex is FileNotFoundException || ex is DirectoryNotFoundException) return Val.Err(Val.MakeString("missing"));
                return Val.Err(Val.MakeString("io error"));
            }
            catch (Exception ex)
            {
                return Val.Err(Val.MakeString(MapIoError(ex)));
            }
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
        public Queue<int> Waiters = new Queue<int>();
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
        public Failure InterruptReason;
        public DrainState InterruptDrain;
        public Stack<Frame> Stack = new Stack<Frame>();

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public CancellationTokenSource RentCts()
        {
            CancellationTokenSource cts = IoCts;
            if (cts != null && cts.TryReset()) return cts;
            if (cts != null) { try { cts.Dispose(); } catch { } }
            cts = new CancellationTokenSource();
            IoCts = cts;
            return cts;
        }
    }

    internal readonly struct NetCompletion
    {
        public readonly int FiberId;
        public readonly int Gen;
        public readonly Val Result;
        public NetCompletion(int fid, int gen, Val res) { FiberId = fid; Gen = gen; Result = res; }
    }

    internal sealed class NetManager : IDisposable
    {
        private readonly ConcurrentDictionary<long, Socket> _sockets = new ConcurrentDictionary<long, Socket>();
        private long _nextHandle = 0;
        public readonly ConcurrentQueue<NetCompletion> Completions = new ConcurrentQueue<NetCompletion>();
        public readonly ManualResetEventSlim Signal = new ManualResetEventSlim(false);
        public int Waiting;

        // Socket APIs require the token at submission. The scheduler submits
        // one operation at a time and transfers this source only on suspension.
        public CancellationTokenSource ReadyCts = new CancellationTokenSource();

        public long AddSocket(Socket s)
        {
            long h = Interlocked.Increment(ref _nextHandle);
            _sockets[h] = s;
            return h;
        }

        public bool TryGetSocket(long h, out Socket s) { return _sockets.TryGetValue(h, out s); }

        public bool RemoveSocket(long h, out Socket s) { return _sockets.TryRemove(h, out s); }

        public void Post(int fid, int gen, Val res)
        {
            Completions.Enqueue(new NetCompletion(fid, gen, res));
            Thread.MemoryBarrier();
            if (Volatile.Read(ref Waiting) != 0) Signal.Set();
        }

        public static IPAddress ResolveIp(string host)
        {
            if (string.IsNullOrEmpty(host) || host == "localhost") return IPAddress.Loopback;
            IPAddress ip;
            if (IPAddress.TryParse(host, out ip)) return ip;
            IPAddress[] addrs = Dns.GetHostAddresses(host);
            for (int i = 0; i < addrs.Length; i++)
                if (addrs[i].AddressFamily == AddressFamily.InterNetwork) return addrs[i];
            if (addrs.Length > 0) return addrs[0];
            throw new SocketException((int)SocketError.HostNotFound);
        }

        public Val ExecSync(string op, Val[] xs)
        {
            long h = xs[0].I;
            if (op == "net_close")
            {
                Socket s;
                if (!RemoveSocket(h, out s)) return Val.Err(Val.MakeString("invalid handle"));
                try { s.Dispose(); } catch { }
                return Val.Ok(Val.Unit);
            }
            Socket sock;
            if (!TryGetSocket(h, out sock)) return Val.Err(Val.MakeString("invalid handle"));
            try
            {
                if (op == "net_shutdown_write")
                {
                    sock.Shutdown(SocketShutdown.Send);
                    return Val.Ok(Val.Unit);
                }
                if (op == "net_local_addr")
                {
                    IPEndPoint ep = (IPEndPoint)sock.LocalEndPoint;
                    return Val.Ok(Val.MakeTuple2(Val.MakeString(ep.Address.ToString()), Val.MakeInt(ep.Port)));
                }
                if (op == "net_peer_addr")
                {
                    IPEndPoint ep = (IPEndPoint)sock.RemoteEndPoint;
                    return Val.Ok(Val.MakeTuple2(Val.MakeString(ep.Address.ToString()), Val.MakeInt(ep.Port)));
                }
                if (op == "net_tcp_set_nodelay")
                {
                    sock.NoDelay = xs[1].B;
                    return Val.Ok(Val.Unit);
                }
                return Val.Err(Val.MakeString("unsupported"));
            }
            catch (Exception ex)
            {
                return Val.Err(Val.MakeString(ex.Message));
            }
        }

        public void Dispose()
        {
            foreach (KeyValuePair<long, Socket> kv in _sockets)
            {
                try { kv.Value.Dispose(); } catch { }
            }
            _sockets.Clear();
            ReadyCts.Dispose();
            Signal.Dispose();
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
        public int Current;
        public Fiber[] Fibers = new Fiber[32];
        public int NextFiber = 1;
        public GroupState[] Groups = new GroupState[16];
        public int NextGroup = 1;
        public Queue<QueueItem> Ready = new Queue<QueueItem>();
        public int PendingIo;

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

        private static void Unregister(Queue<int> q, int id)
        {
            int n = q.Count;
            for (int i = 0; i < n; i++)
            {
                int x = q.Dequeue();
                if (x != id) q.Enqueue(x);
            }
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
            while (t.Waiters.Count > 0) Enqueue(t.Waiters.Dequeue());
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
            if (t.Status == FiberStatus.Receiving) Unregister(t.RecvCh.Readers, id);
            else if (t.Status == FiberStatus.Joining)
            {
                Fiber tf;
                if (TryGetFiber(t.JoinTarget.Id, out tf)) Unregister(tf.Waiters, id);
            }
            else if (t.Status == FiberStatus.Draining)
            {
                Fiber cf;
                if (TryGetFiber(t.DrainChild, out cf)) Unregister(cf.Waiters, id);
                d = t.Drain;
            }
            else if (t.Status == FiberStatus.WaitingIo)
            {
                PendingIo--;
                CancellationTokenSource cts = t.IoCts;
                t.IoCts = null;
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
                    child.Waiters.Enqueue(Current);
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

    public sealed class Rt
    {
        private readonly List<string> _sources = new List<string>();
        private string[] _sourcesArr = Array.Empty<string>();
        private readonly List<Span> _spans = new List<Span>();
        private readonly Dictionary<string, SchemaInfo> _schemas = new Dictionary<string, SchemaInfo>();
        private readonly List<SchemaInfo> _schemaList = new List<SchemaInfo>();
        private SchemaInfo[] _schemaArr;
        private readonly Dictionary<string, string> _consts = new Dictionary<string, string>();
        private readonly List<string> _constOrder = new List<string>();
        private readonly Dictionary<string, int> _constIdByName = new Dictionary<string, int>();
        private Val[] _constSlots;
        private readonly Dictionary<string, FuncInfo> _funcs = new Dictionary<string, FuncInfo>();
        private readonly List<FuncInfo> _funcList = new List<FuncInfo>();
        private FuncInfo[] _funcArr;
        private SchemaInfo _curSchema;
        private FuncInfo _curFunc;
        private string _entryName = "main";
        private bool _cliMode;
        private int _cliRetKind = -1;

        private int[] _argsBuf = new int[32];
        private int _argsLen;
        private readonly Val[] _arg1 = new Val[1];
        private readonly Val[] _arg2 = new Val[2];
        private readonly Val[] _arg3 = new Val[3];
        private readonly Val[] _arg4 = new Val[4];
        private readonly Val[] _lockArg1 = new Val[1];
        private readonly Val[] _lockArg2 = new Val[2];
        private readonly List<string> _strs = new List<string>();
        private int[] _edgeDstBuf = new int[32];
        private int[] _edgeSrcBuf = new int[32];
        private Val[] _edgeValsBuf = new Val[32];
        private int _edgeLen;

        private readonly Dictionary<string, Val> _constCache = new Dictionary<string, Val>();
        private readonly HashSet<string> _constActive = new HashSet<string>();
        private readonly List<string> _traceLog = new List<string>();
        private Scheduler _sched = new Scheduler(Span.None);
        private NetManager _net;
        private readonly Stack<Frame> _framePool = new Stack<Frame>(64);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private Frame RentFrame(FuncInfo code, int depth, Continuation after, Span at)
        {
            if (_framePool.Count > 0)
            {
                Frame rf = _framePool.Pop();
                rf.Reset(code, depth, after, at);
                return rf;
            }
            return new Frame(code, depth, after, at);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void ReturnFrame(Frame f)
        {
            if (_framePool.Count < 64)
            {
                int clearLen = Math.Min(f.Slots.Length, f.Code.MaxSlot + 1);
                Array.Clear(f.Slots, 0, clearLen);
                if (f.Guards != null && f.Guards.Count > 0) f.Guards.Clear();
                f.Code = null;
                _framePool.Push(f);
            }
        }

        public Rt() { }

        private Rt(Rt parent)
        {
            _sources = parent._sources;
            _sourcesArr = parent._sourcesArr;
            _spans = parent._spans;
            _schemas = parent._schemas;
            _schemaArr = parent._schemaArr;
            _consts = parent._consts;
            _constOrder = parent._constOrder;
            _constIdByName = parent._constIdByName;
            _constSlots = parent._constSlots;
            _constCache = parent._constCache;
            _funcs = parent._funcs;
            _funcArr = parent._funcArr;
            _handlerSlots = parent._handlerSlots;
            _entryName = parent._entryName;
            _bounded = false;
            _maxDepth = parent._maxDepth;
        }

        private void DrainNetCompletions()
        {
            if (_net == null) return;
            NetCompletion c;
            while (_net.Completions.TryDequeue(out c))
            {
                Fiber tf;
                if (_sched.TryGetFiber(c.FiberId, out tf) && tf.Status == FiberStatus.WaitingIo && tf.Generation == c.Gen)
                {
                    _sched.PendingIo--;
                    _sched.WakeReader(c.FiberId, c.Result);
                }
            }
        }

        private static Val ReadResult(byte[] buf, int n, bool pooled)
        {
            if (n == 0) return Val.Ok(Val.EmptyBytesVal);
            if (!pooled && n == buf.Length) return Val.Ok(Val.MakeBytes(buf));
            byte[] exact = GC.AllocateUninitializedArray<byte>(n);
            Buffer.BlockCopy(buf, 0, exact, 0, n);
            return Val.Ok(Val.MakeBytes(exact));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void ParkForIoWithCts(CancellationTokenSource cts, out int fid, out int gen)
        {
            fid = _sched.Current;
            Fiber cur = _sched.Fibers[fid];
            cur.IoCts = cts;
            _sched.PendingIo++;
            cur.Generation++;
            gen = cur.Generation;
            _sched.Suspend(FiberStatus.WaitingIo);
            _ctrl = CtrlKind.Parked;
        }

        private static string UnwrapTaskErr(AggregateException ae)
        {
            if (ae == null) return "io error";
            Exception inner = ae.InnerException ?? ae;
            return inner.Message;
        }

        private int ExecAsyncIo(Frame f, string aux, Val[] xs)
        {
            Failure cancel = _sched.TakeCancel();
            if (cancel != null) return PauseErr(cancel);
            if (_net == null) _net = new NetManager();
            if (aux == "sleep_ms")
            {
                long ms = xs[0].I;
                if (ms < 0L) return SetVal(f, Val.Err(Val.MakeString("negative sleep duration")));
                if (ms == 0L)
                {
                    _sched.Fibers[_sched.Current].WokenVal = Val.Ok(Val.Unit);
                    _sched.Suspend(FiberStatus.Woken);
                    _ctrl = CtrlKind.Parked;
                    return 1;
                }
                CancellationTokenSource cts = _sched.Fibers[_sched.Current].RentCts();
                CancellationToken ct = cts.Token;
                int fid, gen;
                ParkForIoWithCts(cts, out fid, out gen);
                int delayMs = ms > (long)int.MaxValue ? int.MaxValue : (int)ms;
                NetManager nm = _net;
                TaskAwaiter daw = Task.Delay(delayMs, ct).GetAwaiter();
                daw.UnsafeOnCompleted(() =>
                {
                    try { daw.GetResult(); }
                    catch (OperationCanceledException) { return; }
                    catch { return; }
                    if (!ct.IsCancellationRequested) nm.Post(fid, gen, Val.Ok(Val.Unit));
                });
                return 1;
            }
            if (aux == "tcp_listen")
            {
                string host = xs[0].S;
                long port = xs[1].I;
                if (port < 0L || port > 65535L) return SetVal(f, Val.Err(Val.MakeString("invalid port")));
                try
                {
                    IPAddress ip = NetManager.ResolveIp(host);
                    Socket s = new Socket(ip.AddressFamily, SocketType.Stream, ProtocolType.Tcp);
                    if (port > 0L) s.SetSocketOption(SocketOptionLevel.Socket, SocketOptionName.ReuseAddress, true);
                    s.Bind(new IPEndPoint(ip, (int)port));
                    s.Listen(512);
                    long h = _net.AddSocket(s);
                    return SetVal(f, Val.Ok(Val.MakeInt(h)));
                }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
            }
            if (aux == "tcp_accept")
            {
                Socket ls;
                if (!_net.TryGetSocket(xs[0].I, out ls)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<Socket> vt;
                try { vt = ls.AcceptAsync(ct); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    Socket client = vt.Result;
                    long ch = _net.AddSocket(client);
                    IPEndPoint rep = (IPEndPoint)client.RemoteEndPoint;
                    return SetVal(f, Val.Ok(Val.MakeTuple3(Val.MakeInt(ch), Val.MakeString(rep.Address.ToString()), Val.MakeInt(rep.Port))));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<Socket> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    Socket client;
                    try { client = aw.GetResult(); }
                    catch (Exception ex)
                    {
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested)
                    {
                        if (client != null) { try { client.Dispose(); } catch { } }
                        return;
                    }
                    long ch = nm.AddSocket(client);
                    IPEndPoint rep = (IPEndPoint)client.RemoteEndPoint;
                    nm.Post(fid, gen, Val.Ok(Val.MakeTuple3(Val.MakeInt(ch), Val.MakeString(rep.Address.ToString()), Val.MakeInt(rep.Port))));
                });
                return 1;
            }
            if (aux == "tcp_connect")
            {
                string host = xs[0].S;
                long port = xs[1].I;
                if (port < 0L || port > 65535L) return SetVal(f, Val.Err(Val.MakeString("invalid port")));
                IPAddress ip;
                try { ip = NetManager.ResolveIp(host); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                Socket s = new Socket(ip.AddressFamily, SocketType.Stream, ProtocolType.Tcp);
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask vt;
                try { vt = s.ConnectAsync(new IPEndPoint(ip, (int)port), ct); }
                catch (Exception ex) { try { s.Dispose(); } catch { } return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    long ch = _net.AddSocket(s);
                    return SetVal(f, Val.Ok(Val.MakeInt(ch)));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { s.Dispose(); } catch { }
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    try { aw.GetResult(); }
                    catch (Exception ex)
                    {
                        try { s.Dispose(); } catch { }
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested) { try { s.Dispose(); } catch { } return; }
                    long ch = nm.AddSocket(s);
                    nm.Post(fid, gen, Val.Ok(Val.MakeInt(ch)));
                });
                return 1;
            }
            if (aux == "tcp_read")
            {
                Socket sock;
                if (!_net.TryGetSocket(xs[0].I, out sock)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                long maxB = xs[1].I;
                if (maxB < 0L) return SetVal(f, Val.Err(Val.MakeString("negative read length")));
                if (maxB == 0L) return SetVal(f, Val.Ok(Val.EmptyBytesVal));
                int cap = maxB > 1048576L ? 1048576 : (int)maxB;
                bool usePool = cap >= 256;
                byte[] buf = usePool ? ArrayPool<byte>.Shared.Rent(cap) : GC.AllocateUninitializedArray<byte>(cap);
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<int> vt;
                try { vt = sock.ReceiveAsync(new Memory<byte>(buf, 0, cap), SocketFlags.None, ct); }
                catch (Exception ex) { if (usePool) ArrayPool<byte>.Shared.Return(buf); return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompleted)
                {
                    try
                    {
                        int n;
                        try { n = vt.GetAwaiter().GetResult(); }
                        catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                        return SetVal(f, ReadResult(buf, n, usePool));
                    }
                    finally
                    {
                        if (usePool) ArrayPool<byte>.Shared.Return(buf);
                    }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<int> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    try
                    {
                        int n;
                        try { n = aw.GetResult(); }
                        catch (Exception ex)
                        {
                            if (ct.IsCancellationRequested) return;
                            nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                            return;
                        }
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, ReadResult(buf, n, usePool));
                    }
                    finally
                    {
                        if (usePool) ArrayPool<byte>.Shared.Return(buf);
                    }
                });
                return 1;
            }
            if (aux == "tcp_write")
            {
                Socket sock;
                if (!_net.TryGetSocket(xs[0].I, out sock)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                byte[] raw = xs[1].RawBytes();
                if (raw.Length == 0) return SetVal(f, Val.Ok(Val.MakeInt(0)));
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<int> vt;
                try { vt = sock.SendAsync(new ReadOnlyMemory<byte>(raw), SocketFlags.None, ct); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    return SetVal(f, Val.Ok(Val.MakeInt(vt.Result)));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<int> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    int n;
                    try { n = aw.GetResult(); }
                    catch (Exception ex)
                    {
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested) return;
                    nm.Post(fid, gen, Val.Ok(Val.MakeInt(n)));
                });
                return 1;
            }
            return SetVal(f, Val.Err(Val.MakeString("unsupported")));
        }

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

        private bool _bounded;
        private int _maxDepth = 4096;
        private int _fuel = 10000;
        private Failure _fatal;

        // Pending control transfer when StepFn returns 1 (pause).
        private enum CtrlKind { None, AcceptOk, AcceptErr, ExitOk, ExitErr, Invoke, Parked }
        private CtrlKind _ctrl;
        private Val _ctrlVal;
        private Failure _ctrlErr;
        private string _ctrlFn;
        private Val[] _ctrlArgs;
        private Span _ctrlAt;
        private int _ctrlDepth;
        private Continuation _ctrlAfter;

        public void AddSource(string s) { _sources.Add(s); }
        public void AddSpan(int srcId, int start, int stop, int line, int col)
        {
            string src = (srcId >= 0 && srcId < _sources.Count) ? _sources[srcId] : "";
            _spans.Add(new Span(src, start, stop, line, col));
        }
        internal Span SpanAt(int id)
        {
            return (id >= 0 && id < _spans.Count) ? _spans[id] : Span.None;
        }

        public void BeginSchema(string name, int kind)
        {
            _curSchema = new SchemaInfo { Name = name, Kind = kind };
            _schemas[name] = _curSchema;
            _schemaList.Add(_curSchema);
        }

        public void AddField(string name, int isMut)
        {
            _curSchema.Fields.Add(name);
            _curSchema.MutFlags.Add(isMut != 0);
        }

        public void AddEnumTag(string tag, int tid)
        {
            if (_curSchema.EnumTags == null)
                _curSchema.EnumTags = new Dictionary<string, int>(StringComparer.Ordinal);
            _curSchema.EnumTags[tag] = tid;
        }

        private int LookupTagId(string owner, string tag)
        {
            if (owner == "Option") return tag == "None" ? 1 : (tag == "Some" ? 2 : 0);
            if (owner == "Result") return tag == "Ok" ? 1 : (tag == "Err" ? 2 : 0);
            SchemaInfo sc;
            if (_schemas.TryGetValue(owner, out sc) && sc.EnumTags != null)
            {
                int tid;
                if (sc.EnumTags.TryGetValue(tag, out tid)) return tid;
            }
            return 0;
        }

        public void AddConst(string name, string initFn)
        {
            _consts[name] = initFn;
            _constIdByName[name] = _constOrder.Count;
            _constOrder.Add(name);
        }

        public void BeginFunc(string name, int paramCount, int entryBlock, int maxSlot, StepFn step)
        {
            _curFunc = new FuncInfo { Name = name, ParamCount = paramCount, EntryBlock = entryBlock, MaxSlot = maxSlot, Step = step };
            _funcs[name] = _curFunc;
            _funcList.Add(_curFunc);
        }

        public void BindFast(FastFn fast) { _curFunc.Fast = fast; }
        public void BindFast0_V(Fast0_VFn fn) { _curFunc.Fast0_V = fn; }
        public void BindFastV_V(FastV_VFn fn) { _curFunc.FastV_V = fn; }
        public void BindFastII_I(FastII_IFn fn) { _curFunc.FastII_I = fn; }
        public void BindMapI64(MapI64Fn map) { _curFunc.MapI64 = map; }
        public void BindMapF64(MapF64Fn map) { _curFunc.MapF64 = map; }
        public void AddFuncParamSlot(int slot) { _curFunc.EntryParamSlots.Add(slot); }
        public void AddFuncEffect(string eff) { _curFunc.Effects.Add(eff); }

        public void SetEntry(string name, int cliMode, int cliRetKind)
        {
            _entryName = name;
            _cliMode = cliMode != 0;
            _cliRetKind = cliRetKind;
            _sourcesArr = _sources.ToArray();
            for (int i = 0; i < _schemaList.Count; i++)
                _schemaList[i].FieldNames = _schemaList[i].Fields.ToArray();
            _schemaArr = _schemaList.ToArray();
            _funcArr = _funcList.ToArray();
            _constSlots = new Val[_constOrder.Count];
        }

        public static string Utf8FromHex(string hex)
        {
            byte[] bs = BytesFromHex(hex);
            return ScalarOps.StrictUtf8.GetString(bs);
        }

        public static byte[] BytesFromHex(string hex)
        {
            int n = hex.Length / 2;
            byte[] bs = new byte[n];
            for (int i = 0; i < n; i++)
                bs[i] = Convert.ToByte(hex.Substring(i * 2, 2), 16);
            return bs;
        }

        public static bool StrEq(string a, string b)
        {
            return string.Equals(a, b, StringComparison.Ordinal);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void ClearArgs() { _argsLen = 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushArg(int slot)
        {
            int n = _argsLen;
            if (n == _argsBuf.Length) Array.Resize(ref _argsBuf, n * 2);
            _argsBuf[n] = slot;
            _argsLen = n + 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void ClearStrs() { _strs.Clear(); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushStr(string s) { _strs.Add(s); }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void BeginEdge() { _edgeLen = 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void AddEdgePair(int dst, int src)
        {
            int n = _edgeLen;
            if (n == _edgeDstBuf.Length)
            {
                int next = n * 2;
                Array.Resize(ref _edgeDstBuf, next);
                Array.Resize(ref _edgeSrcBuf, next);
                Array.Resize(ref _edgeValsBuf, next);
            }
            _edgeDstBuf[n] = dst;
            _edgeSrcBuf[n] = src;
            _edgeLen = n + 1;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void CommitEdge(Frame f, int targetBlock)
        {
            int n = _edgeLen;
            Val[] vals = _edgeValsBuf;
            for (int i = 0; i < n; i++) vals[i] = f.GetSlot(_edgeSrcBuf[i]);
            for (int i = 0; i < n; i++) f.SetSlot(_edgeDstBuf[i], vals[i]);
            f.Block = targetBlock;
            f.Pc = 0;
        }

        public void CommitTailSelf(Frame f, int entryBlock)
        {
            int n = _edgeLen;
            Val[] vals = _edgeValsBuf;
            for (int i = 0; i < n; i++) vals[i] = f.GetSlot(_edgeSrcBuf[i]);
            Array.Clear(f.Slots, 0, f.Slots.Length);
            for (int i = 0; i < n; i++) f.SetSlot(_edgeDstBuf[i], vals[i]);
            f.Block = entryBlock;
            f.Pc = 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int Truth(Frame f, int slot) { return f.GetSlot(slot).B ? 1 : 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public string TagOf(Frame f, int slot) { return f.GetSlot(slot).S; }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int Tick(Frame f)
        {
            if (_bounded)
            {
                if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
                _fuel--;
            }
            return 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int BeginInstr(Frame f, int nextPc, int dst, int srcId, int start, int stop, int line, int col)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            string[] srcs = _sourcesArr;
            string src = (uint)srcId < (uint)srcs.Length ? srcs[srcId] : "";
            f.At = new Span(src, start, stop, line, col);
            if (_bounded)
            {
                if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
                _fuel--;
            }
            return 0;
        }

        public void OpLitUnit(Frame f) { f.SetSlot(f.Dst, Val.Unit); }
        public void OpLitBool(Frame f, int b) { f.SetSlot(f.Dst, Val.MakeBool(b != 0)); }
        public void OpLitInt(Frame f, long n) { f.SetSlot(f.Dst, Val.MakeInt(n)); }
        public void OpLitFloatBits(Frame f, long bits) { f.SetSlot(f.Dst, ScalarOps.FloatFromBits(bits)); }
        public void OpLitRune(Frame f, int cp) { f.SetSlot(f.Dst, Val.MakeRune(cp)); }
        public void OpLitString(Frame f, string s) { f.SetSlot(f.Dst, Val.MakeString(s)); }
        public void OpLitBytesHex(Frame f, string hex) { f.SetSlot(f.Dst, Val.MakeBytes(BytesFromHex(hex))); }

        public int Finish(Frame f, int slot)
        {
            _ctrl = CtrlKind.ExitOk;
            _ctrlVal = f.GetSlot(slot);
            return 0;
        }

        public int FailInvalid(string msg)
        {
            throw new InvalidOperationException("invalid verified IR: " + msg);
        }

        private int Reject(Span at, string msg)
        {
            _fatal = Failure.Simple(at, msg);
            _ctrl = CtrlKind.ExitErr;
            _ctrlErr = _fatal;
            return 1;
        }

        private int PauseErr(Failure e)
        {
            _ctrl = CtrlKind.AcceptErr;
            _ctrlErr = e;
            return 1;
        }

        private int PauseInvoke(string fn, Val[] args, Span at, int depth, Continuation after)
        {
            _ctrl = CtrlKind.Invoke;
            _ctrlFn = fn;
            _ctrlArgs = args;
            _ctrlAt = at;
            _ctrlDepth = depth;
            _ctrlAfter = after;
            return 1;
        }

        private int PauseClosure(Val cb, Val[] xs, Span at, int depth, Continuation after)
        {
            Val[] caps = cb.ClosureCaps();
            Val[] all = new Val[caps.Length + xs.Length];
            Array.Copy(caps, 0, all, 0, caps.Length);
            Array.Copy(xs, 0, all, caps.Length, xs.Length);
            return PauseInvoke(cb.S, all, at, depth, after);
        }

        private int SetVal(Frame f, Val v) { f.SetSlot(f.Dst, v); return 0; }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private Val[] ReadArgsScratch(Frame f)
        {
            int n = _argsLen;
            if (n == 0) return Val.EmptyVals;
            Val[] xs = n == 1 ? _arg1 : (n == 2 ? _arg2 : (n == 3 ? _arg3 : (n == 4 ? _arg4 : new Val[n])));
            int[] buf = _argsBuf;
            for (int i = 0; i < n; i++) xs[i] = f.GetSlot(buf[i]);
            return xs;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static Val[] CloneIfScratch(Val[] xs)
        {
            if (xs.Length == 0) return Val.EmptyVals;
            Val[] cp = new Val[xs.Length];
            Array.Copy(xs, 0, cp, 0, xs.Length);
            return cp;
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

        [MethodImpl(MethodImplOptions.AggressiveOptimization)]
        public int ExecOp(Frame f, string op, string aux, int auxInt)
        {
            Val[] xs = ReadArgsScratch(f);
            Span at = f.At;
            Failure err = null;
            switch (op)
            {
                case "const_get":
                    {
                        Val cached;
                        if (_constCache.TryGetValue(aux, out cached)) return SetVal(f, cached);
                        if (!_bounded) return Reject(at, "missing constant " + aux);
                        if (!_constActive.Add(aux)) return Reject(at, "cyclic constant " + aux);
                        string initFn = _consts[aux];
                        Continuation cont = new Continuation { Kind = ContKind.Init, Name = aux };
                        return PauseInvoke(initFn, Val.EmptyVals, at, f.Depth + 1, cont);
                    }
                case "unary":
                    {
                        Val r = ScalarOps.Unary(at, aux, xs[0], out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "binary":
                    {
                        Val a = xs[0], b = xs[1];
                        if (a.Kind == ValKind.Int && b.Kind == ValKind.Int)
                        {
                            long x = a.I, y = b.I;
                            if (aux.Length == 1)
                            {
                                char c = aux[0];
                                if (c == '+')
                                {
                                    long r = unchecked(x + y);
                                    if (((x ^ r) & (y ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                                if (c == '-')
                                {
                                    long r = unchecked(x - y);
                                    if (((x ^ y) & (x ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                                if (c == '^') return SetVal(f, Val.MakeInt(x ^ y));
                                if (c == '&') return SetVal(f, Val.MakeInt(x & y));
                                if (c == '|') return SetVal(f, Val.MakeInt(x | y));
                                if (c == '<') return SetVal(f, Val.MakeBool(x < y));
                                if (c == '>') return SetVal(f, Val.MakeBool(x > y));
                                if (c == '*')
                                {
                                    long r;
                                    if (!ScalarOps.CheckedMul(x, y, out r)) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                            }
                            else if (aux == "==") return SetVal(f, Val.MakeBool(x == y));
                            else if (aux == "!=") return SetVal(f, Val.MakeBool(x != y));
                            else if (aux == "<=") return SetVal(f, Val.MakeBool(x <= y));
                            else if (aux == ">=") return SetVal(f, Val.MakeBool(x >= y));
                        }
                        if (aux == "==" || aux == "!=")
                        {
                            bool eq = KeyOps.Compare(this, f.Depth, at, false, a, b, out err);
                            if (err != null) return PauseErr(err);
                            return SetVal(f, Val.MakeBool(aux == "==" ? eq : !eq));
                        }
                        Val rb = ScalarOps.Binary(at, aux, a, b, out err);
                        return err != null ? PauseErr(err) : SetVal(f, rb);
                    }
                case "int_op":
                    {
                        Val r = ScalarOps.IntOp(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "simd_op":
                    {
                        Val r = SimdOps.Eval(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "string_op":
                    if (aux == "show") return SetVal(f, Val.MakeString(ScalarOps.ShowScalar(xs[0])));
                    {
                        Val r = ColOps.StringOp(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "io_op":
                    if (_bounded) return Reject(at, "IO operation io." + aux + " is not allowed in constant evaluation");
                    if (aux.StartsWith("net_", StringComparison.Ordinal))
                    {
                        if (_net == null) _net = new NetManager();
                        return SetVal(f, _net.ExecSync(aux, xs));
                    }
                    return SetVal(f, HostOps.Exec(aux, xs));
                case "async_io_op":
                    if (_bounded) return Reject(at, "async IO operation net." + aux + " is not allowed in constant evaluation");
                    return ExecAsyncIo(f, aux, xs);
                case "tuple_make": return SetVal(f, Val.MakeTuple(xs.Length >= 4 ? CloneIfScratch(xs) : xs));
                case "tuple_get": return SetVal(f, xs[0].PayloadVal(auxInt));
                case "construct":
                    {
                        SchemaInfo sc = _schemas[aux];
                        string[] names = sc.FieldNames ?? sc.Fields.ToArray();
                        Val[] owned = CloneIfScratch(xs);
                        return SetVal(f, sc.Kind == 1 ? Val.MakeClass(aux, names, owned) : Val.MakeRecord(aux, names, owned));
                    }
                case "field_get":
                    {
                        Val r = ColOps.FieldGet(at, aux, xs[0], out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "field_set":
                    ColOps.FieldSet(aux, xs[0], xs[1]);
                    return SetVal(f, Val.Unit);
                case "copy":
                    {
                        Val src = xs[0];
                        string[] snames = src.RecordNames();
                        Val[] next = (Val[])src.RecordVals().Clone();
                        for (int i = 0; i < _strs.Count; i++)
                        {
                            string fname = _strs[i];
                            for (int j = 0; j < snames.Length; j++)
                                if (snames[j] == fname) { next[j] = xs[i + 1]; break; }
                        }
                        return SetVal(f, Val.MakeRecord(src.S, snames, next));
                    }
                case "variant":
                    return SetVal(f, Val.MakeVariantTag(_strs[0], _strs[1], LookupTagId(_strs[0], _strs[1]), xs.Length >= 4 ? CloneIfScratch(xs) : xs));
                case "tag_is":
                    return SetVal(f, Val.MakeBool(object.ReferenceEquals(xs[0].S, aux) || string.Equals(xs[0].S, aux, StringComparison.Ordinal)));
                case "payload":
                    return SetVal(f, xs[0].PayloadVal(auxInt));
                case "list_make":
                    return SetVal(f, Val.MakeList(new List<Val>(xs)));
                case "index":
                    {
                        Val r = ColOps.Subscript(at, xs[0], xs[1], out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "collection_new":
                    return SetVal(f, ColOps.Create(aux));
                case "collection_op":
                    if (aux == "map" || aux == "for_each") return StartIter(f, xs[0], xs[1], aux == "map");
                    {
                        Val r = ColOps.Member(this, f.Depth, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_new":
                    return SetVal(f, ColOps.CreateBuilder(aux, xs));
                case "builder_op":
                    {
                        Val r = ColOps.Member(this, f.Depth, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_freeze":
                    return SetVal(f, ColOps.Freeze(xs[0]));
                case "slice_borrow":
                    {
                        byte[] view = ColOps.AsView(xs[0]);
                        byte[] sl = ColOps.SliceBytes(at, view, xs[1].I, xs[1].RangeHi(), xs[1].B, out err);
                        return err != null ? PauseErr(err) : SetVal(f, Val.MakeSlice(sl));
                    }
                case "slice_op":
                    if (aux == "write_int" || aux == "write_bytes")
                    {
                        Box<long> hs = (Box<long>)xs[0].Obj;
                        hs.Value = aux == "write_int" ? KeyOps.WriteInt(hs.Value, xs[1].I) : KeyOps.WriteView(hs.Value, xs[1].RawBytes());
                        return SetVal(f, Val.Unit);
                    }
                    {
                        Val r = ColOps.StringOp(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "cell_new": return SetVal(f, Val.MakeCell(xs[0]));
                case "cell_get": return SetVal(f, ((Box<Val>)xs[0].Obj).Value);
                case "cell_set": ((Box<Val>)xs[0].Obj).Value = xs[1]; return SetVal(f, Val.Unit);
                case "closure_make": return SetVal(f, Val.MakeClosure(aux, CloneIfScratch(xs)));
                case "call_direct":
                    if (!_bounded && _maxDepth > 260 && f.Depth + 1 < 256)
                    {
                        FuncInfo cfi;
                        if (_funcs.TryGetValue(aux, out cfi) && cfi.Fast != null)
                        {
                            try { return SetVal(f, cfi.Fast(this, f.Depth + 1, xs)); }
                            catch (GuestPanicException gp) { return PauseErr(gp.Failure); }
                        }
                    }
                    return PauseInvoke(aux, CloneIfScratch(xs), at, f.Depth + 1, Continuation.Store);
                case "call_indirect":
                    {
                        Val[] rest = new Val[xs.Length - 1];
                        Array.Copy(xs, 1, rest, 0, rest.Length);
                        return PauseClosure(xs[0], rest, at, f.Depth + 1, Continuation.Store);
                    }
                case "evidence_make": return SetVal(f, Val.MakeEvidence(aux, CloneIfScratch(xs)));
                case "call_witness":
                    {
                        Val ev = xs[0];
                        string target = ev.S + "." + aux;
                        if (_funcs.ContainsKey(target))
                        {
                            Val[] deps = ev.EvidenceDeps();
                            Val[] callArgs = new Val[deps.Length + xs.Length - 1];
                            Array.Copy(deps, 0, callArgs, 0, deps.Length);
                            Array.Copy(xs, 1, callArgs, deps.Length, xs.Length - 1);
                            return PauseInvoke(target, callArgs, at, f.Depth + 1, Continuation.Store);
                        }
                        if (aux == "show") return SetVal(f, Val.MakeString(ScalarOps.ShowScalar(xs[1])));
                        if (aux == "eq")
                        {
                            bool eq = KeyOps.Compare(this, f.Depth, at, true, xs[1], xs[2], out err);
                            return err != null ? PauseErr(err) : SetVal(f, Val.MakeBool(eq));
                        }
                        if (aux == "hash")
                        {
                            Box<long> hs = (Box<long>)xs[2].Obj;
                            long nh = KeyOps.Hash(this, f.Depth, at, hs.Value, xs[1], out err);
                            if (err != null) return PauseErr(err);
                            hs.Value = nh;
                            return SetVal(f, Val.Unit);
                        }
                        throw new InvalidOperationException("unknown witness method: " + target);
                    }
                case "defer_push":
                    if (f.Guards == null) f.Guards = new List<GuardEntry>(4);
                    f.Guards.Add(new GuardEntry(xs[0]));
                    return SetVal(f, Val.Unit);
                case "defer_run":
                    {
                        GuardEntry g = f.Guards[f.Guards.Count - 1];
                        f.Guards.RemoveAt(f.Guards.Count - 1);
                        return PauseClosure(g.Cleanup, Val.EmptyVals, at, f.Depth, Continuation.Discard);
                    }
                case "recover_enter":
                    if (f.Guards == null) f.Guards = new List<GuardEntry>(4);
                    f.Guards.Add(new GuardEntry(auxInt));
                    return SetVal(f, Val.Unit);
                case "recover_exit":
                    f.Guards.RemoveAt(f.Guards.Count - 1);
                    return SetVal(f, Val.Unit);
                case "panic":
                    return PauseErr(Failure.Simple(at, xs[0].S));
                case "trace":
                    _traceLog.Add(xs[0].S);
                    return SetVal(f, Val.Unit);
                case "ref_eq":
                    return SetVal(f, Val.MakeBool(RefEqBool(xs[0], xs[1])));
                case "atomic_op":
                    if (aux == "new") return SetVal(f, Val.MakeAtomic(xs[0]));
                    {
                        Box<Val> cell = (Box<Val>)xs[0].Obj;
                        Val old = cell.Value;
                        if (aux == "load") return SetVal(f, old);
                        if (aux == "store") { cell.Value = xs[1]; return SetVal(f, Val.Unit); }
                        if (aux == "compare_exchange")
                        {
                            bool eq = old.Kind == ValKind.Int ? (old.I == xs[1].I) : (old.B == xs[1].B);
                            if (!eq) return SetVal(f, Val.Err(old));
                            cell.Value = xs[2];
                            return SetVal(f, Val.Ok(old));
                        }
                        if (aux == "fetch_add")
                        {
                            long oa = old.I, ob = xs[1].I;
                            long r = unchecked(oa + ob);
                            if (((oa ^ r) & (ob ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                            cell.Value = Val.MakeInt(r);
                            return SetVal(f, old);
                        }
                        throw new InvalidOperationException("invalid atomic op: " + aux);
                    }
                case "mutex_op":
                    if (aux == "new") return SetVal(f, Val.MakeMutex(xs[0]));
                    if (aux == "get") return SetVal(f, ((MutexObj)xs[0].Obj).Contents);
                    if (aux == "set") { ((MutexObj)xs[0].Obj).Contents = xs[1]; return SetVal(f, Val.Unit); }
                    if (aux == "with_lock") return ExecMutexWithLock(f, xs[0], xs[1], at);
                    throw new InvalidOperationException("invalid mutex op: " + aux);
                case "channel_op":
                    if (aux == "new") return SetVal(f, Val.MakeChannel(new ChannelObj()));
                    {
                        ChannelObj ch = (ChannelObj)xs[0].Obj;
                        if (aux == "send")
                        {
                            if (ch.Closed) return PauseErr(Failure.Simple(at, "send on closed channel"));
                            if (ch.Readers.Count > 0) _sched.WakeReader(ch.Readers.Dequeue(), Val.Some(xs[1]));
                            else ch.Messages.Enqueue(xs[1]);
                            return SetVal(f, Val.Unit);
                        }
                        if (aux == "recv")
                        {
                            if (ch.Messages.Count > 0) return SetVal(f, Val.Some(ch.Messages.Dequeue()));
                            if (ch.Closed) return SetVal(f, Val.NoneVal);
                            ch.Readers.Enqueue(_sched.Current);
                            _sched.Fibers[_sched.Current].RecvCh = ch;
                            _sched.Suspend(FiberStatus.Receiving);
                            _ctrl = CtrlKind.Parked;
                            return 1;
                        }
                        if (aux == "close")
                        {
                            ch.Closed = true;
                            while (ch.Readers.Count > 0) _sched.WakeReader(ch.Readers.Dequeue(), Val.NoneVal);
                            return SetVal(f, Val.Unit);
                        }
                        throw new InvalidOperationException("invalid channel op: " + aux);
                    }
                case "task_op":
                    {
                        TaskObj t = (TaskObj)xs[0].Obj;
                        if (aux == "join")
                        {
                            if (t.Done)
                            {
                                t.Joined = true;
                                return SetVal(f, t.Ok ? Val.Ok(t.Value) : Val.Err(Val.MakeFailure(t.Error)));
                            }
                            _sched.Fibers[t.Id].Waiters.Enqueue(_sched.Current);
                            _sched.Fibers[_sched.Current].JoinTarget = t;
                            _sched.Suspend(FiberStatus.Joining);
                            _ctrl = CtrlKind.Parked;
                            return 1;
                        }
                        if (aux == "cancel")
                        {
                            if (!t.Done) _sched.Interrupt(t.Id, Failure.Simple(at, "cancelled"));
                            return SetVal(f, Val.Unit);
                        }
                        throw new InvalidOperationException("invalid task op: " + aux);
                    }
                case "async_spawn":
                    return SetVal(f, _sched.Spawn(at, xs[0]));
                case "async_await":
                    _sched.Fibers[_sched.Current].WokenVal = xs[0];
                    _sched.Suspend(FiberStatus.Woken);
                    _ctrl = CtrlKind.Parked;
                    return 1;
                case "async_scope":
                    {
                        Val scope = _sched.EnterScope(at);
                        Val cb = xs[0];
                        FuncInfo fi = _funcs[cb.S];
                        Val[] callArgs = fi.ParamCount == cb.ClosureCaps().Length ? Val.EmptyVals : new Val[] { scope };
                        return PauseClosure(cb, callArgs, at, f.Depth + 1, Continuation.ScopeExit);
                    }
                case "par_map":
                    return ExecParMap(f, xs[0], xs[1], at);
                case "par_reduce":
                    return ExecParReduce(f, xs[0], xs[1], at);
                default:
                    throw new InvalidOperationException("unknown op: " + op);
            }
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

        // ---- Wave 2 & Wave 3 unboxed CIL fast-path helpers (strict C# 5) ----
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowOverflow(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowDivZero(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "division by zero"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowShift(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "shift count out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowFloatToInt(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "float to int out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        internal static void ThrowOobPub(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowOob(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowSliceOob(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "slice range out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowByteRange(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "byte out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowStackOverflow(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "stack overflow"));
        }

        public static int CanRunFast(Rt rt, Frame f, int entryBlock)
        {
            return (!rt._bounded && rt._maxDepth > 260 && f.Block == entryBlock && f.Pc == 0 && (f.Guards == null || f.Guards.Count == 0) && f.Depth < 256) ? 1 : 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int CanCallFast(Rt rt, Frame f)
        {
            return (!rt._bounded && rt._maxDepth > 260 && f.Depth + 1 < 256) ? 1 : 0;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static int FrameDepth(Frame f) { return f.Depth; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val FrameSlot(Frame f, int slot) { return f.Slots[slot]; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void FrameSetSlot(Frame f, int slot, Val v) { f.Slots[slot] = v; }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepBoundedSlow(Frame f, int nextPc, int dst, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
            _fuel--;
            return 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitUnit(Rt rt, Frame f, int dst, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitBool(Rt rt, Frame f, int dst, int b, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = b != 0 ? Val.True : Val.False;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitInt(Rt rt, Frame f, int dst, long n, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.MakeInt(n);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitStr(Rt rt, Frame f, int dst, string s, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = StringVal(s);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepCellGet(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = ((Box<Val>)f.Slots[a0].Obj).Value;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepCellSet(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ((Box<Val>)f.Slots[a0].Obj).Value = f.Slots[a1];
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTagIs(Rt rt, Frame f, int dst, int a0, string tag, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            string s = f.Slots[a0].S;
            f.Slots[dst] = (object.ReferenceEquals(s, tag) || string.Equals(s, tag, StringComparison.Ordinal)) ? Val.True : Val.False;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepPayload(Rt rt, Frame f, int dst, int a0, int idx, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = f.Slots[a0].PayloadVal(idx);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTuple2(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.MakeTuple2(f.Slots[a0], f.Slots[a1]);
            return 0;
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepErrAt(Frame f, int nextPc, int dst, int spanId, string msg)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            return PauseErr(Failure.Simple(f.At, msg));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepBinI64(Rt rt, Frame f, int dst, int a0, int a1, int opCode, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            long x = f.Slots[a0].I;
            long y = f.Slots[a1].I;
            switch (opCode)
            {
                case 0:
                    {
                        long r = unchecked(x + y);
                        if (((x ^ r) & (y ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 1:
                    {
                        long r = unchecked(x - y);
                        if (((x ^ y) & (x ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 2:
                    {
                        long r;
                        if (!ScalarOps.CheckedMul(x, y, out r)) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 3: f.Slots[dst] = Val.MakeInt(x ^ y); return 0;
                case 4: f.Slots[dst] = Val.MakeInt(x & y); return 0;
                case 5: f.Slots[dst] = Val.MakeInt(x | y); return 0;
                case 6: f.Slots[dst] = x < y ? Val.True : Val.False; return 0;
                case 7: f.Slots[dst] = x <= y ? Val.True : Val.False; return 0;
                case 8: f.Slots[dst] = x > y ? Val.True : Val.False; return 0;
                case 9: f.Slots[dst] = x >= y ? Val.True : Val.False; return 0;
                case 10: f.Slots[dst] = x == y ? Val.True : Val.False; return 0;
                default: f.Slots[dst] = x != y ? Val.True : Val.False; return 0;
            }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepAtomicFetchAdd(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            Box<Val> cell = (Box<Val>)f.Slots[a0].Obj;
            Val old = cell.Value;
            long oa = old.I, ob = f.Slots[a1].I;
            long r = unchecked(oa + ob);
            if (((oa ^ r) & (ob ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
            cell.Value = Val.MakeInt(r);
            f.Slots[dst] = old;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepChanSend(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ChannelObj ch = (ChannelObj)f.Slots[a0].Obj;
            if (ch.Closed) return rt.StepErrAt(f, nextPc, dst, spanId, "send on closed channel");
            Val msg = f.Slots[a1];
            if (ch.Readers.Count > 0) rt._sched.WakeReader(ch.Readers.Dequeue(), Val.Some(msg));
            else ch.Messages.Enqueue(msg);
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepChanRecv(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ChannelObj ch = (ChannelObj)f.Slots[a0].Obj;
            if (ch.Messages.Count > 0) { f.Slots[dst] = Val.Some(ch.Messages.Dequeue()); return 0; }
            if (ch.Closed) { f.Slots[dst] = Val.NoneVal; return 0; }
            return rt.StepChanRecvPark(f, dst, ch, nextPc, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepChanRecvPark(Frame f, int dst, ChannelObj ch, int nextPc, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            ch.Readers.Enqueue(_sched.Current);
            _sched.Fibers[_sched.Current].RecvCh = ch;
            _sched.Suspend(FiberStatus.Receiving);
            _ctrl = CtrlKind.Parked;
            return 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTaskJoin(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            TaskObj t = (TaskObj)f.Slots[a0].Obj;
            if (t.Done)
            {
                t.Joined = true;
                f.Slots[dst] = t.Ok ? Val.Ok(t.Value) : Val.Err(Val.MakeFailure(t.Error));
                return 0;
            }
            return rt.StepTaskJoinPark(f, dst, t, nextPc, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepTaskJoinPark(Frame f, int dst, TaskObj t, int nextPc, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            _sched.Fibers[t.Id].Waiters.Enqueue(_sched.Current);
            _sched.Fibers[_sched.Current].JoinTarget = t;
            _sched.Suspend(FiberStatus.Joining);
            _ctrl = CtrlKind.Parked;
            return 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepMutexWithLock(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            MutexObj m = (MutexObj)f.Slots[a0].Obj;
            Val cb = f.Slots[a1];
            if (!m.Poisoned && !m.Locked && !rt._bounded && rt._maxDepth > 260 && f.Depth + 1 < 256)
            {
                FuncInfo mfi = ResolveClosureFunc(rt, cb);
                if (mfi.Fast != null)
                {
                    m.Locked = true;
                    Val guard = m.CachedGuard ?? (m.CachedGuard = Val.MakeGuard(m));
                    Val[] caps = cb.ClosureCaps();
                    Val[] callArgs;
                    if (caps.Length == 0) { callArgs = rt._lockArg1; callArgs[0] = guard; }
                    else if (caps.Length == 1) { callArgs = rt._lockArg2; callArgs[0] = caps[0]; callArgs[1] = guard; }
                    else
                    {
                        callArgs = new Val[caps.Length + 1];
                        Array.Copy(caps, 0, callArgs, 0, caps.Length);
                        callArgs[caps.Length] = guard;
                    }
                    try
                    {
                        Val res = mfi.Fast(rt, f.Depth + 1, callArgs);
                        m.Locked = false;
                        f.Slots[dst] = res;
                        return 0;
                    }
                    catch (GuestPanicException gp)
                    {
                        m.Locked = false;
                        m.Poisoned = true;
                        f.Pc = nextPc;
                        f.Dst = dst;
                        return rt.PauseErr(gp.Failure);
                    }
                }
            }
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = rt.SpanAt(spanId);
            return rt.ExecMutexWithLock(f, f.Slots[a0], cb, f.At);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepAsyncAwait(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            Scheduler s = rt._sched;
            Fiber cur = s.Fibers[s.Current];
            if (cur.Pending == null && s.Ready.Count == 0 && s.PendingIo == 0)
            {
                f.Slots[dst] = f.Slots[a0];
                return 0;
            }
            f.Pc = nextPc;
            f.Dst = dst;
            cur.WokenVal = f.Slots[a0];
            s.Suspend(FiberStatus.Woken);
            rt._ctrl = CtrlKind.Parked;
            return 1;
        }
        public static int FinishVal(Rt rt, Val v)
        {
            rt._ctrl = CtrlKind.ExitOk;
            rt._ctrlVal = v;
            return 0;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void CheckDepth(Rt rt, int depth, int spanId)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
        }
        public static Val CallSyncBridge(Rt rt, string fnName, Val[] args, int spanId, int depth)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi;
            if (!rt._bounded && rt._maxDepth > 260 && depth < 256 && rt._funcs.TryGetValue(fnName, out fi) && fi.Fast != null)
                return fi.Fast(rt, depth, args);
            return CallSyncBridgeSlow(rt, fnName, args, spanId, depth);
        }
        public static Val CallSyncBridgeIdx(Rt rt, int fid, Val[] args, int spanId, int depth)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = rt._funcArr[fid];
            if (!rt._bounded && rt._maxDepth > 260 && depth < 256 && fi.Fast != null)
                return fi.Fast(rt, depth, args);
            return CallSyncBridgeSlow(rt, fi.Name, args, spanId, depth);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static Val CallSyncBridgeSlow(Rt rt, string fnName, Val[] args, int spanId, int depth)
        {
            Stack<Frame> stack = new Stack<Frame>();
            CtrlKind savedCtrl = rt._ctrl; Val savedVal = rt._ctrlVal; Failure savedErr = rt._ctrlErr;
            string savedFn = rt._ctrlFn; Val[] savedArgs = rt._ctrlArgs; Span savedAt = rt._ctrlAt;
            int savedDepth = rt._ctrlDepth; Continuation savedAfter = rt._ctrlAfter;
            rt._ctrl = CtrlKind.Invoke;
            rt._ctrlFn = fnName;
            rt._ctrlArgs = args;
            rt._ctrlAt = rt.SpanAt(spanId);
            rt._ctrlDepth = depth;
            rt._ctrlAfter = Continuation.Store;
            bool ok; Val v; Failure err;
            bool done = rt.Drive(stack, out ok, out v, out err);
            rt._ctrl = savedCtrl; rt._ctrlVal = savedVal; rt._ctrlErr = savedErr;
            rt._ctrlFn = savedFn; rt._ctrlArgs = savedArgs; rt._ctrlAt = savedAt;
            rt._ctrlDepth = savedDepth; rt._ctrlAfter = savedAfter;
            if (!done) throw new InvalidOperationException("suspended sync call");
            if (!ok) throw new GuestPanicException(err);
            return v;
        }
        private static FuncInfo ResolveClosureFunc(Rt rt, Val cb)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            if (cd.FastInfo != null) return cd.FastInfo;
            FuncInfo fi = rt._funcs[cb.S];
            cd.FastInfo = fi;
            return fi;
        }
        public static Val CallIndirect0(Rt rt, int nextDepth, int spanId, Val cb)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] all = cb.ClosureCaps();
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallIndirect1(Rt rt, int nextDepth, int spanId, Val cb, Val a0)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = new Val[] { a0 };
            else
            {
                all = new Val[caps.Length + 1];
                Array.Copy(caps, 0, all, 0, caps.Length);
                all[caps.Length] = a0;
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long CallIndirect1I64_I64(Rt rt, int nextDepth, int spanId, Val cb, long a0)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            FuncInfo fi = cd.FastInfo ?? ResolveClosureFunc(rt, cb);
            Val[] caps = cd.Caps;
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256)
            {
                if (caps.Length == 0 && fi.MapI64 != null) return fi.MapI64(rt, nextDepth, a0);
                if (caps.Length == 1 && caps[0].Kind == ValKind.Int && fi.FastII_I != null)
                    return fi.FastII_I(rt, nextDepth, caps[0].I, a0);
            }
            return CallIndirect1(rt, nextDepth, spanId, cb, Val.MakeInt(a0)).I;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long CallIndirect2I64_I64(Rt rt, int nextDepth, int spanId, Val cb, long a0, long a1)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            FuncInfo fi = cd.FastInfo ?? ResolveClosureFunc(rt, cb);
            if (cd.Caps.Length == 0 && !rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.FastII_I != null)
                return fi.FastII_I(rt, nextDepth, a0, a1);
            return CallIndirect2(rt, nextDepth, spanId, cb, Val.MakeInt(a0), Val.MakeInt(a1)).I;
        }
        public static Val CallIndirect2(Rt rt, int nextDepth, int spanId, Val cb, Val a0, Val a1)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = new Val[] { a0, a1 };
            else
            {
                all = new Val[caps.Length + 2];
                Array.Copy(caps, 0, all, 0, caps.Length);
                all[caps.Length] = a0;
                all[caps.Length + 1] = a1;
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallIndirectSync(Rt rt, int nextDepth, int spanId, Val cb, Val[] rest)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = rest;
            else if (rest.Length == 0) all = caps;
            else
            {
                all = new Val[caps.Length + rest.Length];
                Array.Copy(caps, 0, all, 0, caps.Length);
                Array.Copy(rest, 0, all, caps.Length, rest.Length);
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallWitnessSync(Rt rt, int nextDepth, int spanId, string mname, Val ev, Val[] rest)
        {
            string target = ev.S + "." + mname;
            FuncInfo fi;
            if (rt._funcs.TryGetValue(target, out fi))
            {
                if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
                Val[] deps = ev.EvidenceDeps();
                Val[] all;
                if (deps.Length == 0) all = rest;
                else
                {
                    all = new Val[deps.Length + rest.Length];
                    Array.Copy(deps, 0, all, 0, deps.Length);
                    Array.Copy(rest, 0, all, deps.Length, rest.Length);
                }
                if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                    return fi.Fast(rt, nextDepth, all);
                return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
            }
            if (mname == "show") return Val.MakeString(ScalarOps.ShowScalar(rest[0]));
            Failure err;
            if (mname == "eq")
            {
                bool eq = KeyOps.Compare(rt, nextDepth - 1, rt.SpanAt(spanId), true, rest[0], rest[1], out err);
                if (err != null) throw new GuestPanicException(err);
                return Val.MakeBool(eq);
            }
            if (mname == "hash")
            {
                Box<long> hs = (Box<long>)rest[1].Obj;
                long nh = KeyOps.Hash(rt, nextDepth - 1, rt.SpanAt(spanId), hs.Value, rest[0], out err);
                if (err != null) throw new GuestPanicException(err);
                hs.Value = nh;
                return Val.Unit;
            }
            throw new InvalidOperationException("unknown witness method: " + target);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstGetIdx(Rt rt, int cid)
        {
            return rt._constSlots[cid];
        }
        public static Val ConstGetSync(Rt rt, string name, int spanId)
        {
            Val cached;
            if (rt._constCache.TryGetValue(name, out cached)) return cached;
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "missing constant " + name));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long UnboxI64(Val v) { return v.I; }
        [MethodImpl((MethodImplOptions)256)]
        public static double UnboxF64(Val v) { return BitConverter.Int64BitsToDouble(v.I); }
        [MethodImpl((MethodImplOptions)256)]
        public static bool UnboxBool(Val v) { return v.B; }
        [MethodImpl((MethodImplOptions)256)]
        public static int UnboxRune(Val v) { return v.TagInt; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val BoxI64(long v) { return Val.MakeInt(v); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val BoxF64(double v) { return ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v)); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val BoxBool(bool v) { return Val.MakeBool(v); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val BoxRune(int v) { return Val.MakeRune(v); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val UnitVal() { return Val.Unit; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val EmptyBytesVal() { return Val.EmptyBytesVal; }
        [ThreadStatic]
        private static Dictionary<string, Val> _litStrCache;
        [MethodImpl((MethodImplOptions)256)]
        public static Val StringVal(string s)
        {
            if (string.IsNullOrEmpty(s)) return Val.EmptyStr;
            Dictionary<string, Val> c = _litStrCache;
            Val v;
            if (c != null && c.TryGetValue(s, out v)) return v;
            return InternLitStringSlow(s);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static Val InternLitStringSlow(string s)
        {
            Dictionary<string, Val> c = _litStrCache;
            if (c == null) { c = new Dictionary<string, Val>(128, StringComparer.Ordinal); _litStrCache = c; }
            Val v = new Val { Kind = ValKind.String, S = s };
            if (c.Count < 4096) c[s] = v;
            return v;
        }
        public static Val BytesHexVal(string hex) { return Val.MakeBytes(BytesFromHex(hex)); }

        [MethodImpl((MethodImplOptions)256)]
        public static long AddI64(Rt rt, long a, long b, int spanId)
        {
            long r = unchecked(a + b);
            if (((a ^ r) & (b ^ r)) < 0L) ThrowOverflow(rt, spanId);
            return r;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long AddPosI64(Rt rt, long a, int k, int spanId)
        {
            long r = unchecked(a + (long)k);
            if (r < a) ThrowOverflow(rt, spanId);
            return r;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long SubI64(Rt rt, long a, long b, int spanId)
        {
            long r = unchecked(a - b);
            if (((a ^ b) & (a ^ r)) < 0L) ThrowOverflow(rt, spanId);
            return r;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long MulI64(Rt rt, long a, long b, int spanId)
        {
            long r = unchecked(a * b);
            ulong ua = (ulong)(a < 0L ? unchecked(-a) : a);
            ulong ub = (ulong)(b < 0L ? unchecked(-b) : b);
            if (((ua | ub) >> 31) != 0UL) CheckMulSlow(rt, a, b, r, spanId);
            return r;
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void CheckMulSlow(Rt rt, long a, long b, long r, int spanId)
        {
            if ((b != 0L && (a == long.MinValue && b == -1L || r / b != a))) ThrowOverflow(rt, spanId);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long DivI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) ThrowDivZero(rt, spanId);
            if (a == long.MinValue && b == -1L) ThrowOverflow(rt, spanId);
            return a / b;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long RemI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) ThrowDivZero(rt, spanId);
            if (a == long.MinValue && b == -1L) return 0L;
            return a % b;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long NegI64(Rt rt, long a, int spanId)
        {
            if (a == long.MinValue) ThrowOverflow(rt, spanId);
            return -a;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long ShlI64(Rt rt, long a, long b, int spanId)
        {
            if ((ulong)b >= 64UL) ThrowShift(rt, spanId);
            return a << (int)b;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long ShrI64(Rt rt, long a, long b, int spanId)
        {
            if ((ulong)b >= 64UL) ThrowShift(rt, spanId);
            return a >> (int)b;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long UshrI64(Rt rt, long a, long b, int spanId)
        {
            if ((ulong)b >= 64UL) ThrowShift(rt, spanId);
            return unchecked((long)(((ulong)a) >> (int)b));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long Rotr64(long x, long k)
        {
            return unchecked((long)BitOperations.RotateRight((ulong)x, (int)k));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long Rotl64(long x, long k)
        {
            return unchecked((long)BitOperations.RotateLeft((ulong)x, (int)k));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long MuxIdx(long idx, long[] vals, int numCases, int defPos)
        {
            if ((ulong)idx < (ulong)numCases) return vals[(int)idx];
            return vals[defPos];
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long WrappingDivI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) ThrowDivZero(rt, spanId);
            return ScalarOps.WrappingDiv(a, b);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long WrappingRemI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) ThrowDivZero(rt, spanId);
            return ScalarOps.WrappingRem(a, b);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long SaturatingAddI64(long a, long b) { return ScalarOps.SaturatingAdd(a, b); }
        [MethodImpl((MethodImplOptions)256)]
        public static long SaturatingSubI64(long a, long b) { return ScalarOps.SaturatingSub(a, b); }
        [MethodImpl((MethodImplOptions)256)]
        public static long SaturatingMulI64(long a, long b) { return ScalarOps.SaturatingMul(a, b); }
        [MethodImpl((MethodImplOptions)256)]
        public static long SaturatingDivI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) ThrowDivZero(rt, spanId);
            return ScalarOps.SaturatingDiv(a, b);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long SaturatingNegI64(long a) { return a == long.MinValue ? long.MaxValue : -a; }
        public static Val CheckedAddOpt(long a, long b) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedAdd(a, b, out r), r); }
        public static Val CheckedSubOpt(long a, long b) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedSub(a, b, out r), r); }
        public static Val CheckedMulOpt(long a, long b) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedMul(a, b, out r), r); }
        public static Val CheckedDivOpt(long a, long b) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedDiv(a, b, out r), r); }
        public static Val CheckedRemOpt(long a, long b) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedRem(a, b, out r), r); }
        public static Val CheckedShlOpt(long a, long b) { bool ok = (ulong)b < 64UL; return ScalarOps.IntOpt(ok, ok ? unchecked(a << (int)b) : 0L); }
        public static Val CheckedShrOpt(long a, long b) { bool ok = (ulong)b < 64UL; return ScalarOps.IntOpt(ok, ok ? (a >> (int)b) : 0L); }
        public static Val CheckedUshrOpt(long a, long b) { bool ok = (ulong)b < 64UL; return ScalarOps.IntOpt(ok, ok ? unchecked((long)((ulong)a >> (int)b)) : 0L); }
        public static Val CheckedNegOpt(long a) { long r; return ScalarOps.IntOpt(ScalarOps.CheckedNeg(a, out r), r); }
        public static Val I64ToStr(long v) { return Val.MakeString(v.ToString(CultureInfo.InvariantCulture)); }
        public static Val F64ToStr(double v) { return Val.MakeString(FloatFmt.Format(v)); }
        public static Val BoolToStr(bool v) { return Val.MakeString(v ? "true" : "false"); }
        public static Val RuneToStr(int v) { return Val.MakeString(ScalarOps.RuneString(v)); }
        public static Val ShowScalarVal(Val v) { return v.Kind == ValKind.String ? v : Val.MakeString(ScalarOps.ShowScalar(v)); }
        [MethodImpl((MethodImplOptions)256)]
        public static long F64ToInt(Rt rt, double f, int spanId)
        {
            double limit = 9223372036854775808.0;
            if (double.IsNaN(f) || f < -limit || f >= limit) ThrowFloatToInt(rt, spanId);
            return (long)f;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long F64ToBits(double f) { return BitConverter.DoubleToInt64Bits(f); }
        [MethodImpl((MethodImplOptions)256)]
        public static double F64FromBits(long bits) { return BitConverter.Int64BitsToDouble(bits); }

        [MethodImpl((MethodImplOptions)256)]
        public static long ColLenI64(Val recv)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.List) return (long)c.ListLen();
            if (c.Kind == ValKind.Bytes && c.S != null) return c.TagInt;
            if (c.Kind == ValKind.Bytes || c.Kind == ValKind.Slice) return (long)c.RawBytes().Length;
            return ColOps.LengthOf(c);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetDirectI64(Rt rt, Val recv, long idx, int spanId)
        {
            if (recv.S != null)
            {
                if ((ulong)idx >= (ulong)(uint)recv.TagInt) ThrowOob(rt, spanId);
                return ViewByte(recv, (int)idx);
            }
            byte[] raw = (byte[])recv.Obj;
            if ((ulong)idx >= (ulong)(uint)raw.Length) ThrowOob(rt, spanId);
            return (long)Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(raw), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetUncheckedI64(Val recv, long idx)
        {
            if (recv.S != null) return ViewByte(recv, (int)idx);
            return (long)Unsafe.Add(ref MemoryMarshal.GetArrayDataReference((byte[])recv.Obj), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetI64(Rt rt, Val recv, long idx, int spanId)
        {
            if (recv.Kind == ValKind.ByteBuilder)
            {
                ByteBuf bb = (ByteBuf)recv.Obj;
                if ((ulong)idx >= (ulong)(uint)bb.Len)
                {
                    if (bb.Frozen) ByteBuf.ThrowFrozen();
                    ThrowOob(rt, spanId);
                }
                return (long)bb.Data[(int)idx];
            }
            byte[] raw = ColOps.AsView(recv);
            if ((ulong)idx >= (ulong)(uint)raw.Length) ThrowOob(rt, spanId);
            return (long)Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(raw), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetOffI64(Rt rt, Val recv, long baseIdx, long off, int spanId)
        {
            long idx = unchecked(baseIdx + off);
            if (((baseIdx ^ idx) & (off ^ idx)) < 0L) ThrowOverflow(rt, spanId);
            byte[] raw = ColOps.AsView(recv);
            if ((ulong)idx >= (ulong)(uint)raw.Length) ThrowOob(rt, spanId);
            return (long)Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(raw), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetU64LEFast(Rt rt, Val recv, long idx, int spanId)
        {
            byte[] raw = (byte[])recv.Obj;
            int len = raw.Length;
            if (len < 8 || (ulong)idx > (ulong)(uint)(len - 8)) ThrowOob(rt, spanId);
            long v = Unsafe.ReadUnaligned<long>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(raw), (nint)idx));
            return BitConverter.IsLittleEndian ? v : BinaryPrimitives.ReverseEndianness(v);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long BytesGetU64LE(Rt rt, Val recv, long idx, int spanId)
        {
            byte[] raw = ColOps.AsView(recv);
            int len = raw.Length;
            if (len < 8 || (ulong)idx > (ulong)(uint)(len - 8)) ThrowOob(rt, spanId);
            long v = Unsafe.ReadUnaligned<long>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(raw), (nint)idx));
            return BitConverter.IsLittleEndian ? v : BinaryPrimitives.ReverseEndianness(v);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val StrBytesView(Val s)
        {
            // Only emitted for local len/byte_at/index uses. Validate at the
            // conversion site, just as StrictUtf8.GetBytes would.
            int count = ScalarOps.StrictUtf8.GetByteCount(s.S);
            return new Val { Kind = ValKind.Bytes, S = s.S, TagInt = count };
        }

        private static long ViewByte(Val view, int index)
        {
            string s = view.S;
            if (view.TagInt == s.Length) return s[index];
            byte[] cached = Volatile.Read(ref view.Obj) as byte[];
            if (cached != null) return cached[index];
            // Remember the last scalar boundary for sequential scans. A
            // backwards read materializes and caches UTF-8 bytes once to stay O(n).
            long cursor = Interlocked.Read(ref view.I);
            int offset = (int)(cursor >> 32);
            int pos = (int)cursor;
            if (index < offset)
            {
                cached = ScalarOps.StrictUtf8.GetBytes(s);
                Volatile.Write(ref view.Obj, cached);
                return cached[index];
            }
            Span<byte> encoded = stackalloc byte[4];
            while (true)
            {
                System.Text.Rune rune = System.Text.Rune.GetRuneAt(s, pos);
                int width = rune.Utf8SequenceLength;
                if (index - offset < width)
                {
                    Interlocked.Exchange(ref view.I, ((long)offset << 32) | (uint)pos);
                    rune.EncodeToUtf8(encoded);
                    return encoded[index - offset];
                }
                offset += width;
                pos += rune.Utf16SequenceLength;
            }
        }

        public static Val StrToBytes(Val s) { return Val.MakeBytes(ScalarOps.StrictUtf8.GetBytes(s.S)); }
        [MethodImpl((MethodImplOptions)256)]
        public static long StrByteLenI64(Val v)
        {
            string s = v.S;
            int n = s.Length;
            for (int i = 0; i < n; i++)
            {
                if (s[i] >= 0x80) return (long)ScalarOps.StrictUtf8.GetByteCount(s);
            }
            return (long)n;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long StrRuneLenI64(Val v)
        {
            string s = v.S;
            int n = s.Length;
            int count = 0;
            for (int i = 0; i < n; i++)
            {
                if (!char.IsLowSurrogate(s[i])) count++;
            }
            return (long)count;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val StrConcat(Val a, Val b) { return Val.MakeString(a.S + b.S); }
        [MethodImpl((MethodImplOptions)256)]
        public static bool ValStrEq(Val a, Val b) { return string.Equals(a.S, b.S, StringComparison.Ordinal); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val BytesToStringFast(Val recv)
        {
            byte[] raw = ColOps.AsView(recv);
            if (raw.Length == 0) return Val.OkEmptyStr;
            try { return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(raw))); }
            catch (DecoderFallbackException) { return Val.Err(Val.MakeString("invalid UTF-8")); }
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val RangeMake(long lo, long hi, bool incl) { return Val.MakeRange(lo, hi, incl); }
        public static Val SubscriptRange(Rt rt, int spanId, Val recv, long lo, long hi, bool incl)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Bytes)
            {
                byte[] raw = c.RawBytes();
                if (lo < 0L || lo > hi || hi > (long)raw.Length || (incl && hi == (long)raw.Length))
                    ThrowSliceOob(rt, spanId);
                int end = (int)(incl ? hi + 1L : hi);
                int len = end - (int)lo;
                if (len == 0) return Val.EmptyBytesVal;
                byte[] res = new byte[len];
                Buffer.BlockCopy(raw, (int)lo, res, 0, len);
                return Val.MakeBytes(res);
            }
            int sz = c.ListLen();
            if (lo < 0L || lo > hi || hi > (long)sz || (incl && hi == (long)sz))
                ThrowSliceOob(rt, spanId);
            int lend = (int)(incl ? hi + 1L : hi);
            List<Val> lres = new List<Val>(lend - (int)lo);
            for (int i = (int)lo; i < lend; i++) lres.Add(c.ListGetVal(i));
            return Val.MakeList(lres);
        }
        public static Val SliceBorrowRange(Rt rt, int spanId, Val recv, long lo, long hi, bool incl)
        {
            byte[] view = ColOps.AsView(recv);
            if (lo < 0L || lo > hi || hi > (long)view.Length || (incl && hi == (long)view.Length))
                ThrowSliceOob(rt, spanId);
            int end = (int)(incl ? hi + 1L : hi);
            int len = end - (int)lo;
            if (len == 0) return Val.MakeSlice(Val.EmptyBytes);
            byte[] res = new byte[len];
            Buffer.BlockCopy(view, (int)lo, res, 0, len);
            return Val.MakeSlice(res);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static ByteBuf ByteBufOf(Val recv)
        {
            return (ByteBuf)(recv.Kind == ValKind.ByteBuilder ? recv.Obj : ColOps.Contents(recv).Obj);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushByte(Rt rt, Val recv, long b, int spanId)
        {
            if ((ulong)b > 255UL) ThrowByteRange(rt, spanId);
            ((ByteBuf)recv.Obj).PushByte((byte)b);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushByteUnchecked(Val recv, long b)
        {
            ((ByteBuf)recv.Obj).PushByte((byte)b);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushU64LE(Val recv, long v)
        {
            ((ByteBuf)recv.Obj).PushU64LE(v);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushBytes8(Val recv, long b0, long b1, long b2, long b3, long b4, long b5, long b6, long b7)
        {
            ((ByteBuf)recv.Obj).PushBytes8((byte)b0, (byte)b1, (byte)b2, (byte)b3, (byte)b4, (byte)b5, (byte)b6, (byte)b7);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void ByteBufSetByte(Rt rt, Val recv, long idx, long b, int spanId)
        {
            if ((ulong)b > 255UL) ThrowByteRange(rt, spanId);
            ByteBuf buf = (ByteBuf)recv.Obj;
            if ((ulong)idx >= (ulong)(uint)buf.Len)
            {
                if (buf.Frozen) ByteBuf.ThrowFrozen();
                ThrowOob(rt, spanId);
            }
            buf.Data[(int)idx] = (byte)b;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushString(Val recv, Val s)
        {
            ((ByteBuf)recv.Obj).PushString(s.S);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushLit(Val recv, string s)
        {
            ((ByteBuf)recv.Obj).PushString(s);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushI64(Val recv, long v)
        {
            ((ByteBuf)recv.Obj).PushI64(v);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void ByteBufPushSlice(Val recv, Val sl)
        {
            ((ByteBuf)recv.Obj).PushBytes(ColOps.AsView(sl));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long[] RowI64(Rt rt, long[][] tbl, long idx, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)tbl.Length) ThrowOob(rt, spanId);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(tbl), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long ArrGetI64(Rt rt, long[] arr, long idx, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)arr.Length) ThrowOob(rt, spanId);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(arr), (nint)idx);
        }
        private static readonly long[] EmptyI64Arr = new long[0];

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static FastListI64 FastListI64New() { return new FastListI64(); }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long[] UnwrapI64List(Val recv, out int len)
        {
            Val c = recv.Kind == ValKind.Mutable ? ((MutCol)recv.Obj).Content : recv;
            if (c.PKind == 1)
            {
                len = c.TagInt;
                return (long[])c.Obj;
            }
            return UnwrapI64ListBoxed(c, out len);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static long[] UnwrapI64ListBoxed(Val c, out int len)
        {
            List<Val> xs = (List<Val>)c.Obj;
            int n = xs.Count;
            len = n;
            if (n == 0) return EmptyI64Arr;
            long[] arr = new long[n];
            for (int i = 0; i < n; i++) arr[i] = xs[i].I;
            return arr;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long[] FlArrOf(FastListI64 fl, out int len)
        {
            len = fl.Len;
            return fl.Arr;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long FlArrGet(Rt rt, long[] arr, int len, long idx, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)len) ThrowOob(rt, spanId);
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(arr), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long FlArrGetUnchecked(long[] arr, long idx)
        {
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(arr), (nint)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val FlArrGetOpt(long[] arr, int len, long idx)
        {
            if ((ulong)idx >= (ulong)(uint)len) return Val.NoneVal;
            return Val.SomeI64(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(arr), (nint)idx));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long MutListGetI64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ((MutCol)recv.Obj).Content;
            if (c.PKind == 1)
            {
                if ((ulong)idx >= (ulong)(uint)c.TagInt) ThrowOob(rt, spanId);
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference((long[])c.Obj), (nint)idx);
            }
            return ListGetI64Slow(rt, c, idx, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static long ListGetI64Slow(Rt rt, Val c, long idx, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)c.ListLen()) ThrowOob(rt, spanId);
            return c.ListGetI64((int)idx);
        }

        [MethodImpl((MethodImplOptions)256)]
        public static long ListGetI64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.List)
            {
                if (c.PKind == 1)
                {
                    if ((ulong)idx >= (ulong)c.TagInt) ThrowOob(rt, spanId);
                    return ((long[])c.Obj)[(int)idx];
                }
                if ((ulong)idx >= (ulong)c.ListLen()) ThrowOob(rt, spanId);
                return c.ListGetI64((int)idx);
            }
            return BytesGetI64(rt, c, idx, spanId);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static double ListGetF64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            if (c.PKind == 2)
            {
                if ((ulong)idx >= (ulong)c.TagInt) ThrowOob(rt, spanId);
                return ((double[])c.Obj)[(int)idx];
            }
            if ((ulong)idx >= (ulong)c.ListLen()) ThrowOob(rt, spanId);
            return c.ListGetF64((int)idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val ListGetVal(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = recv.Kind == ValKind.List ? recv : ColOps.Contents(recv);
            if (c.Kind == ValKind.List)
            {
                if (c.PKind == 0)
                {
                    List<Val> xs = (List<Val>)c.Obj;
                    if ((ulong)idx >= (ulong)(uint)xs.Count) ThrowOob(rt, spanId);
                    return xs[(int)idx];
                }
                if ((ulong)idx >= (ulong)(uint)c.TagInt) ThrowOob(rt, spanId);
                return c.ListGetVal((int)idx);
            }
            return Val.MakeInt(BytesGetI64(rt, c, idx, spanId));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val ListGetOptVal(Val recv, long idx)
        {
            Val c = recv.Kind == ValKind.List ? recv : ColOps.Contents(recv);
            if (c.PKind == 0)
            {
                List<Val> xs = (List<Val>)c.Obj;
                if ((ulong)idx >= (ulong)(uint)xs.Count) return Val.NoneVal;
                return Val.Some(xs[(int)idx]);
            }
            if ((ulong)idx >= (ulong)(uint)c.TagInt) return Val.NoneVal;
            if (c.PKind == 1) return Val.SomeI64(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference((long[])c.Obj), (nint)idx));
            return Val.Some(c.ListGetVal((int)idx));
        }
        public static Val ListJoin(Val recv, Val sep)
        {
            Val c = ColOps.Contents(recv);
            int sz = c.ListLen();
            if (sz == 0) return Val.EmptyStr;
            if (sz == 1) return c.ListGetVal(0);
            string[] parts = new string[sz];
            for (int i = 0; i < sz; i++) parts[i] = c.ListGetVal(i).S;
            return Val.MakeString(string.Join(sep.S, parts));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Join2(Val a, Val b, Val sep)
        {
            string sp = sep.S;
            return Val.MakeString(sp.Length == 0 ? string.Concat(a.S, b.S) : string.Concat(a.S, sp, b.S));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Join3(Val a, Val b, Val c, Val sep)
        {
            string sp = sep.S;
            return Val.MakeString(sp.Length == 0 ? string.Concat(a.S, b.S, c.S) : string.Join(sp, new string[] { a.S, b.S, c.S }));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Join4(Val a, Val b, Val c, Val d, Val sep)
        {
            string sp = sep.S;
            return Val.MakeString(sp.Length == 0 ? string.Concat(a.S, b.S, c.S, d.S) : string.Join(sp, new string[] { a.S, b.S, c.S, d.S }));
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ListSnapshot(Val recv) { return ColOps.Contents(recv).ListCopy(); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void MutListSetI64(Rt rt, Val recv, long idx, long val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PKind == 1)
            {
                if ((ulong)idx >= (ulong)(uint)c.TagInt) ThrowOob(rt, spanId);
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference((long[])c.Obj), (nint)idx) = val;
                m.Version++;
                return;
            }
            MutListSetI64Slow(rt, m, c, idx, val, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void MutListSetI64Slow(Rt rt, MutCol m, Val c, long idx, long val, int spanId)
        {
            if ((ulong)idx >= (ulong)(uint)c.ListLen()) ThrowOob(rt, spanId);
            c.ListSetI64((int)idx, val);
            m.Version++;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void MutListSetF64(Rt rt, Val recv, long idx, double val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PKind == 2)
            {
                if ((ulong)idx >= (ulong)c.TagInt) ThrowOob(rt, spanId);
                ((double[])c.Obj)[(int)idx] = val;
                m.Version++;
                return;
            }
            if ((ulong)idx >= (ulong)c.ListLen()) ThrowOob(rt, spanId);
            c.ListSetF64((int)idx, val);
            m.Version++;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void MutListSetVal(Rt rt, Val recv, long idx, Val val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if ((ulong)idx >= (ulong)c.ListLen()) ThrowOob(rt, spanId);
            c.ListSetVal((int)idx, val);
            m.Version++;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void MutListPushI64(Val recv, long val)
        {
            if (recv.Kind == ValKind.Mutable)
            {
                MutCol m = (MutCol)recv.Obj;
                m.Content.ListPushI64(val);
                m.Version++;
                return;
            }
            ColOps.Contents(recv).ListPushI64(val);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void MutListPushF64(Val recv, double val)
        {
            if (recv.Kind == ValKind.Mutable)
            {
                MutCol m = (MutCol)recv.Obj;
                m.Content.ListPushF64(val);
                m.Version++;
                return;
            }
            ColOps.Contents(recv).ListPushF64(val);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void MutListPushVal(Val recv, Val val)
        {
            if (recv.Kind == ValKind.Mutable)
            {
                MutCol m = (MutCol)recv.Obj;
                m.Content.ListPushVal(val);
                m.Version++;
                return;
            }
            ColOps.Contents(recv).ListPushVal(val);
        }
        public static void MutListPopDiscard(Val recv)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PKind == 0)
            {
                List<Val> items = (List<Val>)c.Obj;
                if (items.Count == 0) return;
                items.RemoveAt(items.Count - 1); // also clears the reference
            }
            else
            {
                if (c.TagInt == 0) return;
                c.TagInt--;
            }
            m.Version++;
        }

        public static Val MutListPopVal(Val recv)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PKind == 1)
            {
                if (c.TagInt == 0) return Val.NoneVal;
                c.TagInt--;
                m.Version++;
                return Val.SomeI64(((long[])c.Obj)[c.TagInt]);
            }
            Val last = c.ListPopVal();
            if (last == null) return Val.NoneVal;
            m.Version++;
            return Val.Some(last);
        }
        public static Val ListMakeI64(long[] vals)
        {
            return new Val { Kind = ValKind.List, PKind = 1, Obj = vals, TagInt = vals.Length };
        }
        public static Val ListMakeF64(double[] vals)
        {
            return new Val { Kind = ValKind.List, PKind = 2, Obj = vals, TagInt = vals.Length };
        }
        public static Val ListMakeFast(Val[] vals) { return Val.MakeList(new List<Val>(vals)); }
        public static Val CollectionNewFast(int kind)
        {
            switch (kind)
            {
                case 0: return Val.EmptyBytesVal;
                case 1: return Val.MakeList(new List<Val>());
                case 2: return Val.MakeSet(new Table());
                case 3: return Val.MakeMap(new Table());
                case 4: return Val.MakeMutable(Val.MakeList(new List<Val>()));
                case 5: return Val.MakeMutable(Val.MakeSet(new Table()));
                case 6: return Val.MakeMutable(Val.MakeMap(new Table()));
                case 7: return Val.MakeListI64(8);
                case 8: return Val.MakeListF64(8);
                case 9: return Val.MakeMutable(Val.MakeListI64(8));
                case 10: return Val.MakeMutable(Val.MakeListF64(8));
                default: throw new InvalidOperationException("bad collection kind " + kind);
            }
        }
        public static Val BuilderNewKind(int kind)
        {
            switch (kind)
            {
                case 0: return Val.MakeByteBuilder();
                case 1: return Val.MakeBuilder(Val.MakeList(new List<Val>()));
                case 2: return Val.MakeBuilder(Val.MakeSet(new Table()));
                case 3: return Val.MakeBuilder(Val.MakeMap(new Table()));
                case 5: return Val.MakeBuilder(Val.MakeListI64(8));
                case 6: return Val.MakeBuilder(Val.MakeListF64(8));
                default: throw new InvalidOperationException("bad builder kind " + kind);
            }
        }
        public static Val BuilderNewRecord(Val rec) { return Val.MakeBuilder(rec); }

        // Direct String/Int Map & Set helpers (zero Val[] / Frame / UTF-8 byte[] alloc)
        public static Val MapGetStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            int slot = KeyOps.LookupStr(t, h, s);
            return slot < 0 ? Val.NoneVal : t.Nodes[slot].SomeItemVal();
        }
        public static bool MapContainsStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            return KeyOps.LookupStr(t, h, s) >= 0;
        }
        public static Val MapInsertStr(Val recv, Val keyStr, Val item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            int slot = KeyOps.LookupStr(t, h, s);
            ColOps.Changed(recv);
            if (slot < 0) { t.Add(h, keyStr, item); return Val.NoneVal; }
            Val prev = t.Nodes[slot].SomeItemVal();
            t.ReplaceAt(slot, item);
            return prev;
        }
        public static void MapInsertStrVoid(Val recv, Val keyStr, Val item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            int slot = KeyOps.LookupStr(t, h, s);
            ColOps.Changed(recv);
            if (slot < 0) t.Add(h, keyStr, item);
            else t.ReplaceAt(slot, item);
        }
        public static Val MapRemoveStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            int slot = KeyOps.LookupStr(t, h, s);
            if (slot < 0) return Val.NoneVal;
            Val prev = t.Nodes[slot].SomeItemVal();
            t.RemoveAt(slot);
            ColOps.Changed(recv);
            return prev;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MapGetI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            return slot < 0 ? Val.NoneVal : t.Nodes[slot].SomeItemVal();
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static bool MapContainsI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            return KeyOps.LookupI64(t, h, key) >= 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MapInsertI64(Val recv, long key, Val item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            ColOps.Changed(recv);
            if (slot < 0) { t.AddI64Val(h, key, item); return Val.NoneVal; }
            Val prev = t.Nodes[slot].SomeItemVal();
            t.ReplaceAt(slot, item);
            return prev;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void MapInsertI64Void(Val recv, long key, Val item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            ColOps.Changed(recv);
            if (slot < 0) t.AddI64Val(h, key, item);
            else t.ReplaceAt(slot, item);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MapInsertI64I64(Val recv, long key, long item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            ColOps.Changed(recv);
            if (slot < 0) { t.AddI64I64(h, key, item); return Val.NoneVal; }
            Val prev = t.Nodes[slot].SomeItemVal();
            t.ReplaceAtI64(slot, item);
            return prev;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void MapInsertI64I64Void(Val recv, long key, long item)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            ColOps.Changed(recv);
            if (slot < 0) t.AddI64I64(h, key, item);
            else t.ReplaceAtI64(slot, item);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MapRemoveI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            if (slot < 0) return Val.NoneVal;
            Val prev = t.Nodes[slot].SomeItemVal();
            t.RemoveAt(slot);
            ColOps.Changed(recv);
            return prev;
        }
        public static bool SetContainsStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            return KeyOps.LookupStr(t, h, s) >= 0;
        }
        public static bool SetInsertStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            if (KeyOps.LookupStr(t, h, s) >= 0) return false;
            t.Add(h, keyStr, Val.Unit);
            ColOps.Changed(recv);
            return true;
        }
        public static bool SetRemoveStr(Val recv, Val keyStr)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            string s = keyStr.S;
            long h = KeyOps.HashString(KeyOps.FnvOffset, s);
            int slot = KeyOps.LookupStr(t, h, s);
            if (slot < 0) return false;
            t.RemoveAt(slot);
            ColOps.Changed(recv);
            return true;
        }
        public static bool SetContainsI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            return KeyOps.LookupI64(t, h, key) >= 0;
        }
        public static bool SetInsertI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            if (KeyOps.LookupI64(t, h, key) >= 0) return false;
            t.AddI64Val(h, key, Val.Unit);
            ColOps.Changed(recv);
            return true;
        }
        public static bool SetRemoveI64(Val recv, long key)
        {
            Table t = (Table)ColOps.Contents(recv).Obj;
            long h = KeyOps.WriteInt(KeyOps.FnvOffset, key);
            int slot = KeyOps.LookupI64(t, h, key);
            if (slot < 0) return false;
            t.RemoveAt(slot);
            ColOps.Changed(recv);
            return true;
        }
        internal static Val MapEntriesFromTable(Table t)
        {
            int n = t.Count;
            List<Val> es = new List<Val>(n);
            TableNode[] nodes = t.Nodes;
            for (int cur = t.OrderHead; cur >= 0; cur = nodes[cur].OrderNext)
            {
                ref TableNode e = ref nodes[cur];
                es.Add((e.Key == null && e.Item == null)
                    ? Val.MakeTupleII(e.KeyI64, e.ItemI64)
                    : Val.MakeTuple2(e.KeyVal(), e.ItemVal()));
            }
            return Val.MakeList(es);
        }
        public static Val MapEntries(Val recv)
        {
            return MapEntriesFromTable((Table)ColOps.Contents(recv).Obj);
        }
        public static Val TableSnapshot(Val recv)
        {
            Val c = ColOps.Contents(recv);
            Table cp = ((Table)c.Obj).Clone();
            return c.Kind == ValKind.Map ? Val.MakeMap(cp) : Val.MakeSet(cp);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static ClassData ClassDataOf(Val recv) { return (ClassData)recv.Obj; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val CdGetVal(ClassData cd, int idx)
        {
            byte k = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimKinds), idx);
            if (k == 0) return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.Arr), idx);
            if (k == 1) return Val.MakeInt(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx));
            return ScalarOps.FloatFromBits(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long CdGetI64(ClassData cd, int idx)
        {
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static double CdGetF64(ClassData cd, int idx)
        {
            return Unsafe.As<long, double>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void CdSetVal(ClassData cd, int idx, Val v)
        {
            if (v.Kind == ValKind.Int)
            {
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx) = v.I;
                ref byte pk = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimKinds), idx);
                if (pk != 1) { pk = 1; Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.Arr), idx) = null; }
                return;
            }
            if (v.Kind == ValKind.Float || v.Kind == ValKind.NaN)
            {
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx) = v.I;
                ref byte pk = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimKinds), idx);
                if (pk != 2) { pk = 2; Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.Arr), idx) = null; }
                return;
            }
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimKinds), idx) = 0;
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.Arr), idx) = v;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void CdSetI64(ClassData cd, int idx, long v)
        {
            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx) = v;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void CdSetF64(ClassData cd, int idx, double v)
        {
            Unsafe.As<long, double>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(cd.PrimBits), idx)) = v;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val MutexGuardGet(Val guard) { return ((MutexObj)guard.Obj).Contents; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void MutexGuardSet(Val guard, Val v) { ((MutexObj)guard.Obj).Contents = v; }

        // ---- Wave 6.5b Unboxed Atomic & Defer/Recover Guard helpers ----
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val AtomicNew(Val init) { return Val.MakeAtomic(init); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val AtomicLoadVal(Val a) { return ((Box<Val>)a.Obj).Value; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long AtomicLoadI64(Val a) { return ((Box<Val>)a.Obj).Value.I; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static bool AtomicLoadBool(Val a) { return ((Box<Val>)a.Obj).Value.B; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void AtomicStoreVal(Val a, Val v) { ((Box<Val>)a.Obj).Value = v; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long AtomicFetchAddI64(Rt rt, Val a, long delta, int spanId)
        {
            Box<Val> cell = (Box<Val>)a.Obj;
            long oa = cell.Value.I;
            long r = unchecked(oa + delta);
            if (((oa ^ r) & (delta ^ r)) < 0L) ThrowOverflow(rt, spanId);
            cell.Value = Val.MakeInt(r);
            return oa;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val AtomicCompareExchange(Val a, Val expected, Val desired)
        {
            Box<Val> cell = (Box<Val>)a.Obj;
            Val old = cell.Value;
            bool eq = old.Kind == ValKind.Int ? (old.I == expected.I) : (old.B == expected.B);
            if (!eq) return Val.Err(old);
            cell.Value = desired;
            return Val.Ok(old);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void PushGuardOverflow(ref UnboxGuard g, UnboxGuardSlot s)
        {
            int idx = g.Count - 4;
            UnboxGuardSlot[] ov = g.Overflow;
            if (ov == null) { ov = new UnboxGuardSlot[8]; g.Overflow = ov; }
            else if (idx >= ov.Length) { Array.Resize(ref ov, ov.Length * 2); g.Overflow = ov; }
            ov[idx] = s;
            g.Count++;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static void PushGuardSlot(ref UnboxGuard g, UnboxGuardSlot s)
        {
            int n = g.Count;
            if (n == 0) { g.S0 = s; g.Count = 1; }
            else if (n == 1) { g.S1 = s; g.Count = 2; }
            else if (n == 2) { g.S2 = s; g.Count = 3; }
            else if (n == 3) { g.S3 = s; g.Count = 4; }
            else PushGuardOverflow(ref g, s);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static UnboxGuardSlot PopGuardSlot(ref UnboxGuard g)
        {
            int n = g.Count - 1;
            g.Count = n;
            if (n == 0) { UnboxGuardSlot r = g.S0; g.S0.Val0 = null; return r; }
            if (n == 1) { UnboxGuardSlot r = g.S1; g.S1.Val0 = null; return r; }
            if (n == 2) { UnboxGuardSlot r = g.S2; g.S2.Val0 = null; return r; }
            if (n == 3) { UnboxGuardSlot r = g.S3; g.S3.Val0 = null; return r; }
            UnboxGuardSlot ro = g.Overflow[n - 4];
            g.Overflow[n - 4].Val0 = null;
            return ro;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardPushDefer(ref UnboxGuard g, Val cb)
        {
            PushGuardSlot(ref g, new UnboxGuardSlot { Kind = 0, Val0 = cb });
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardPushDefer0(ref UnboxGuard g, int fid)
        {
            PushGuardSlot(ref g, new UnboxGuardSlot { Kind = -1, Fid = fid });
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardPushDefer1(ref UnboxGuard g, int fid, Val c0)
        {
            PushGuardSlot(ref g, new UnboxGuardSlot { Kind = -2, Fid = fid, Val0 = c0 });
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardPushHandler(ref UnboxGuard g, int handlerOrd)
        {
            PushGuardSlot(ref g, new UnboxGuardSlot { Kind = handlerOrd });
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardPopHandler(ref UnboxGuard g)
        {
            PopGuardSlot(ref g);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static void InvokeDeferSlot(Rt rt, int depth, int spanId, UnboxGuardSlot s)
        {
            if (!rt._bounded && rt._maxDepth > 260 && depth < 256)
            {
                if (s.Kind == -2)
                {
                    FuncInfo fi = rt._funcArr[s.Fid];
                    if (fi.FastV_V != null) { fi.FastV_V(rt, depth, s.Val0); return; }
                    if (fi.Fast != null) { fi.Fast(rt, depth, new Val[] { s.Val0 }); return; }
                }
                else if (s.Kind == -1)
                {
                    FuncInfo fi = rt._funcArr[s.Fid];
                    if (fi.Fast0_V != null) { fi.Fast0_V(rt, depth); return; }
                    if (fi.Fast != null) { fi.Fast(rt, depth, Val.EmptyVals); return; }
                }
            }
            Val cb = s.Kind == 0 ? s.Val0 : (s.Kind == -1 ? ClosureMakeIdx0(rt, s.Fid) : ClosureMakeIdx1(rt, s.Fid, s.Val0));
            CallIndirect0(rt, depth, spanId, cb);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void UnboxGuardRunDefer(Rt rt, int depth, ref UnboxGuard g, int spanId)
        {
            UnboxGuardSlot s = PopGuardSlot(ref g);
            InvokeDeferSlot(rt, depth, spanId, s);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static int UnboxGuardUnwind(Rt rt, int depth, ref UnboxGuard g, GuestPanicException gp, out Val outFailure)
        {
            Failure combined = gp.Failure;
            while (g.Count > 0)
            {
                UnboxGuardSlot s = PopGuardSlot(ref g);
                if (s.Kind > 0)
                {
                    outFailure = Val.MakeFailure(combined);
                    return s.Kind;
                }
                try
                {
                    InvokeDeferSlot(rt, depth, 0, s);
                }
                catch (GuestPanicException dgp)
                {
                    Failure err = dgp.Failure;
                    List<SuppressedItem> sups = new List<SuppressedItem>(combined.Suppressed);
                    sups.Add(new SuppressedItem(err.Primary, err.At));
                    sups.AddRange(err.Suppressed);
                    combined = new Failure(combined.Primary, sups, combined.At);
                }
            }
            outFailure = null;
            if (object.ReferenceEquals(combined, gp.Failure)) return 0;
            throw new GuestPanicException(combined);
        }

        // ---- Wave 4 & 6.5b Unboxed Vector128 SIMD helpers (U8x16 / I32x4 / I64x2 / F64x2) ----
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val BoxU8x16(SimdU8x16 v)
        {
            Vector128<long> b = v.V.AsInt64();
            long lo = b.GetElement(0), hi = b.GetElement(1);
            if (!BitConverter.IsLittleEndian)
            {
                lo = BinaryPrimitives.ReverseEndianness(lo);
                hi = BinaryPrimitives.ReverseEndianness(hi);
            }
            return Val.MakeSimd(0, lo, hi);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 UnboxU8x16(Val v)
        {
            long lo = v.I, hi = v.SimdHi();
            if (!BitConverter.IsLittleEndian)
            {
                lo = BinaryPrimitives.ReverseEndianness(lo);
                hi = BinaryPrimitives.ReverseEndianness(hi);
            }
            return new SimdU8x16(Vector128.Create(lo, hi).AsByte());
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val BoxI32x4(SimdI32x4 v)
        {
            if (!BitConverter.IsLittleEndian)
            {
                long lo = ((long)v.V.GetElement(0) & 0xffffffffL) | (((long)v.V.GetElement(1) & 0xffffffffL) << 32);
                long hi = ((long)v.V.GetElement(2) & 0xffffffffL) | (((long)v.V.GetElement(3) & 0xffffffffL) << 32);
                return Val.MakeSimd(1, lo, hi);
            }
            Vector128<long> b = v.V.AsInt64();
            return Val.MakeSimd(1, b.GetElement(0), b.GetElement(1));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 UnboxI32x4(Val v)
        {
            long lo = v.I, hi = v.SimdHi();
            if (!BitConverter.IsLittleEndian)
            {
                return new SimdI32x4(Vector128.Create((int)lo, (int)(lo >> 32), (int)hi, (int)(hi >> 32)));
            }
            return new SimdI32x4(Vector128.Create(lo, hi).AsInt32());
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdU8x16ToI32x4(SimdU8x16 a) { return new SimdI32x4(a.V.AsInt32()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdU8x16ToI64x2(SimdU8x16 a) { return new SimdI64x2(a.V.AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdU8x16ToF64x2(SimdU8x16 a) { return new SimdF64x2(a.V.AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdI32x4ToU8x16(SimdI32x4 a) { return new SimdU8x16(a.V.AsByte()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI32x4ToI64x2(SimdI32x4 a) { return new SimdI64x2(a.V.AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdI32x4ToF64x2(SimdI32x4 a) { return new SimdF64x2(a.V.AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdI64x2ToU8x16(SimdI64x2 a) { return new SimdU8x16(a.V.AsByte()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI64x2ToI32x4(SimdI64x2 a) { return new SimdI32x4(a.V.AsInt32()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdF64x2ToU8x16(SimdF64x2 a) { return new SimdU8x16(a.V.AsByte()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdF64x2ToI32x4(SimdF64x2 a) { return new SimdI32x4(a.V.AsInt32()); }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16FromLanes(
            long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7,
            long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15)
        {
            return new SimdU8x16(Vector128.Create(
                (byte)a0, (byte)a1, (byte)a2, (byte)a3, (byte)a4, (byte)a5, (byte)a6, (byte)a7,
                (byte)a8, (byte)a9, (byte)a10, (byte)a11, (byte)a12, (byte)a13, (byte)a14, (byte)a15));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Splat(long a) { return new SimdU8x16(Vector128.Create((byte)a)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16LoadBytes(Rt rt, Val bsVal, long off, int spanId)
        {
            byte[] bs = (bsVal.Obj as byte[]) ?? ColOps.AsView(bsVal);
            int len = bs.Length;
            if (len < 16 || (ulong)off > (ulong)(uint)(len - 16)) ThrowOob(rt, spanId);
            return new SimdU8x16(Unsafe.ReadUnaligned<Vector128<byte>>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(bs), (nint)off)));
        }
        public static Val SimdU8x16ToBytes(SimdU8x16 a)
        {
            byte[] bs = GC.AllocateUninitializedArray<byte>(16);
            Unsafe.WriteUnaligned(ref MemoryMarshal.GetArrayDataReference(bs), a.V);
            return Val.MakeBytes(bs);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Add(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V + b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Sub(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V - b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Mul(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V * b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16SatAdd(SimdU8x16 a, SimdU8x16 b)
        {
            if (Sse2.IsSupported) return new SimdU8x16(Sse2.AddSaturate(a.V, b.V));
            if (AdvSimd.IsSupported) return new SimdU8x16(AdvSimd.AddSaturate(a.V, b.V));
            return new SimdU8x16(Vector128.Min(a.V, ~b.V) + b.V);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16SatSub(SimdU8x16 a, SimdU8x16 b)
        {
            if (Sse2.IsSupported) return new SimdU8x16(Sse2.SubtractSaturate(a.V, b.V));
            if (AdvSimd.IsSupported) return new SimdU8x16(AdvSimd.SubtractSaturate(a.V, b.V));
            return new SimdU8x16(Vector128.Max(a.V, b.V) - b.V);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Min(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.Min(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Max(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.Max(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Not(SimdU8x16 a) { return new SimdU8x16(~a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16And(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V & b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Or(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V | b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Xor(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(a.V ^ b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Bitselect(SimdU8x16 m, SimdU8x16 a, SimdU8x16 b)
        {
            return new SimdU8x16(Vector128.ConditionalSelect(m.V, a.V, b.V));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Shl(SimdU8x16 a, long s)
        {
            int sh = (int)(s & 7L);
            if (sh == 0) return a;
            return new SimdU8x16(Vector128.ShiftLeft(a.V.AsUInt16(), sh).AsByte() & Vector128.Create((byte)(0xff << sh)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Shr(SimdU8x16 a, long s)
        {
            int sh = (int)(s & 7L);
            if (sh == 0) return a;
            return new SimdU8x16(Vector128.ShiftRightLogical(a.V.AsUInt16(), sh).AsByte() & Vector128.Create((byte)(0xff >> sh)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16EqMask(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.Equals(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16LtMask(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.LessThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16LeMask(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.LessThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16GtMask(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.GreaterThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16GeMask(SimdU8x16 a, SimdU8x16 b) { return new SimdU8x16(Vector128.GreaterThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdU8x16SumU64(SimdU8x16 a)
        {
            if (Sse2.IsSupported)
            {
                Vector128<long> q = Sse2.SumAbsoluteDifferences(a.V, Vector128<byte>.Zero).AsInt64();
                return q.GetElement(0) + q.GetElement(1);
            }
            (Vector128<ushort> w0, Vector128<ushort> w1) = Vector128.Widen(a.V);
            return (long)Vector128.Sum(w0 + w1);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdU8x16WrappingSum(SimdU8x16 a) { return SimdU8x16SumU64(a) & 0xffL; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdU8x16Extract(SimdU8x16 a, long idx) { return (long)a.V.GetElement((int)idx & 15); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdU8x16 SimdU8x16Replace(SimdU8x16 a, long idx, long v)
        {
            return new SimdU8x16(a.V.WithElement((int)idx & 15, (byte)v));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4FromLanes(long a0, long a1, long a2, long a3)
        {
            return new SimdI32x4(Vector128.Create((int)a0, (int)a1, (int)a2, (int)a3));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Splat(long a) { return new SimdI32x4(Vector128.Create((int)a)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4LoadBytes(Rt rt, Val bsVal, long off, int spanId)
        {
            Vector128<int> v = SimdU8x16LoadBytes(rt, bsVal, off, spanId).V.AsInt32();
            if (!BitConverter.IsLittleEndian)
            {
                v = Vector128.Create(
                    BinaryPrimitives.ReverseEndianness(v.GetElement(0)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(1)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(2)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(3)));
            }
            return new SimdI32x4(v);
        }
        public static Val SimdI32x4ToBytes(SimdI32x4 a)
        {
            Vector128<int> v = a.V;
            if (!BitConverter.IsLittleEndian)
            {
                v = Vector128.Create(
                    BinaryPrimitives.ReverseEndianness(v.GetElement(0)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(1)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(2)),
                    BinaryPrimitives.ReverseEndianness(v.GetElement(3)));
            }
            return SimdU8x16ToBytes(new SimdU8x16(v.AsByte()));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Add(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V + b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Sub(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V - b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Mul(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V * b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Neg(SimdI32x4 a) { return new SimdI32x4(-a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4SatAdd(SimdI32x4 a, SimdI32x4 b)
        {
            (Vector128<long> alo, Vector128<long> ahi) = Vector128.Widen(a.V);
            (Vector128<long> blo, Vector128<long> bhi) = Vector128.Widen(b.V);
            Vector128<long> mn = Vector128.Create((long)int.MinValue), mx = Vector128.Create((long)int.MaxValue);
            return new SimdI32x4(Vector128.Narrow(
                Vector128.Min(Vector128.Max(alo + blo, mn), mx),
                Vector128.Min(Vector128.Max(ahi + bhi, mn), mx)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4SatSub(SimdI32x4 a, SimdI32x4 b)
        {
            (Vector128<long> alo, Vector128<long> ahi) = Vector128.Widen(a.V);
            (Vector128<long> blo, Vector128<long> bhi) = Vector128.Widen(b.V);
            Vector128<long> mn = Vector128.Create((long)int.MinValue), mx = Vector128.Create((long)int.MaxValue);
            return new SimdI32x4(Vector128.Narrow(
                Vector128.Min(Vector128.Max(alo - blo, mn), mx),
                Vector128.Min(Vector128.Max(ahi - bhi, mn), mx)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Min(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.Min(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Max(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.Max(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Not(SimdI32x4 a) { return new SimdI32x4(~a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4And(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V & b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Or(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V | b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Xor(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(a.V ^ b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Bitselect(SimdI32x4 m, SimdI32x4 a, SimdI32x4 b)
        {
            return new SimdI32x4(Vector128.ConditionalSelect(m.V, a.V, b.V));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Shl(SimdI32x4 a, long s)
        {
            return new SimdI32x4(Vector128.ShiftLeft(a.V, (int)(s & 31L)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Shr(SimdI32x4 a, long s)
        {
            return new SimdI32x4(Vector128.ShiftRightArithmetic(a.V, (int)(s & 31L)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Ushr(SimdI32x4 a, long s)
        {
            return new SimdI32x4(Vector128.ShiftRightLogical(a.V, (int)(s & 31L)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4EqMask(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.Equals(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4LtMask(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.LessThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4LeMask(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.LessThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4GtMask(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.GreaterThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4GeMask(SimdI32x4 a, SimdI32x4 b) { return new SimdI32x4(Vector128.GreaterThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdI32x4WrappingSum(SimdI32x4 a) { return (long)Vector128.Sum(a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdI32x4SumI64(SimdI32x4 a)
        {
            (Vector128<long> lo, Vector128<long> hi) = Vector128.Widen(a.V);
            Vector128<long> s = lo + hi;
            return s.GetElement(0) + s.GetElement(1);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdI32x4Extract(SimdI32x4 a, long idx) { return (long)a.V.GetElement((int)idx & 3); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI32x4 SimdI32x4Replace(SimdI32x4 a, long idx, long v)
        {
            return new SimdI32x4(a.V.WithElement((int)idx & 3, (int)v));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val BoxI64x2(SimdI64x2 v) { return Val.MakeSimd(2, v.Lo, v.Hi); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 UnboxI64x2(Val v) { return new SimdI64x2(v.I, v.SimdHi()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static Val BoxF64x2(SimdF64x2 v)
        {
            Vector128<long> b = v.V.AsInt64();
            return Val.MakeSimd(3, b.GetElement(0), b.GetElement(1));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 UnboxF64x2(Val v)
        {
            return new SimdF64x2(Vector128.Create(v.I, v.SimdHi()).AsDouble());
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2FromLanes(long a, long b) { return new SimdI64x2(a, b); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Splat(long a) { return new SimdI64x2(Vector128.Create(a)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Add(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V + b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Sub(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V - b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Mul(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V * b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Neg(SimdI64x2 a) { return new SimdI64x2(-a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Not(SimdI64x2 a) { return new SimdI64x2(~a.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2And(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V & b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Or(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V | b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Xor(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(a.V ^ b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Bitselect(SimdI64x2 m, SimdI64x2 a, SimdI64x2 b)
        {
            return new SimdI64x2(Vector128.ConditionalSelect(m.V, a.V, b.V));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Shl(SimdI64x2 a, long s)
        {
            int sh = (int)(s & 63L);
            return new SimdI64x2(unchecked(a.Lo << sh), unchecked(a.Hi << sh));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Shr(SimdI64x2 a, long s)
        {
            int sh = (int)(s & 63L);
            return new SimdI64x2(a.Lo >> sh, a.Hi >> sh);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Ushr(SimdI64x2 a, long s)
        {
            int sh = (int)(s & 63L);
            return new SimdI64x2(unchecked((long)((ulong)a.Lo >> sh)), unchecked((long)((ulong)a.Hi >> sh)));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2EqMask(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(Vector128.Equals(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2LtMask(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(Vector128.LessThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2LeMask(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(Vector128.LessThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2GtMask(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(Vector128.GreaterThan(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2GeMask(SimdI64x2 a, SimdI64x2 b) { return new SimdI64x2(Vector128.GreaterThanOrEqual(a.V, b.V)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdI64x2WrappingSum(SimdI64x2 a) { return unchecked(a.Lo + a.Hi); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long SimdI64x2Extract(SimdI64x2 a, long idx) { return a.V.GetElement((int)idx & 1); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2Replace(SimdI64x2 a, long idx, long v)
        {
            return new SimdI64x2(a.V.WithElement((int)idx & 1, v));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdI64x2ToF64x2(SimdI64x2 a) { return new SimdF64x2(a.V.AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdI64x2LoadBytes(Rt rt, Val bsVal, long off, int spanId)
        {
            byte[] bs = bsVal.RawBytes();
            int len = bs.Length;
            if (len < 16 || (ulong)off > (ulong)(uint)(len - 16)) ThrowOob(rt, spanId);
            ref byte r = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(bs), (nint)off);
            long lo = Unsafe.ReadUnaligned<long>(ref r);
            long hi = Unsafe.ReadUnaligned<long>(ref Unsafe.Add(ref r, 8));
            if (!BitConverter.IsLittleEndian)
            {
                lo = BinaryPrimitives.ReverseEndianness(lo);
                hi = BinaryPrimitives.ReverseEndianness(hi);
            }
            return new SimdI64x2(lo, hi);
        }
        public static Val SimdI64x2ToBytes(SimdI64x2 a)
        {
            byte[] bs = new byte[16];
            long lo = BitConverter.IsLittleEndian ? a.Lo : BinaryPrimitives.ReverseEndianness(a.Lo);
            long hi = BitConverter.IsLittleEndian ? a.Hi : BinaryPrimitives.ReverseEndianness(a.Hi);
            ref byte r = ref MemoryMarshal.GetArrayDataReference(bs);
            Unsafe.WriteUnaligned(ref r, lo);
            Unsafe.WriteUnaligned(ref Unsafe.Add(ref r, 8), hi);
            return Val.MakeBytes(bs);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2FromLanes(double a, double b) { return new SimdF64x2(a, b); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Splat(double a) { return new SimdF64x2(Vector128.Create(a)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2FromBits(SimdI64x2 a) { return new SimdF64x2(a.V.AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2ToBits(SimdF64x2 a) { return new SimdI64x2(a.V.AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Add(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(a.V + b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Sub(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(a.V - b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Mul(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(a.V * b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Div(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(a.V / b.V); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Neg(SimdF64x2 a)
        {
            return new SimdF64x2((a.V.AsInt64() ^ Vector128.Create(unchecked((long)0x8000000000000000UL))).AsDouble());
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Abs(SimdF64x2 a)
        {
            return new SimdF64x2((a.V.AsInt64() & Vector128.Create(0x7fffffffffffffffL)).AsDouble());
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Not(SimdF64x2 a) { return new SimdF64x2((~a.V.AsInt64()).AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2And(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2((a.V.AsInt64() & b.V.AsInt64()).AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Or(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2((a.V.AsInt64() | b.V.AsInt64()).AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Xor(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2((a.V.AsInt64() ^ b.V.AsInt64()).AsDouble()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Bitselect(SimdF64x2 m, SimdF64x2 a, SimdF64x2 b)
        {
            return new SimdF64x2(Vector128.ConditionalSelect(m.V.AsInt64(), a.V.AsInt64(), b.V.AsInt64()).AsDouble());
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static double F64MinLane(double a, double b)
        {
            if (double.IsNaN(a) || double.IsNaN(b)) return BitConverter.Int64BitsToDouble(0x7ff8000000000000L);
            if (a == 0.0 && b == 0.0)
                return (BitConverter.DoubleToInt64Bits(a) < 0L || BitConverter.DoubleToInt64Bits(b) < 0L)
                    ? BitConverter.Int64BitsToDouble(unchecked((long)0x8000000000000000UL)) : 0.0;
            return a < b ? a : b;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static double F64MaxLane(double a, double b)
        {
            if (double.IsNaN(a) || double.IsNaN(b)) return BitConverter.Int64BitsToDouble(0x7ff8000000000000L);
            if (a == 0.0 && b == 0.0)
                return (BitConverter.DoubleToInt64Bits(a) >= 0L || BitConverter.DoubleToInt64Bits(b) >= 0L)
                    ? 0.0 : BitConverter.Int64BitsToDouble(unchecked((long)0x8000000000000000UL));
            return a > b ? a : b;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static double F64SqrtLane(double a)
        {
            double r = Math.Sqrt(a);
            return double.IsNaN(r) ? BitConverter.Int64BitsToDouble(0x7ff8000000000000L) : r;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Min(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(F64MinLane(a.Lo, b.Lo), F64MinLane(a.Hi, b.Hi)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Max(SimdF64x2 a, SimdF64x2 b) { return new SimdF64x2(F64MaxLane(a.Lo, b.Lo), F64MaxLane(a.Hi, b.Hi)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Sqrt(SimdF64x2 a) { return new SimdF64x2(F64SqrtLane(a.Lo), F64SqrtLane(a.Hi)); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2EqMask(SimdF64x2 a, SimdF64x2 b) { return new SimdI64x2(Vector128.Equals(a.V, b.V).AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2LtMask(SimdF64x2 a, SimdF64x2 b) { return new SimdI64x2(Vector128.LessThan(a.V, b.V).AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2LeMask(SimdF64x2 a, SimdF64x2 b) { return new SimdI64x2(Vector128.LessThanOrEqual(a.V, b.V).AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2GtMask(SimdF64x2 a, SimdF64x2 b) { return new SimdI64x2(Vector128.GreaterThan(a.V, b.V).AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdI64x2 SimdF64x2GeMask(SimdF64x2 a, SimdF64x2 b) { return new SimdI64x2(Vector128.GreaterThanOrEqual(a.V, b.V).AsInt64()); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static double SimdF64x2Sum(SimdF64x2 a) { return a.Lo + a.Hi; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static double SimdF64x2Extract(SimdF64x2 a, long idx) { return a.V.GetElement((int)idx & 1); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2Replace(SimdF64x2 a, long idx, double v)
        {
            return new SimdF64x2(a.V.WithElement((int)idx & 1, v));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static SimdF64x2 SimdF64x2LoadBytes(Rt rt, Val bsVal, long off, int spanId)
        {
            return new SimdF64x2(SimdI64x2LoadBytes(rt, bsVal, off, spanId).V.AsDouble());
        }
        public static Val SimdF64x2ToBytes(SimdF64x2 a)
        {
            return SimdI64x2ToBytes(new SimdI64x2(a.V.AsInt64()));
        }

        [MethodImpl((MethodImplOptions)256)]
        public static Val ClassGetVal(Val recv, int idx) { return recv.GetClassField(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static long ClassGetI64(Val recv, int idx) { return recv.GetClassFieldI64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static double ClassGetF64(Val recv, int idx) { return recv.GetClassFieldF64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static void ClassSetVal(Val recv, int idx, Val val) { recv.SetClassFieldObj(idx, val); }
        [MethodImpl((MethodImplOptions)256)]
        public static void ClassSetI64(Val recv, int idx, long val) { recv.SetClassFieldI64(idx, val); }
        [MethodImpl((MethodImplOptions)256)]
        public static void ClassSetF64(Val recv, int idx, double val) { recv.SetClassFieldF64(idx, val); }

        [MethodImpl((MethodImplOptions)256)]
        public static Val RecordGetVal(Val recv, int idx) { return recv.RecordVals()[idx]; }
        [MethodImpl((MethodImplOptions)256)]
        public static long RecordGetI64(Val recv, int idx) { return recv.RecordVals()[idx].I; }
        [MethodImpl((MethodImplOptions)256)]
        public static double RecordGetF64(Val recv, int idx)
        {
            return BitConverter.Int64BitsToDouble(recv.RecordVals()[idx].I);
        }

        [MethodImpl((MethodImplOptions)256)]
        public static Val FieldGetIdx(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record) return c.RecordVals()[idx];
            return c.GetClassField(idx);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static long FieldGetIdxI64(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record) return c.RecordVals()[idx].I;
            return c.GetClassFieldI64(idx);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static double FieldGetIdxF64(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record) return BitConverter.Int64BitsToDouble(c.RecordVals()[idx].I);
            return c.GetClassFieldF64(idx);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void FieldSetIdx(Val recv, int idx, Val val) { ColOps.Contents(recv).SetClassFieldObj(idx, val); }
        [MethodImpl((MethodImplOptions)256)]
        public static void FieldSetIdxI64(Val recv, int idx, long val) { ColOps.Contents(recv).SetClassFieldI64(idx, val); }
        [MethodImpl((MethodImplOptions)256)]
        public static void FieldSetIdxF64(Val recv, int idx, double val) { ColOps.Contents(recv).SetClassFieldF64(idx, val); }

        [MethodImpl((MethodImplOptions)256)]
        public static bool TagIsBool(Val v, string tag)
        {
            return object.ReferenceEquals(v.S, tag) || string.Equals(v.S, tag, StringComparison.Ordinal);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val PayloadFast(Val v, int idx) { return v.PayloadVal(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static long PayloadI64(Val v, int idx) { return v.PayloadI64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static double PayloadF64(Val v, int idx) { return v.PayloadF64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val TupleMakeFast(Val[] args) { return Val.MakeTuple(args); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val TupleMake2(Val a0, Val a1) { return Val.MakeTuple2(a0, a1); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val TupleMakeII(long a0, long a1) { return Val.MakeTupleII(a0, a1); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val TupleMake3(Val a0, Val a1, Val a2) { return Val.MakeTuple3(a0, a1, a2); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val TupleGetFast(Val v, int idx) { return v.PayloadVal(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static long TupleGetI64(Val v, int idx) { return v.PayloadI64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static double TupleGetF64(Val v, int idx) { return v.PayloadF64(idx); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant0(string owner, string tag) { return Val.MakeVariant0(owner, tag); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant0Tag(string owner, string tag, int tid) { return Val.MakeVariant0Tag(owner, tag, tid); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1(string owner, string tag, Val a0) { return Val.MakeVariant1(owner, tag, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1Tag(string owner, string tag, int tid, Val a0) { return Val.MakeVariant1Tag(owner, tag, tid, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1I64(string owner, string tag, long a0) { return Val.MakeVariant1I64(owner, tag, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1I64Tag(string owner, string tag, int tid, long a0) { return Val.MakeVariant1I64Tag(owner, tag, tid, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1F64(string owner, string tag, double a0) { return Val.MakeVariant1F64(owner, tag, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant1F64Tag(string owner, string tag, int tid, double a0) { return Val.MakeVariant1F64Tag(owner, tag, tid, a0); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant2(string owner, string tag, Val a0, Val a1) { return Val.MakeVariant2(owner, tag, a0, a1); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant2Tag(string owner, string tag, int tid, Val a0, Val a1) { return Val.MakeVariant2Tag(owner, tag, tid, a0, a1); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant3(string owner, string tag, Val a0, Val a1, Val a2) { return Val.MakeVariant3(owner, tag, a0, a1, a2); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Variant3Tag(string owner, string tag, int tid, Val a0, Val a1, Val a2) { return Val.MakeVariant3Tag(owner, tag, tid, a0, a1, a2); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val VariantVVI64(string owner, string tag, Val a0, Val a1, long a2) { return Val.MakeVariantVVI64(owner, tag, a0, a1, a2); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val VariantVVI64Tag(string owner, string tag, int tid, Val a0, Val a1, long a2) { return Val.MakeVariantVVI64Tag(owner, tag, tid, a0, a1, a2); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val VariantFast(string owner, string tag, Val[] args) { return Val.MakeVariant(owner, tag, args); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val VariantFastTag(string owner, string tag, int tid, Val[] args) { return Val.MakeVariantTag(owner, tag, tid, args); }

        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstructIdx(Rt rt, int sid, Val[] args)
        {
            SchemaInfo sc = rt._schemaArr[sid];
            return sc.Kind == 1 ? Val.MakeClass(sc.Name, sc.FieldNames, args) : Val.MakeRecord(sc.Name, sc.FieldNames, args);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstructIdx1(Rt rt, int sid, Val a0)
        {
            return ConstructIdx(rt, sid, new Val[] { a0 });
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstructIdx2(Rt rt, int sid, Val a0, Val a1)
        {
            return ConstructIdx(rt, sid, new Val[] { a0, a1 });
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstructIdx3(Rt rt, int sid, Val a0, Val a1, Val a2)
        {
            return ConstructIdx(rt, sid, new Val[] { a0, a1, a2 });
        }
        public static Val ConstructFast(Rt rt, string name, Val[] args)
        {
            SchemaInfo sc = rt._schemas[name];
            string[] names = sc.FieldNames ?? sc.Fields.ToArray();
            return sc.Kind == 1 ? Val.MakeClass(name, names, args) : Val.MakeRecord(name, names, args);
        }
        public static Val CopyRecordFast(string[] keys, Val[] args)
        {
            Val orig = args[0];
            string[] names = orig.RecordNames();
            Val[] next = (Val[])orig.RecordVals().Clone();
            for (int k = 0; k < keys.Length; k++)
                for (int i = 0; i < names.Length; i++)
                    if (names[i] == keys[k]) { next[i] = args[k + 1]; break; }
            return Val.MakeRecord(orig.S, names, next);
        }
        public static Val FieldGetBoxed(Rt rt, int spanId, string name, Val recv)
        {
            Failure err;
            Val r = ColOps.FieldGet(rt.SpanAt(spanId), name, recv, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val FieldSetBoxed(string name, Val recv, Val val)
        {
            ColOps.FieldSet(name, recv, val);
            return Val.Unit;
        }
        public static Val UnaryBoxed(Rt rt, int spanId, string op, Val a)
        {
            Failure err;
            Val r = ScalarOps.Unary(rt.SpanAt(spanId), op, a, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val BinaryBoxed(Rt rt, int spanId, string op, Val a, Val b)
        {
            Failure err;
            Val r = ScalarOps.Binary(rt.SpanAt(spanId), op, a, b, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val IntOpBoxed(Rt rt, int spanId, string op, Val[] args)
        {
            Failure err;
            Val r = ScalarOps.IntOp(rt.SpanAt(spanId), op, args, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val StringOpBoxed(Rt rt, int spanId, string op, Val[] args)
        {
            Failure err;
            Val r = ColOps.StringOp(rt.SpanAt(spanId), op, args, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void HashWriteInt(Val hsVal, long v)
        {
            Box<long> hs = (Box<long>)hsVal.Obj;
            hs.Value = KeyOps.WriteInt(hs.Value, v);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void HashWriteBytes(Val hsVal, Val bytesVal)
        {
            Box<long> hs = (Box<long>)hsVal.Obj;
            hs.Value = KeyOps.WriteView(hs.Value, ColOps.AsView(bytesVal));
        }
        public static Val SliceOpBoxed(Rt rt, int spanId, string op, Val[] args)
        {
            if (op == "write_int" || op == "write_bytes")
            {
                Box<long> hs = (Box<long>)args[0].Obj;
                hs.Value = op == "write_int" ? KeyOps.WriteInt(hs.Value, args[1].I) : KeyOps.WriteView(hs.Value, args[1].RawBytes());
                return Val.Unit;
            }
            return StringOpBoxed(rt, spanId, op, args);
        }
        public static Val SimdOpBoxed(Rt rt, int spanId, string op, Val[] args)
        {
            Failure err;
            Val r = SimdOps.Eval(rt.SpanAt(spanId), op, args, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val IndexBoxed(Rt rt, int spanId, Val recv, Val sub)
        {
            Failure err;
            Val r = ColOps.Subscript(rt.SpanAt(spanId), recv, sub, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val CollectionOpBoxed(Rt rt, int depth, int spanId, string op, Val[] args)
        {
            Failure err;
            Val r = ColOps.Member(rt, depth, rt.SpanAt(spanId), op, args, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val BuilderNewBoxed(string tyCode, Val[] args) { return ColOps.CreateBuilder(tyCode, args); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val BuilderFreezeBoxed(Val recv) { return ColOps.Freeze(recv); }
        public static Val SliceBorrowBoxed(Rt rt, int spanId, Val recv, Val rng)
        {
            return SliceBorrowRange(rt, spanId, recv, rng.I, rng.RangeHi(), rng.B);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val CellNewBoxed(Val init) { return Val.MakeCell(init); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val CellGetBoxed(Val cell) { return ((Box<Val>)cell.Obj).Value; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val CellSetBoxed(Val cell, Val v) { ((Box<Val>)cell.Obj).Value = v; return Val.Unit; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ClosureMakeIdx0(Rt rt, int fid)
        {
            FuncInfo fi = rt._funcArr[fid];
            Val c = fi.ZeroCapClosure;
            if (c == null) { c = Val.MakeClosureInfo(fi, Val.EmptyVals); fi.ZeroCapClosure = c; }
            return c;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ClosureMakeIdx1(Rt rt, int fid, Val c0) { return Val.MakeClosureInfo(rt._funcArr[fid], new Val[] { c0 }); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ClosureMakeIdx(Rt rt, int fid, Val[] caps) { return Val.MakeClosureInfo(rt._funcArr[fid], caps); }
        public static Val ClosureMakeBoxed(string name, Val[] caps) { return Val.MakeClosure(name, caps); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val EvidenceMake0(string name) { return Val.MakeEvidence(name, Val.EmptyVals); }
        public static Val EvidenceMakeBoxed(string name, Val[] deps) { return Val.MakeEvidence(name, deps); }
        [MethodImpl((MethodImplOptions)256)]
        public static bool RefEqBool(Val a, Val b)
        {
            return a.Kind == b.Kind && object.ReferenceEquals(a.Obj, b.Obj) && (a.Kind == ValKind.Mutable || a.Kind == ValKind.Class);
        }
        public static bool EqSync(Rt rt, int depth, int spanId, Val a, Val b)
        {
            Failure err;
            bool r = KeyOps.Compare(rt, depth, rt.SpanAt(spanId), false, a, b, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        public static void PanicMsg(Rt rt, int spanId, Val msg)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), msg.S));
        }

        internal Val ApplyPure(int callerDepth, Span callerAt, string fnName, Val[] args, out Failure err)
        {
            err = null;
            int nextDepth = callerDepth + 1;
            FuncInfo fi;
            if (!_bounded && _maxDepth > 260 && nextDepth < 256 && _funcs.TryGetValue(fnName, out fi) && fi.Fast != null)
            {
                try { return fi.Fast(this, nextDepth, args); }
                catch (GuestPanicException gp) { err = gp.Failure; return null; }
            }
            Stack<Frame> stack = new Stack<Frame>();
            CtrlKind savedCtrl = _ctrl; Val savedVal = _ctrlVal; Failure savedErr = _ctrlErr;
            string savedFn = _ctrlFn; Val[] savedArgs = _ctrlArgs; Span savedAt = _ctrlAt;
            int savedDepth = _ctrlDepth; Continuation savedAfter = _ctrlAfter;
            _ctrl = CtrlKind.Invoke;
            _ctrlFn = fnName;
            _ctrlArgs = args;
            _ctrlAt = callerAt;
            _ctrlDepth = nextDepth;
            _ctrlAfter = Continuation.Store;
            bool ok; Val v;
            bool done = Drive(stack, out ok, out v, out err);
            _ctrl = savedCtrl; _ctrlVal = savedVal; _ctrlErr = savedErr;
            _ctrlFn = savedFn; _ctrlArgs = savedArgs; _ctrlAt = savedAt;
            _ctrlDepth = savedDepth; _ctrlAfter = savedAfter;
            if (!done) throw new InvalidOperationException("suspended pure callback");
            return ok ? v : null;
        }

        private Failure EvalConsts()
        {
            for (int i = 0; i < _constOrder.Count; i++)
            {
                string name = _constOrder[i];
                Val existing;
                if (_constCache.TryGetValue(name, out existing))
                {
                    if (_constSlots != null) _constSlots[i] = existing;
                    continue;
                }
                string initFn = _consts[name];
                _bounded = true; _maxDepth = 64; _fuel = 10000; _fatal = null;
                _constActive.Add(name);
                Stack<Frame> stack = new Stack<Frame>();
                _ctrl = CtrlKind.Invoke; _ctrlFn = initFn; _ctrlArgs = Val.EmptyVals; _ctrlAt = Span.None; _ctrlDepth = 1; _ctrlAfter = Continuation.Store;
                bool ok; Val v; Failure err;
                Drive(stack, out ok, out v, out err);
                _constActive.Remove(name);
                _bounded = false;
                if (!ok)
                {
                    if (_fatal != null) return _fatal;
                    return Failure.Simple(err.At, "constant " + name + " panicked: " + err.Primary);
                }
                _constCache[name] = v;
                if (_constSlots != null) _constSlots[i] = v;
            }
            return null;
        }

        [MethodImpl(MethodImplOptions.AggressiveOptimization)]
        private bool Execute(string[] cliArgs, out Val resVal, out Failure resErr, out string fatalMsg)
        {
            fatalMsg = null;
            Failure ce = EvalConsts();
            if (ce != null) { resVal = null; resErr = ce; fatalMsg = "E_CTFE: " + ce.Primary; return false; }
            _bounded = false; _maxDepth = 4096; _fatal = null;
            _sched = new Scheduler(Span.None);
            FuncInfo entry = _funcs[_entryName];
            Val[] inputs = Val.EmptyVals;
            if (entry.ParamCount == 1)
            {
                List<Val> xs = new List<Val>(cliArgs.Length);
                for (int i = 0; i < cliArgs.Length; i++) xs.Add(Val.MakeString(cliArgs[i]));
                inputs = new Val[] { Val.MakeList(xs) };
            }
            Fiber root = _sched.Fibers[0];
            bool draining = false;
            _ctrl = CtrlKind.Invoke; _ctrlFn = _entryName; _ctrlArgs = inputs; _ctrlAt = Span.None; _ctrlDepth = 1; _ctrlAfter = Continuation.Store;
            Stack<Frame> curStack = root.Stack;

            while (true)
            {
                bool ok; Val val; Failure err;
                bool done = Drive(curStack, out ok, out val, out err);
                if (done)
                {
                    if (_fatal != null) { resVal = null; resErr = _fatal; fatalMsg = "E_RUNTIME: " + _fatal.Primary; return false; }
                    if (_sched.Current == 0 && !draining)
                    {
                        draining = true;
                        DrainState d = new DrainState { Ok = ok, Value = val, Error = err };
                        bool dOk; Val dVal; Failure dErr;
                        if (_sched.DrainScope(d, out dOk, out dVal, out dErr))
                            _sched.FinishTask(0, dOk, dVal, dErr);
                    }
                    else
                    {
                        _sched.Fibers[_sched.Current].Stack.Clear();
                        _sched.FinishTask(_sched.Current, ok, val, err);
                    }
                }
                while (true)
                {
                    if (root.Status == FiberStatus.Finished)
                    {
                        resVal = root.Task.Value;
                        resErr = root.Task.Error;
                        return root.Task.Ok;
                    }
                    if (_sched.PendingIo > 0) DrainNetCompletions();
                    if (_sched.Ready.Count == 0 && _sched.PendingIo > 0 && _net != null)
                    {
                        while (_sched.Ready.Count == 0 && _sched.PendingIo > 0)
                        {
                            _net.Signal.Reset();
                            Volatile.Write(ref _net.Waiting, 1);
                            Thread.MemoryBarrier();
                            DrainNetCompletions();
                            if (_sched.Ready.Count == 0 && _sched.PendingIo > 0)
                            {
                                _net.Signal.Wait();
                                DrainNetCompletions();
                            }
                            Volatile.Write(ref _net.Waiting, 0);
                        }
                    }
                    if (_sched.Ready.Count == 0)
                    {
                        Failure dl = Failure.Simple(_sched.Groups[0].At, "async deadlock: no runnable tasks");
                        if (root.Status == FiberStatus.Running || root.Status == FiberStatus.Interrupted)
                        {
                            resVal = null; resErr = dl; return false;
                        }
                        _sched.Interrupt(0, dl);
                    }
                    QueueItem item = _sched.Ready.Dequeue();
                    Fiber next;
                    if (!_sched.TryGetFiber(item.Id, out next) || item.Gen != next.Generation) continue;
                    if (next.Status == FiberStatus.Finished) continue;
                    FiberStatus st = next.Status;
                    _sched.Current = item.Id;
                    next.Status = FiberStatus.Running;
                    curStack = next.Stack;
                    if (st == FiberStatus.Fresh)
                    {
                        _ctrl = CtrlKind.Invoke; _ctrlFn = next.FreshCb.S; _ctrlArgs = next.FreshCb.ClosureCaps(); _ctrlAt = next.FreshAt; _ctrlDepth = 1; _ctrlAfter = Continuation.Store;
                        break;
                    }
                    if (st == FiberStatus.Woken)
                    {
                        if (curStack.Count > 0)
                        {
                            Frame top = curStack.Peek();
                            top.Slots[top.Dst] = next.WokenVal;
                            _ctrl = CtrlKind.None;
                        }
                        else
                        {
                            _ctrl = CtrlKind.AcceptOk; _ctrlVal = next.WokenVal;
                        }
                        break;
                    }
                    if (st == FiberStatus.Joining)
                    {
                        next.JoinTarget.Joined = true;
                        Val jv = next.JoinTarget.Ok ? Val.Ok(next.JoinTarget.Value) : Val.Err(Val.MakeFailure(next.JoinTarget.Error));
                        _ctrl = CtrlKind.AcceptOk; _ctrlVal = jv;
                        break;
                    }
                    if (st == FiberStatus.Draining)
                    {
                        bool dOk; Val dVal; Failure dErr;
                        if (_sched.DrainScope(next.Drain, out dOk, out dVal, out dErr))
                        {
                            _ctrl = dOk ? CtrlKind.AcceptOk : CtrlKind.AcceptErr; _ctrlVal = dVal; _ctrlErr = dErr;
                            break;
                        }
                        continue;
                    }
                    if (st == FiberStatus.Interrupted)
                    {
                        if (next.InterruptDrain == null)
                        {
                            _ctrl = CtrlKind.AcceptErr; _ctrlErr = next.InterruptReason;
                            break;
                        }
                        Scheduler.AddFailure(next.InterruptDrain, next.InterruptReason);
                        int cid = next.InterruptDrain.Batch[next.InterruptDrain.Batch.Count - 1];
                        _sched.Interrupt(cid, Failure.Simple(_sched.Groups[next.Group].At, "cancelled"));
                        bool dOk; Val dVal; Failure dErr;
                        if (_sched.DrainScope(next.InterruptDrain, out dOk, out dVal, out dErr))
                        {
                            _ctrl = dOk ? CtrlKind.AcceptOk : CtrlKind.AcceptErr; _ctrlVal = dVal; _ctrlErr = dErr;
                            break;
                        }
                        continue;
                    }
                }
            }
        }

        public static int RunMain(InitFn init, string[] args)
        {
            Rt rt = new Rt();
            init(rt);
            Val resVal; Failure resErr; string fatalMsg;
            bool ok;
            try
            {
                ok = rt.Execute(args ?? new string[0], out resVal, out resErr, out fatalMsg);
            }
            finally
            {
                if (rt._net != null) { rt._net.Dispose(); rt._net = null; }
            }
            if (fatalMsg != null)
            {
                Console.Error.WriteLine(fatalMsg);
                return 1;
            }
            if (!ok)
            {
                StringBuilder sb = new StringBuilder();
                sb.Append("E_RUNTIME: ").Append(resErr.Primary);
                for (int i = 0; i < resErr.Suppressed.Count; i++)
                    sb.Append("\nsuppressed: ").Append(resErr.Suppressed[i].Message);
                Console.Error.WriteLine(sb.ToString());
                return 1;
            }
            if (rt._cliMode)
            {
                if (rt._cliRetKind == 0) return 0;
                if (rt._cliRetKind == 1) return resVal.I == 0 ? 0 : (resVal.I > 0 && resVal.I < 256 ? (int)resVal.I : 1);
                if (rt._cliRetKind == 2)
                {
                    if (resVal.S == "Ok") return 0;
                    Console.Error.WriteLine(resVal.PayloadVal(0).S);
                    return 1;
                }
                return 0;
            }
            string[] quoted = new string[rt._traceLog.Count];
            for (int i = 0; i < quoted.Length; i++) quoted[i] = ScalarOps.QuoteBytes(ScalarOps.StrictUtf8.GetBytes(rt._traceLog[i]));
            string text = "value: " + ScalarOps.ShowValue(resVal) + "\ntrace: [" + string.Join(", ", quoted) + "]\n";
            byte[] raw = ScalarOps.StrictUtf8.GetBytes(text);
            Stream stdout = Console.OpenStandardOutput();
            stdout.Write(raw, 0, raw.Length);
            stdout.Flush();
            return 0;
        }
    }
}
