// Keel CLR Managed Runtime Shim - Collections, Hash Tables, KeyOps & ColOps (ABI v1)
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
}
