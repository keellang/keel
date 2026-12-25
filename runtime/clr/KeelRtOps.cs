// Keel CLR Managed Runtime Shim - Unboxed Scalar, Collection, Guard & Value Helpers (ABI v1)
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
    public sealed partial class Rt
    {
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
    }
}
