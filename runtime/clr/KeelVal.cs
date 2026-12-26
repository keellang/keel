// Keel CLR Managed Runtime Shim - Values, Delegates, Schemas & Metadata (ABI v1)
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

    public sealed class ClassData
    {
        public string[] Names;
        public Val[] Arr;
        public long[] PrimBits;
        public byte[] PrimKinds;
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
        public static readonly Val OkUnit = new Val { Kind = ValKind.Variant, PKind = 1, S = "Ok", Obj = "Result", V0 = Unit, TagInt = 1 };
        private static readonly Val[] IntCache = InitIntCache();
        private static readonly Val[] OkIntCache = InitOkIntCache();
        private static readonly Val[] SomeI64Cache = InitSomeI64Cache();
        private static readonly Val[] AsciiRunes = InitAsciiRunes();

        private static Val[] InitIntCache()
        {
            Val[] c = new Val[384];
            for (int i = 0; i < 384; i++) c[i] = new Val { Kind = ValKind.Int, I = (long)(i - 128) };
            return c;
        }
        private static Val[] InitOkIntCache()
        {
            Val[] c = new Val[256];
            for (int i = 0; i < 256; i++) c[i] = new Val { Kind = ValKind.Variant, PKind = 1, S = "Ok", Obj = "Result", V0 = IntCache[i + 128], TagInt = 1 };
            return c;
        }
        private static Val[] InitSomeI64Cache()
        {
            Val[] c = new Val[64];
            for (int i = 0; i < 64; i++) c[i] = new Val { Kind = ValKind.Variant, PKind = 2, S = "Some", Obj = "Option", I = (long)i, TagInt = 2 };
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
        public static Val SomeI64(long x)
        {
            if ((ulong)x < 64UL) return SomeI64Cache[(int)x];
            return MakeVariant1I64Tag("Option", "Some", 2, x);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val Ok(Val x) { return MakeVariant1Tag("Result", "Ok", 1, x); }
        [MethodImpl((MethodImplOptions)256)]
        public static Val OkInt(long x)
        {
            if ((ulong)x < 256UL) return OkIntCache[(int)x];
            return MakeVariant1Tag("Result", "Ok", 1, MakeInt(x));
        }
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
}
