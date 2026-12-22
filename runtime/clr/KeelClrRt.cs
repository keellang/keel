// Keel CLR Managed Runtime Shim (ABI v1)
// Pure C# 5 compatible; zero external dependencies (compiles with csc.exe v4.0, Roslyn csc.dll, or mcs).
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Text;

namespace Keel.Clr
{
    public delegate void InitFn(Rt rt);
    public delegate int StepFn(Frame f, Rt rt);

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

    public sealed class Entry
    {
        public long Hash;
        public Val Key;
        public Val Item;

        public Entry(long hash, Val key, Val item)
        {
            Hash = hash;
            Key = key;
            Item = item;
        }
    }

    public sealed class Table
    {
        public List<Entry> Ordered = new List<Entry>();
        public Dictionary<long, List<Entry>> Buckets = new Dictionary<long, List<Entry>>();

        public List<Entry> Bucket(long h)
        {
            List<Entry> xs;
            if (Buckets.TryGetValue(h, out xs)) return xs;
            return null;
        }

        public void Add(long h, Val key, Val item)
        {
            Entry e = new Entry(h, key, item);
            List<Entry> xs;
            if (!Buckets.TryGetValue(h, out xs))
            {
                xs = new List<Entry>();
                Buckets[h] = xs;
            }
            xs.Insert(0, e);
            Ordered.Add(e);
        }

        public void Remove(Entry e)
        {
            List<Entry> xs;
            if (Buckets.TryGetValue(e.Hash, out xs))
            {
                for (int i = 0; i < xs.Count; i++)
                {
                    if (object.ReferenceEquals(xs[i], e))
                    {
                        xs.RemoveAt(i);
                        break;
                    }
                }
                if (xs.Count == 0) Buckets.Remove(e.Hash);
            }
            for (int i = 0; i < Ordered.Count; i++)
            {
                if (object.ReferenceEquals(Ordered[i], e))
                {
                    Ordered.RemoveAt(i);
                    break;
                }
            }
        }

        public Table Clone()
        {
            Table t = new Table();
            for (int i = 0; i < Ordered.Count; i++)
            {
                Entry e = Ordered[i];
                t.Add(e.Hash, e.Key, e.Item);
            }
            return t;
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

    public enum ValKind
    {
        Unit, Bool, Int, Float, NaN, Rune, String, Bytes, Range, Simd, Failure,
        Tuple, Variant, Record, Class, List, Set, Map, Mutable, Builder,
        ByteBuilder, Slice, Cell, Closure, Evidence, Atomic, Mutex, Guard,
        Channel, Task, Scope, HashState
    }

    public sealed class GuestPanicException : Exception
    {
        public readonly Failure Failure;
        public GuestPanicException(Failure failure) { Failure = failure; }
    }

    public sealed class Val
    {
        public ValKind Kind;
        public bool B;
        public long I;
        public long Hi;
        public double F;
        public int TagInt;
        public string S;
        public string S2;
        public byte[] Raw;
        public Val[] Arr;
        public string[] Names;
        public object Obj;
        // Wave 2 primitive backings (lazy, zero alloc unless used):
        // - On Class: PrimBits/PrimKinds (0=Arr, 1=i64, 2=f64)
        // - On List: PrimListKind (0=List<Val> in Obj, 1=I64Arr, 2=F64Arr), TagInt = len
        public long[] PrimBits;
        public byte[] PrimKinds;
        public int PrimListKind;
        public long[] I64Arr;
        public double[] F64Arr;

        public Val GetClassField(int idx)
        {
            if (PrimKinds != null)
            {
                byte k = PrimKinds[idx];
                if (k == 1) return MakeInt(PrimBits[idx]);
                if (k == 2) return ScalarOps.FloatFromBits(PrimBits[idx]);
            }
            return Arr[idx];
        }
        public long GetClassFieldI64(int idx)
        {
            if (PrimKinds != null && PrimKinds[idx] == 1) return PrimBits[idx];
            return Arr[idx].I;
        }
        public double GetClassFieldF64(int idx)
        {
            if (PrimKinds != null && PrimKinds[idx] == 2) return BitConverter.Int64BitsToDouble(PrimBits[idx]);
            Val v = Arr[idx];
            return v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F;
        }
        public void SetClassFieldObj(int idx, Val v)
        {
            if (PrimKinds != null) PrimKinds[idx] = 0;
            Arr[idx] = v;
        }
        public void SetClassFieldI64(int idx, long v)
        {
            if (PrimKinds == null)
            {
                PrimBits = new long[Arr.Length];
                PrimKinds = new byte[Arr.Length];
            }
            PrimBits[idx] = v;
            PrimKinds[idx] = 1;
            Arr[idx] = null;
        }
        public void SetClassFieldF64(int idx, double v)
        {
            if (PrimKinds == null)
            {
                PrimBits = new long[Arr.Length];
                PrimKinds = new byte[Arr.Length];
            }
            PrimBits[idx] = BitConverter.DoubleToInt64Bits(v);
            PrimKinds[idx] = 2;
            Arr[idx] = null;
        }

        public static Val MakeListI64(int cap)
        {
            return new Val { Kind = ValKind.List, PrimListKind = 1, I64Arr = new long[cap > 0 ? cap : 8], TagInt = 0 };
        }
        public static Val MakeListF64(int cap)
        {
            return new Val { Kind = ValKind.List, PrimListKind = 2, F64Arr = new double[cap > 0 ? cap : 8], TagInt = 0 };
        }
        public int ListLen()
        {
            return PrimListKind == 0 ? ((List<Val>)Obj).Count : TagInt;
        }
        public List<Val> EnsureBoxedList()
        {
            if (PrimListKind == 0) return (List<Val>)Obj;
            int n = TagInt;
            List<Val> xs = new List<Val>(n);
            if (PrimListKind == 1)
            {
                for (int i = 0; i < n; i++) xs.Add(MakeInt(I64Arr[i]));
                I64Arr = null;
            }
            else
            {
                for (int i = 0; i < n; i++) xs.Add(ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(F64Arr[i])));
                F64Arr = null;
            }
            Obj = xs;
            PrimListKind = 0;
            return xs;
        }
        public Val ListGetVal(int idx)
        {
            if (PrimListKind == 0) return ((List<Val>)Obj)[idx];
            if (PrimListKind == 1) return MakeInt(I64Arr[idx]);
            return ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(F64Arr[idx]));
        }
        public long ListGetI64(int idx)
        {
            if (PrimListKind == 1) return I64Arr[idx];
            return ((List<Val>)Obj)[idx].I;
        }
        public double ListGetF64(int idx)
        {
            if (PrimListKind == 2) return F64Arr[idx];
            Val v = ((List<Val>)Obj)[idx];
            return v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F;
        }
        public void ListPushVal(Val v)
        {
            if (PrimListKind == 1 && v.Kind == ValKind.Int) { ListPushI64(v.I); return; }
            if (PrimListKind == 2 && (v.Kind == ValKind.Float || v.Kind == ValKind.NaN))
            {
                ListPushF64(v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F);
                return;
            }
            EnsureBoxedList().Add(v);
        }
        public void ListPushI64(long v)
        {
            if (PrimListKind == 1)
            {
                if (TagInt == I64Arr.Length) Array.Resize(ref I64Arr, I64Arr.Length == 0 ? 8 : I64Arr.Length * 2);
                I64Arr[TagInt++] = v;
                return;
            }
            EnsureBoxedList().Add(MakeInt(v));
        }
        public void ListPushF64(double v)
        {
            if (PrimListKind == 2)
            {
                if (TagInt == F64Arr.Length) Array.Resize(ref F64Arr, F64Arr.Length == 0 ? 8 : F64Arr.Length * 2);
                F64Arr[TagInt++] = v;
                return;
            }
            EnsureBoxedList().Add(ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v)));
        }
        public void ListSetVal(int idx, Val v)
        {
            if (PrimListKind == 1 && v.Kind == ValKind.Int) { I64Arr[idx] = v.I; return; }
            if (PrimListKind == 2 && (v.Kind == ValKind.Float || v.Kind == ValKind.NaN))
            {
                F64Arr[idx] = v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F;
                return;
            }
            EnsureBoxedList()[idx] = v;
        }
        public void ListSetI64(int idx, long v)
        {
            if (PrimListKind == 1) { I64Arr[idx] = v; return; }
            EnsureBoxedList()[idx] = MakeInt(v);
        }
        public void ListSetF64(int idx, double v)
        {
            if (PrimListKind == 2) { F64Arr[idx] = v; return; }
            EnsureBoxedList()[idx] = ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v));
        }
        public Val ListPopVal()
        {
            if (PrimListKind == 0)
            {
                List<Val> xs = (List<Val>)Obj;
                if (xs.Count == 0) return null;
                Val last = xs[xs.Count - 1];
                xs.RemoveAt(xs.Count - 1);
                return last;
            }
            if (TagInt == 0) return null;
            TagInt--;
            return PrimListKind == 1 ? MakeInt(I64Arr[TagInt]) : ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(F64Arr[TagInt]));
        }
        public Val ListCopy()
        {
            if (PrimListKind == 1)
            {
                long[] cp = new long[TagInt];
                Array.Copy(I64Arr, 0, cp, 0, TagInt);
                return new Val { Kind = ValKind.List, PrimListKind = 1, I64Arr = cp, TagInt = TagInt };
            }
            if (PrimListKind == 2)
            {
                double[] cp = new double[TagInt];
                Array.Copy(F64Arr, 0, cp, 0, TagInt);
                return new Val { Kind = ValKind.List, PrimListKind = 2, F64Arr = cp, TagInt = TagInt };
            }
            return MakeList(new List<Val>((List<Val>)Obj));
        }

        public static readonly Val Unit = new Val { Kind = ValKind.Unit };
        public static readonly Val True = new Val { Kind = ValKind.Bool, B = true };
        public static readonly Val False = new Val { Kind = ValKind.Bool, B = false };
        public static readonly Val NoneVal = MakeVariant("Option", "None", EmptyVals);
        public static readonly Val[] EmptyVals = new Val[0];

        public static Val MakeBool(bool b) { return b ? True : False; }
        public static Val MakeInt(long n) { return new Val { Kind = ValKind.Int, I = n }; }
        public static Val MakeFloat(double d) { return new Val { Kind = ValKind.Float, F = d }; }
        public static Val MakeNaN(long bits) { return new Val { Kind = ValKind.NaN, I = bits }; }
        public static Val MakeRune(int cp) { return new Val { Kind = ValKind.Rune, TagInt = cp }; }
        public static Val MakeString(string s) { return new Val { Kind = ValKind.String, S = s ?? "" }; }
        public static Val MakeBytes(byte[] b) { return new Val { Kind = ValKind.Bytes, Raw = b ?? new byte[0] }; }
        public static Val MakeRange(long a, long b, bool incl) { return new Val { Kind = ValKind.Range, I = a, Hi = b, B = incl }; }
        public static Val MakeSimd(int kind, long lo, long hi) { return new Val { Kind = ValKind.Simd, TagInt = kind, I = lo, Hi = hi }; }
        public static Val MakeFailure(Failure f) { return new Val { Kind = ValKind.Failure, Obj = f }; }
        public static Val MakeTuple(Val[] items) { return new Val { Kind = ValKind.Tuple, Arr = items }; }
        public static Val MakeVariant(string owner, string tag, Val[] args) { return new Val { Kind = ValKind.Variant, S = owner, S2 = tag, Arr = args ?? EmptyVals }; }
        public static Val MakeRecord(string owner, string[] names, Val[] vals) { return new Val { Kind = ValKind.Record, S = owner, Names = names, Arr = vals }; }
        public static Val MakeClass(string owner, string[] names, Val[] vals) { return new Val { Kind = ValKind.Class, S = owner, Names = names, Arr = vals }; }
        public static Val MakeList(List<Val> items) { return new Val { Kind = ValKind.List, Obj = items }; }
        public static Val MakeSet(Table t) { return new Val { Kind = ValKind.Set, Obj = t }; }
        public static Val MakeMap(Table t) { return new Val { Kind = ValKind.Map, Obj = t }; }
        public static Val MakeMutable(Val content) { return new Val { Kind = ValKind.Mutable, Obj = new MutCol(content) }; }
        public static Val MakeBuilder(Val content) { return new Val { Kind = ValKind.Builder, Obj = new Box<Val>(content) }; }
        public static Val MakeByteBuilder() { return new Val { Kind = ValKind.ByteBuilder, Obj = new List<byte>() }; }
        public static Val MakeSlice(byte[] b) { return new Val { Kind = ValKind.Slice, Raw = b }; }
        public static Val MakeCell(Val init) { return new Val { Kind = ValKind.Cell, Obj = new Box<Val>(init) }; }
        public static Val MakeClosure(string fn, Val[] caps) { return new Val { Kind = ValKind.Closure, S = fn, Arr = caps ?? EmptyVals }; }
        public static Val MakeEvidence(string name, Val[] deps) { return new Val { Kind = ValKind.Evidence, S = name, Arr = deps ?? EmptyVals }; }
        public static Val MakeAtomic(Val init) { return new Val { Kind = ValKind.Atomic, Obj = new Box<Val>(init) }; }
        public static Val MakeMutex(Val init) { return new Val { Kind = ValKind.Mutex, Obj = new MutexObj(init) }; }
        public static Val MakeGuard(MutexObj m) { return new Val { Kind = ValKind.Guard, Obj = m }; }
        public static Val MakeChannel(ChannelObj ch) { return new Val { Kind = ValKind.Channel, Obj = ch }; }
        public static Val MakeTask(TaskObj t) { return new Val { Kind = ValKind.Task, Obj = t }; }
        public static Val MakeScope(int id) { return new Val { Kind = ValKind.Scope, TagInt = id }; }
        public static Val MakeHashState(long seed) { return new Val { Kind = ValKind.HashState, Obj = new Box<long>(seed) }; }

        public static Val Some(Val x) { return MakeVariant("Option", "Some", new Val[] { x }); }
        public static Val Ok(Val x) { return MakeVariant("Result", "Ok", new Val[] { x }); }
        public static Val Err(Val x) { return MakeVariant("Result", "Err", new Val[] { x }); }
        public static Val Option(Val x) { return x == null ? NoneVal : Some(x); }
    }

    public sealed class SchemaInfo
    {
        public string Name;
        public int Kind; // 0 = Record, 1 = Class, 2 = Enum
        public List<string> Fields = new List<string>();
        public List<bool> MutFlags = new List<bool>();
    }

    public sealed class FuncInfo
    {
        public string Name;
        public int ParamCount;
        public int EntryBlock;
        public int MaxSlot;
        public StepFn Step;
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
        public List<GuardEntry> Guards = new List<GuardEntry>();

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
            return Val.MakeFloat(BitConverter.Int64BitsToDouble(bits));
        }

        public static long BitsOf(Val v)
        {
            if (v.Kind == ValKind.NaN) return v.I;
            if (v.Kind == ValKind.Float) return BitConverter.DoubleToInt64Bits(v.F);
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
            string sa = a.Kind == ValKind.Float ? FloatFmt.Format(a.F) : "NaN";
            string sb = b.Kind == ValKind.Float ? FloatFmt.Format(b.F) : "NaN";
            return "F64x2(" + sa + ", " + sb + ")";
        }

        public static string ShowScalar(Val v)
        {
            switch (v.Kind)
            {
                case ValKind.Unit: return "unit";
                case ValKind.Bool: return v.B ? "true" : "false";
                case ValKind.Int: return v.I.ToString(CultureInfo.InvariantCulture);
                case ValKind.Float: return FloatFmt.Format(v.F);
                case ValKind.NaN: return "NaN";
                case ValKind.Rune: return RuneString(v.TagInt);
                case ValKind.String: return v.S;
                case ValKind.Simd: return ShowSimd(v.TagInt, v.I, v.Hi);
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
                case ValKind.Float: return FloatFmt.Format(v.F);
                case ValKind.NaN: return "NaN";
                case ValKind.Rune: return "'" + RuneString(v.TagInt) + "'";
                case ValKind.String: return QuoteBytes(StrictUtf8.GetBytes(v.S));
                case ValKind.Bytes: return "Bytes(" + QuoteBytes(v.Raw) + ")";
                case ValKind.Simd: return ShowSimd(v.TagInt, v.I, v.Hi);
                case ValKind.Range: return v.I.ToString(CultureInfo.InvariantCulture) + (v.B ? ".." : "..<") + v.Hi.ToString(CultureInfo.InvariantCulture);
                case ValKind.Failure:
                    {
                        Failure f = (Failure)v.Obj;
                        string[] sups = new string[f.Suppressed.Count];
                        for (int i = 0; i < sups.Length; i++) sups[i] = QuoteBytes(StrictUtf8.GetBytes(f.Suppressed[i].Message));
                        return "Failure(" + QuoteBytes(StrictUtf8.GetBytes(f.Primary)) + ", [" + string.Join(", ", sups) + "])";
                    }
                case ValKind.Tuple: return "(" + JoinValues(v.Arr) + ")";
                case ValKind.Variant:
                    return v.Arr.Length == 0 ? ("." + v.S2) : ("." + v.S2 + "(" + JoinValues(v.Arr) + ")");
                case ValKind.Record:
                    {
                        string[] fs = new string[v.Names.Length];
                        for (int i = 0; i < fs.Length; i++) fs[i] = v.Names[i] + " = " + ShowValue(v.Arr[i]);
                        return "{" + string.Join(", ", fs) + "}";
                    }
                case ValKind.List:
                    {
                        List<Val> xs = v.EnsureBoxedList();
                        return "[" + JoinValues(xs.ToArray()) + "]";
                    }
                case ValKind.Set:
                    {
                        Table t = (Table)v.Obj;
                        Val[] ks = new Val[t.Ordered.Count];
                        for (int i = 0; i < ks.Length; i++) ks[i] = t.Ordered[i].Key;
                        return "Set[" + JoinValues(ks) + "]";
                    }
                case ValKind.Map:
                    {
                        Table t = (Table)v.Obj;
                        Val[] es = new Val[t.Ordered.Count];
                        for (int i = 0; i < es.Length; i++) es[i] = Val.MakeTuple(new Val[] { t.Ordered[i].Key, t.Ordered[i].Item });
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
        public static Val IntOpt(bool ok, long v) { return ok ? Val.Some(Val.MakeInt(v)) : Val.NoneVal; }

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
            if (op == "-" && a.Kind == ValKind.Float) return Val.MakeFloat(-a.F);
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
                long bits = double.IsNaN(a.F) ? BitConverter.DoubleToInt64Bits(a.F) : b.I;
                return NaNBinary(op, bits);
            }
            if (a.Kind == ValKind.Float && b.Kind == ValKind.Float)
            {
                double x = a.F, y = b.F;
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
                    double f = a.F;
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
                byte[] bs = args[0].Raw;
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
            if (method == "from_bits") return Val.MakeSimd(3, args[0].I, args[0].Hi);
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

            long lo = args[0].I, hi = args[0].Hi;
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
                case "and": return Val.MakeSimd(kind, lo & args[1].I, hi & args[1].Hi);
                case "or": return Val.MakeSimd(kind, lo | args[1].I, hi | args[1].Hi);
                case "xor": return Val.MakeSimd(kind, lo ^ args[1].I, hi ^ args[1].Hi);
                case "bitselect":
                    return Val.MakeSimd(kind, (lo & args[1].I) | ((~lo) & args[2].I), (hi & args[1].Hi) | ((~hi) & args[2].Hi));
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
                    long a = U8Get(lo, hi, i), b = U8Get(args[1].I, args[1].Hi, i), r;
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
                    long a = I32Get(lo, hi, i), b = I32Get(args[1].I, args[1].Hi, i), r;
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
                long rlo = args[1].I, rhi = args[1].Hi;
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
                long c1 = F64Cmp(at, method, hi, args[1].Hi, out err);
                return Val.MakeSimd(2, c0, c1);
            }
            long b0 = F64Bin(at, method, lo, args[1].I, out err);
            long b1 = F64Bin(at, method, hi, args[1].Hi, out err);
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

        public static long WriteInt(long h, long n) { return WriteWord(WriteByte(h, 3), n); }

        public static long WriteBytes(long h, long tag, byte[] data)
        {
            long state = WriteWord(WriteByte(h, tag), data.Length);
            for (int i = 0; i < data.Length; i++) state = WriteByte(state, data[i]);
            return state;
        }

        public static long WriteView(long h, byte[] data) { return WriteBytes(h, 0x42, data); }

        public static long Hash(Rt rt, Frame f, long h, Val key, out Failure err)
        {
            err = null;
            switch (key.Kind)
            {
                case ValKind.Unit: return WriteByte(h, 1);
                case ValKind.Bool: return WriteByte(WriteByte(h, 2), key.B ? 1 : 0);
                case ValKind.Int: return WriteInt(h, key.I);
                case ValKind.Rune: return WriteWord(WriteByte(h, 5), key.TagInt);
                case ValKind.String: return WriteBytes(h, 0x53, ScalarOps.StrictUtf8.GetBytes(key.S));
                case ValKind.Bytes: return WriteView(h, key.Raw);
                case ValKind.Simd:
                    if (key.TagInt == 3) throw new InvalidOperationException("F64x2 has no inherent Hashable");
                    return WriteWord(WriteWord(WriteByte(h, 0x30 + key.TagInt), key.I), key.Hi);
                case ValKind.Tuple: return SeqHash(rt, f, h, 0x18, key.Arr, out err);
                case ValKind.List: return SeqHash(rt, f, h, 0x14, key.EnsureBoxedList().ToArray(), out err);
                case ValKind.Variant:
                    if (key.S == "Option" && key.S2 == "None") return WriteByte(h, 0x10);
                    if (key.S == "Option" && key.S2 == "Some") return Hash(rt, f, WriteByte(h, 0x11), key.Arr[0], out err);
                    if (key.S == "Result" && key.S2 == "Ok") return Hash(rt, f, WriteByte(h, 0x12), key.Arr[0], out err);
                    if (key.S == "Result" && key.S2 == "Err") return Hash(rt, f, WriteByte(h, 0x13), key.Arr[0], out err);
                    return NominalHash(rt, f, h, key.S, key, out err);
                case ValKind.Record:
                    return NominalHash(rt, f, h, key.S, key, out err);
                case ValKind.Map:
                    return TableHash(rt, f, h, (Table)key.Obj, true, out err);
                case ValKind.Set:
                    return TableHash(rt, f, h, (Table)key.Obj, false, out err);
                default:
                    throw new InvalidOperationException("value has no inherent Hashable: " + key.Kind);
            }
        }

        private static long SeqHash(Rt rt, Frame f, long h, long tag, Val[] xs, out Failure err)
        {
            err = null;
            long state = WriteWord(WriteByte(h, tag), xs.Length);
            for (int i = 0; i < xs.Length; i++)
            {
                state = Hash(rt, f, state, xs[i], out err);
                if (err != null) return 0;
            }
            return state;
        }

        private static long TableHash(Rt rt, Frame f, long h, Table t, bool isMap, out Failure err)
        {
            err = null;
            long sum = 0;
            for (int i = 0; i < t.Ordered.Count; i++)
            {
                Entry e = t.Ordered[i];
                long entry = isMap ? Hash(rt, f, WriteWord(FnvOffset, e.Hash), e.Item, out err) : e.Hash;
                if (err != null) return 0;
                sum = unchecked(sum + entry);
            }
            return WriteWord(WriteWord(WriteByte(h, isMap ? 0x16 : 0x15), t.Ordered.Count), sum);
        }

        private static long NominalHash(Rt rt, Frame f, long h, string owner, Val key, out Failure err)
        {
            Val hs = Val.MakeHashState(h);
            rt.ApplyPure(f, owner + ".hash", new Val[] { key, hs }, out err);
            if (err != null) return 0;
            return ((Box<long>)hs.Obj).Value;
        }

        private static bool NominalEq(Rt rt, Frame f, string owner, Val a, Val b, out Failure err)
        {
            Val res = rt.ApplyPure(f, owner + ".eq", new Val[] { a, b }, out err);
            if (err != null) return false;
            return res.B;
        }

        public static bool Compare(Rt rt, Frame f, bool asKey, Val a, Val b, out Failure err)
        {
            err = null;
            if (a.Kind == ValKind.NaN || b.Kind == ValKind.NaN) return false;
            if (a.Kind != b.Kind) return false;
            switch (a.Kind)
            {
                case ValKind.Unit: return true;
                case ValKind.Bool: return a.B == b.B;
                case ValKind.Int: return a.I == b.I;
                case ValKind.Float: return a.F == b.F;
                case ValKind.Rune: return a.TagInt == b.TagInt;
                case ValKind.String: return string.Equals(a.S, b.S, StringComparison.Ordinal);
                case ValKind.Bytes:
                    if (a.Raw.Length != b.Raw.Length) return false;
                    for (int i = 0; i < a.Raw.Length; i++) if (a.Raw[i] != b.Raw[i]) return false;
                    return true;
                case ValKind.Simd:
                    if (a.TagInt != b.TagInt) return false;
                    if (a.TagInt == 3) return SimdOps.F64EqBits(a.I, b.I) && SimdOps.F64EqBits(a.Hi, b.Hi);
                    return a.I == b.I && a.Hi == b.Hi;
                case ValKind.Range: return a.I == b.I && a.Hi == b.Hi && a.B == b.B;
                case ValKind.Failure:
                    {
                        Failure x = (Failure)a.Obj, y = (Failure)b.Obj;
                        if (x.Primary != y.Primary || x.Suppressed.Count != y.Suppressed.Count) return false;
                        for (int i = 0; i < x.Suppressed.Count; i++)
                            if (x.Suppressed[i].Message != y.Suppressed[i].Message) return false;
                        return true;
                    }
                case ValKind.Tuple: return SeqEq(rt, f, asKey, a.Arr, b.Arr, out err);
                case ValKind.List:
                    if (a.PrimListKind == 1 && b.PrimListKind == 1)
                    {
                        if (a.TagInt != b.TagInt) return false;
                        for (int i = 0; i < a.TagInt; i++) if (a.I64Arr[i] != b.I64Arr[i]) return false;
                        return true;
                    }
                    return SeqEq(rt, f, asKey, a.EnsureBoxedList().ToArray(), b.EnsureBoxedList().ToArray(), out err);
                case ValKind.Set: return TablesEq(rt, f, asKey, false, (Table)a.Obj, (Table)b.Obj, out err);
                case ValKind.Map: return TablesEq(rt, f, asKey, true, (Table)a.Obj, (Table)b.Obj, out err);
                case ValKind.Variant:
                    if (a.S != b.S) return false;
                    if (asKey && a.S != "Option" && a.S != "Result") return NominalEq(rt, f, a.S, a, b, out err);
                    if (a.S2 != b.S2) return false;
                    return SeqEq(rt, f, asKey, a.Arr, b.Arr, out err);
                case ValKind.Record:
                    if (a.S != b.S) return false;
                    if (asKey && a.S != "Option" && a.S != "Result") return NominalEq(rt, f, a.S, a, b, out err);
                    if (a.Names.Length != b.Names.Length) return false;
                    for (int i = 0; i < a.Names.Length; i++)
                    {
                        if (a.Names[i] != b.Names[i]) return false;
                        if (!Compare(rt, f, asKey, a.Arr[i], b.Arr[i], out err) || err != null) return false;
                    }
                    return true;
                default: return false;
            }
        }

        private static bool SeqEq(Rt rt, Frame f, bool asKey, Val[] xs, Val[] ys, out Failure err)
        {
            err = null;
            if (xs.Length != ys.Length) return false;
            for (int i = 0; i < xs.Length; i++)
            {
                if (!Compare(rt, f, asKey, xs[i], ys[i], out err) || err != null) return false;
            }
            return true;
        }

        private static bool TablesEq(Rt rt, Frame f, bool asKey, bool values, Table x, Table y, out Failure err)
        {
            err = null;
            if (x.Ordered.Count != y.Ordered.Count) return false;
            for (int i = 0; i < x.Ordered.Count; i++)
            {
                Entry e = x.Ordered[i];
                Entry other = Lookup(rt, f, y, e.Hash, e.Key, out err);
                if (err != null) return false;
                if (other == null) return false;
                if (values && (!Compare(rt, f, asKey, e.Item, other.Item, out err) || err != null)) return false;
            }
            return true;
        }

        private static Entry Lookup(Rt rt, Frame f, Table t, long h, Val key, out Failure err)
        {
            err = null;
            List<Entry> xs = t.Bucket(h);
            if (xs == null) return null;
            for (int i = 0; i < xs.Count; i++)
            {
                if (Compare(rt, f, true, xs[i].Key, key, out err)) return xs[i];
                if (err != null) return null;
            }
            return null;
        }

        public static Val Member(Rt rt, Frame f, Table t, bool isMap, string op, Val[] args, out bool changed, out Failure err)
        {
            changed = false;
            Val key = args[0];
            long h = Hash(rt, f, FnvOffset, key, out err);
            if (err != null) return null;
            Entry found = Lookup(rt, f, t, h, key, out err);
            if (err != null) return null;
            bool present = found != null;
            Val prev = present ? Val.Some(found.Item) : Val.NoneVal;
            switch (op)
            {
                case "get": return prev;
                case "contains": return Val.MakeBool(present);
                case "insert":
                    if (isMap)
                    {
                        if (!present) t.Add(h, key, args[1]); else found.Item = args[1];
                        changed = true;
                        return prev;
                    }
                    if (!present) { t.Add(h, key, Val.Unit); changed = true; }
                    return Val.MakeBool(!present);
                case "remove":
                    if (present) { t.Remove(found); changed = true; }
                    return isMap ? prev : Val.MakeBool(present);
                default: throw new InvalidOperationException("invalid table op: " + op);
            }
        }
    }

    internal static class ColOps
    {
        public static Val Contents(Val recv)
        {
            if (recv.Kind == ValKind.Builder)
            {
                Val v = ((Box<Val>)recv.Obj).Value;
                if (v == null) throw new InvalidOperationException("frozen builder");
                return v;
            }
            if (recv.Kind == ValKind.Mutable) return ((MutCol)recv.Obj).Content;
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
                case "builder_bytes": return Val.MakeBuilder(Val.MakeByteBuilder());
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
            Box<Val> b = (Box<Val>)recv.Obj;
            Val x = b.Value;
            if (x == null) throw new InvalidOperationException("frozen builder");
            b.Value = null;
            if (x.Kind == ValKind.ByteBuilder) return Val.MakeBytes(((List<byte>)x.Obj).ToArray());
            return x;
        }

        public static byte[] AsView(Val recv)
        {
            Val c = Contents(recv);
            if (c.Kind == ValKind.Bytes || c.Kind == ValKind.Slice) return c.Raw;
            if (c.Kind == ValKind.ByteBuilder) return ((List<byte>)c.Obj).ToArray();
            throw new InvalidOperationException("expected byte view");
        }

        public static long LengthOf(Val x)
        {
            switch (x.Kind)
            {
                case ValKind.List: return x.ListLen();
                case ValKind.Set:
                case ValKind.Map: return ((Table)x.Obj).Ordered.Count;
                case ValKind.Bytes:
                case ValKind.Slice: return x.Raw.Length;
                case ValKind.ByteBuilder: return ((List<byte>)x.Obj).Count;
                default: throw new InvalidOperationException("invalid len target");
            }
        }

        public static Val FieldGet(Span at, string name, Val recv, out Failure err)
        {
            err = null;
            Val c = Contents(recv);
            if (c.Kind == ValKind.Record)
            {
                for (int i = 0; i < c.Names.Length; i++)
                    if (c.Names[i] == name) return c.Arr[i];
                throw new InvalidOperationException("unknown field " + name);
            }
            if (c.Kind == ValKind.Class)
            {
                for (int i = 0; i < c.Names.Length; i++)
                    if (c.Names[i] == name) return c.GetClassField(i);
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
                if (name == "start") return Val.MakeInt(c.I);
                if (name == "stop") return Val.MakeInt(c.Hi);
                if (name == "inclusive") return Val.MakeBool(c.B);
                if (name == "len")
                {
                    if (c.Hi < c.I) { err = Failure.Simple(at, "range length overflow"); return null; }
                    long diff;
                    if (!ScalarOps.CheckedSub(c.Hi, c.I, out diff)) { err = Failure.Simple(at, "range length overflow"); return null; }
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
                Val[] next = (Val[])rec.Arr.Clone();
                for (int i = 0; i < rec.Names.Length; i++) if (rec.Names[i] == name) { next[i] = val; break; }
                b.Value = Val.MakeRecord(rec.S, rec.Names, next);
                return;
            }
            if (recv.Kind == ValKind.Class)
            {
                for (int i = 0; i < recv.Names.Length; i++) if (recv.Names[i] == name) { recv.SetClassFieldObj(i, val); return; }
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
                    int end = CheckStop(at, sz, sub.I, sub.Hi, sub.B, out err);
                    if (err != null) return null;
                    List<Val> res = new List<Val>(end - (int)sub.I);
                    for (int i = (int)sub.I; i < end; i++) res.Add(c.ListGetVal(i));
                    return Val.MakeList(res);
                }
            }
            if (c.Kind == ValKind.Bytes)
            {
                if (sub.Kind == ValKind.Int)
                {
                    int idx = CheckIndex(at, c.Raw.Length, sub.I, out err);
                    return err != null ? null : Val.MakeInt(c.Raw[idx]);
                }
                if (sub.Kind == ValKind.Range)
                {
                    byte[] s = SliceBytes(at, c.Raw, sub.I, sub.Hi, sub.B, out err);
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
                    try { return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(recv.Raw))); }
                    catch (DecoderFallbackException) { return Val.Err(Val.MakeString("invalid UTF-8")); }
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
                        ((List<byte>)recv.Obj).Add((byte)bv);
                        return Val.Unit;
                    }
                case "set_byte":
                    {
                        int bv = ValidByte(at, args[2], out err);
                        if (err != null) return null;
                        List<byte> buf = (List<byte>)recv.Obj;
                        int idx = CheckIndex(at, buf.Count, args[1].I, out err);
                        if (err != null) return null;
                        buf[idx] = (byte)bv;
                        return Val.Unit;
                    }
                case "push_string":
                    ((List<byte>)recv.Obj).AddRange(ScalarOps.StrictUtf8.GetBytes(args[1].S));
                    return Val.Unit;
                case "push_slice":
                    ((List<byte>)recv.Obj).AddRange(AsView(args[1]));
                    return Val.Unit;
                default: throw new InvalidOperationException("invalid string op: " + op);
            }
        }

        public static void Changed(Val recv)
        {
            if (recv.Kind == ValKind.Mutable) ((MutCol)recv.Obj).Version++;
        }

        public static Val Member(Rt rt, Frame f, Span at, string op, Val[] args, out Failure err)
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
                if (op == "entries")
                {
                    List<Val> es = new List<Val>(t.Ordered.Count);
                    for (int i = 0; i < t.Ordered.Count; i++) es.Add(Val.MakeTuple(new Val[] { t.Ordered[i].Key, t.Ordered[i].Item }));
                    return Val.MakeList(es);
                }
                if (op == "snapshot") return Val.MakeMap(t.Clone());
                Val[] rest = SliceArgs(args);
                bool ch;
                Val r = KeyOps.Member(rt, f, t, true, op, rest, out ch, out err);
                if (err == null && ch) Changed(recv);
                return r;
            }
            if (c.Kind == ValKind.Set)
            {
                Table t = (Table)c.Obj;
                if (op == "snapshot") return Val.MakeSet(t.Clone());
                Val[] rest = SliceArgs(args);
                bool ch;
                Val r = KeyOps.Member(rt, f, t, false, op, rest, out ch, out err);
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
                            Stream stdout = Console.OpenStandardOutput();
                            stdout.Write(xs[0].Raw, 0, xs[0].Raw.Length);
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
                        return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(File.ReadAllBytes(xs[0].S))));
                    case "write_file":
                        File.WriteAllBytes(xs[0].S, ScalarOps.StrictUtf8.GetBytes(xs[1].S));
                        return Val.Ok(Val.Unit);
                    case "read_file_bytes":
                        return Val.Ok(Val.MakeBytes(File.ReadAllBytes(xs[0].S)));
                    case "write_file_bytes":
                        File.WriteAllBytes(xs[0].S, xs[1].Raw);
                        return Val.Ok(Val.Unit);
                    case "create_file_excl":
                        using (FileStream fs = new FileStream(xs[0].S, FileMode.CreateNew, FileAccess.Write, FileShare.None))
                        {
                            fs.Write(xs[1].Raw, 0, xs[1].Raw.Length);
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

    internal enum FiberStatus { Fresh, Running, Receiving, Woken, Joining, Draining, Interrupted, Finished }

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
        public Failure InterruptReason;
        public DrainState InterruptDrain;
        public Stack<Frame> Stack = new Stack<Frame>();
    }

    internal sealed class QueueItem { public int Id; public int Gen; public QueueItem(int i, int g) { Id = i; Gen = g; } }

    internal sealed class Scheduler
    {
        public int Current;
        public Dictionary<int, Fiber> Fibers = new Dictionary<int, Fiber>();
        public int NextFiber = 1;
        public Dictionary<int, GroupState> Groups = new Dictionary<int, GroupState>();
        public int NextGroup = 1;
        public Queue<QueueItem> Ready = new Queue<QueueItem>();

        public Scheduler(Span at)
        {
            Groups[0] = new GroupState(0, at);
            Fiber root = new Fiber();
            root.Task = new TaskObj(0);
            root.Status = FiberStatus.Running;
            root.Group = 0;
            Fibers[0] = root;
        }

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
            Fibers[id] = f;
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
            if (!Fibers.TryGetValue(id, out t)) return;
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
                if (Fibers.TryGetValue(t.JoinTarget.Id, out tf)) Unregister(tf.Waiters, id);
            }
            else if (t.Status == FiberStatus.Draining)
            {
                Fiber cf;
                if (Fibers.TryGetValue(t.DrainChild, out cf)) Unregister(cf.Waiters, id);
                d = t.Drain;
            }
            t.Status = FiberStatus.Interrupted;
            t.InterruptReason = reason;
            t.InterruptDrain = d;
            Enqueue(id);
        }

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
            Groups[id] = new GroupState(owner.Group, at);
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
                if (!Fibers.TryGetValue(cid, out child))
                {
                    d.Batch.RemoveAt(d.Batch.Count - 1);
                }
                else if (child.Status == FiberStatus.Finished)
                {
                    if (!child.Task.Ok && !child.Task.Joined) AddFailure(d, child.Task.Error);
                    Fibers.Remove(cid);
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
            if (gid != 0) Groups.Remove(gid);
            resOk = d.Ok; resVal = d.Value; resErr = d.Error;
            return true;
        }
    }

    public sealed class Rt
    {
        private readonly List<string> _sources = new List<string>();
        private readonly List<Span> _spans = new List<Span>();
        private readonly Dictionary<string, SchemaInfo> _schemas = new Dictionary<string, SchemaInfo>();
        private readonly Dictionary<string, string> _consts = new Dictionary<string, string>();
        private readonly List<string> _constOrder = new List<string>();
        private readonly Dictionary<string, FuncInfo> _funcs = new Dictionary<string, FuncInfo>();
        private SchemaInfo _curSchema;
        private FuncInfo _curFunc;
        private string _entryName = "main";
        private bool _cliMode;
        private int _cliRetKind = -1;

        private readonly List<int> _args = new List<int>();
        private readonly List<string> _strs = new List<string>();
        private readonly List<int> _edgeDst = new List<int>();
        private readonly List<int> _edgeSrc = new List<int>();

        private readonly Dictionary<string, Val> _constCache = new Dictionary<string, Val>();
        private readonly HashSet<string> _constActive = new HashSet<string>();
        private readonly List<string> _traceLog = new List<string>();
        private Scheduler _sched = new Scheduler(Span.None);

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
        }

        public void AddField(string name, int isMut)
        {
            _curSchema.Fields.Add(name);
            _curSchema.MutFlags.Add(isMut != 0);
        }

        public void AddConst(string name, string initFn)
        {
            _consts[name] = initFn;
            _constOrder.Add(name);
        }

        public void BeginFunc(string name, int paramCount, int entryBlock, int maxSlot, StepFn step)
        {
            _curFunc = new FuncInfo { Name = name, ParamCount = paramCount, EntryBlock = entryBlock, MaxSlot = maxSlot, Step = step };
            _funcs[name] = _curFunc;
        }

        public void AddFuncParamSlot(int slot) { _curFunc.EntryParamSlots.Add(slot); }
        public void AddFuncEffect(string eff) { _curFunc.Effects.Add(eff); }

        public void SetEntry(string name, int cliMode, int cliRetKind)
        {
            _entryName = name;
            _cliMode = cliMode != 0;
            _cliRetKind = cliRetKind;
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

        public void ClearArgs() { _args.Clear(); }
        public void PushArg(int slot) { _args.Add(slot); }
        public void ClearStrs() { _strs.Clear(); }
        public void PushStr(string s) { _strs.Add(s); }

        public void BeginEdge() { _edgeDst.Clear(); _edgeSrc.Clear(); }
        public void AddEdgePair(int dst, int src) { _edgeDst.Add(dst); _edgeSrc.Add(src); }

        public void CommitEdge(Frame f, int targetBlock)
        {
            Val[] vals = new Val[_edgeSrc.Count];
            for (int i = 0; i < vals.Length; i++) vals[i] = f.GetSlot(_edgeSrc[i]);
            for (int i = 0; i < vals.Length; i++) f.SetSlot(_edgeDst[i], vals[i]);
            f.Block = targetBlock;
            f.Pc = 0;
        }

        public void CommitTailSelf(Frame f, int entryBlock)
        {
            Val[] vals = new Val[_edgeSrc.Count];
            for (int i = 0; i < vals.Length; i++) vals[i] = f.GetSlot(_edgeSrc[i]);
            Array.Clear(f.Slots, 0, f.Slots.Length);
            for (int i = 0; i < vals.Length; i++) f.SetSlot(_edgeDst[i], vals[i]);
            f.Block = entryBlock;
            f.Pc = 0;
        }

        public int Truth(Frame f, int slot) { return f.GetSlot(slot).B ? 1 : 0; }
        public string TagOf(Frame f, int slot) { return f.GetSlot(slot).S2; }

        public int Tick(Frame f)
        {
            if (_bounded)
            {
                if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
                _fuel--;
            }
            return 0;
        }

        public int BeginInstr(Frame f, int nextPc, int dst, int srcId, int start, int stop, int line, int col)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            string src = (srcId >= 0 && srcId < _sources.Count) ? _sources[srcId] : "";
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
            Val[] all = new Val[cb.Arr.Length + xs.Length];
            Array.Copy(cb.Arr, 0, all, 0, cb.Arr.Length);
            Array.Copy(xs, 0, all, cb.Arr.Length, xs.Length);
            return PauseInvoke(cb.S, all, at, depth, after);
        }

        private int SetVal(Frame f, Val v) { f.SetSlot(f.Dst, v); return 0; }

        private Val[] ReadArgs(Frame f)
        {
            Val[] xs = new Val[_args.Count];
            for (int i = 0; i < xs.Length; i++) xs[i] = f.GetSlot(_args[i]);
            return xs;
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
            List<Val> items = c.EnsureBoxedList();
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

        public int ExecOp(Frame f, string op, string aux, int auxInt)
        {
            Val[] xs = ReadArgs(f);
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
                    if (aux == "==" || aux == "!=")
                    {
                        bool eq = KeyOps.Compare(this, f, false, xs[0], xs[1], out err);
                        if (err != null) return PauseErr(err);
                        return SetVal(f, Val.MakeBool(aux == "==" ? eq : !eq));
                    }
                    {
                        Val r = ScalarOps.Binary(at, aux, xs[0], xs[1], out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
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
                    return SetVal(f, HostOps.Exec(aux, xs));
                case "async_io_op":
                    if (_bounded) return Reject(at, "async IO operation net." + aux + " is not allowed in constant evaluation");
                    {
                        Failure cancel = _sched.TakeCancel();
                        if (cancel != null) return PauseErr(cancel);
                        if (aux == "sleep_ms" && xs[0].I == 0)
                        {
                            _sched.Fibers[_sched.Current].WokenVal = Val.Ok(Val.Unit);
                            _sched.Suspend(FiberStatus.Woken);
                            _ctrl = CtrlKind.Parked;
                            return 1;
                        }
                        return SetVal(f, Val.Err(Val.MakeString("unsupported")));
                    }
                case "tuple_make": return SetVal(f, Val.MakeTuple(xs));
                case "tuple_get": return SetVal(f, xs[0].Arr[auxInt]);
                case "construct":
                    {
                        SchemaInfo sc = _schemas[aux];
                        string[] names = sc.Fields.ToArray();
                        return SetVal(f, sc.Kind == 1 ? Val.MakeClass(aux, names, xs) : Val.MakeRecord(aux, names, xs));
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
                        Val[] next = (Val[])src.Arr.Clone();
                        for (int i = 0; i < _strs.Count; i++)
                        {
                            string fname = _strs[i];
                            for (int j = 0; j < src.Names.Length; j++)
                                if (src.Names[j] == fname) { next[j] = xs[i + 1]; break; }
                        }
                        return SetVal(f, Val.MakeRecord(src.S, src.Names, next));
                    }
                case "variant":
                    return SetVal(f, Val.MakeVariant(_strs[0], _strs[1], xs));
                case "tag_is":
                    return SetVal(f, Val.MakeBool(xs[0].S2 == aux));
                case "payload":
                    return SetVal(f, xs[0].Arr[auxInt]);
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
                        Val r = ColOps.Member(this, f, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_new":
                    return SetVal(f, ColOps.CreateBuilder(aux, xs));
                case "builder_op":
                    {
                        Val r = ColOps.Member(this, f, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_freeze":
                    return SetVal(f, ColOps.Freeze(xs[0]));
                case "slice_borrow":
                    {
                        byte[] view = ColOps.AsView(xs[0]);
                        byte[] sl = ColOps.SliceBytes(at, view, xs[1].I, xs[1].Hi, xs[1].B, out err);
                        return err != null ? PauseErr(err) : SetVal(f, Val.MakeSlice(sl));
                    }
                case "slice_op":
                    if (aux == "write_int" || aux == "write_bytes")
                    {
                        Box<long> hs = (Box<long>)xs[0].Obj;
                        hs.Value = aux == "write_int" ? KeyOps.WriteInt(hs.Value, xs[1].I) : KeyOps.WriteView(hs.Value, xs[1].Raw);
                        return SetVal(f, Val.Unit);
                    }
                    {
                        Val r = ColOps.StringOp(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "cell_new": return SetVal(f, Val.MakeCell(xs[0]));
                case "cell_get": return SetVal(f, ((Box<Val>)xs[0].Obj).Value);
                case "cell_set": ((Box<Val>)xs[0].Obj).Value = xs[1]; return SetVal(f, Val.Unit);
                case "closure_make": return SetVal(f, Val.MakeClosure(aux, xs));
                case "call_direct": return PauseInvoke(aux, xs, at, f.Depth + 1, Continuation.Store);
                case "call_indirect":
                    {
                        Val[] rest = new Val[xs.Length - 1];
                        Array.Copy(xs, 1, rest, 0, rest.Length);
                        return PauseClosure(xs[0], rest, at, f.Depth + 1, Continuation.Store);
                    }
                case "evidence_make": return SetVal(f, Val.MakeEvidence(aux, xs));
                case "call_witness":
                    {
                        Val ev = xs[0];
                        string target = ev.S + "." + aux;
                        if (_funcs.ContainsKey(target))
                        {
                            Val[] callArgs = new Val[ev.Arr.Length + xs.Length - 1];
                            Array.Copy(ev.Arr, 0, callArgs, 0, ev.Arr.Length);
                            Array.Copy(xs, 1, callArgs, ev.Arr.Length, xs.Length - 1);
                            return PauseInvoke(target, callArgs, at, f.Depth + 1, Continuation.Store);
                        }
                        if (aux == "show") return SetVal(f, Val.MakeString(ScalarOps.ShowScalar(xs[1])));
                        if (aux == "eq")
                        {
                            bool eq = KeyOps.Compare(this, f, true, xs[1], xs[2], out err);
                            return err != null ? PauseErr(err) : SetVal(f, Val.MakeBool(eq));
                        }
                        if (aux == "hash")
                        {
                            Box<long> hs = (Box<long>)xs[2].Obj;
                            long nh = KeyOps.Hash(this, f, hs.Value, xs[1], out err);
                            if (err != null) return PauseErr(err);
                            hs.Value = nh;
                            return SetVal(f, Val.Unit);
                        }
                        throw new InvalidOperationException("unknown witness method: " + target);
                    }
                case "defer_push":
                    f.Guards.Add(new GuardEntry(xs[0]));
                    return SetVal(f, Val.Unit);
                case "defer_run":
                    {
                        GuardEntry g = f.Guards[f.Guards.Count - 1];
                        f.Guards.RemoveAt(f.Guards.Count - 1);
                        return PauseClosure(g.Cleanup, Val.EmptyVals, at, f.Depth, Continuation.Discard);
                    }
                case "recover_enter":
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
                    return SetVal(f, Val.MakeBool(object.ReferenceEquals(xs[0].Obj, xs[1].Obj) && (xs[0].Kind == ValKind.Mutable || (xs[0].Kind == ValKind.Class && object.ReferenceEquals(xs[0].Arr, xs[1].Arr)))));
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
                            Val sum = ScalarOps.Binary(at, "+", old, xs[1], out err);
                            if (err != null) return PauseErr(err);
                            cell.Value = sum;
                            return SetVal(f, old);
                        }
                        throw new InvalidOperationException("invalid atomic op: " + aux);
                    }
                case "mutex_op":
                    if (aux == "new") return SetVal(f, Val.MakeMutex(xs[0]));
                    if (aux == "get") return SetVal(f, ((MutexObj)xs[0].Obj).Contents);
                    if (aux == "set") { ((MutexObj)xs[0].Obj).Contents = xs[1]; return SetVal(f, Val.Unit); }
                    if (aux == "with_lock")
                    {
                        MutexObj m = (MutexObj)xs[0].Obj;
                        if (m.Poisoned) return PauseErr(Failure.Simple(at, "mutex poisoned"));
                        if (m.Locked) return PauseErr(Failure.Simple(at, "mutex already locked"));
                        m.Locked = true;
                        Val guard = Val.MakeGuard(m);
                        Continuation cont = new Continuation { Kind = ContKind.Unlock, Guard = guard };
                        return PauseClosure(xs[1], new Val[] { guard }, at, f.Depth + 1, cont);
                    }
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
                        Val[] callArgs = fi.ParamCount == cb.Arr.Length ? Val.EmptyVals : new Val[] { scope };
                        return PauseClosure(cb, callArgs, at, f.Depth + 1, Continuation.ScopeExit);
                    }
                case "par_map":
                    return StartIter(f, xs[0], xs[1], true);
                case "par_reduce":
                    {
                        List<Val> items = xs[0].EnsureBoxedList();
                        if (items.Count == 0) return SetVal(f, Val.NoneVal);
                        ReduceState rs = new ReduceState { Items = items, Callback = xs[1] };
                        return ReduceStep(f, rs, 0, items.Count);
                    }
                default:
                    throw new InvalidOperationException("unknown op: " + op);
            }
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
                    if (ok) _constCache[after.Name] = val;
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
            if (f.Guards.Count == 0)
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
                    Frame nf = new Frame(code, depth, after, at);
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
                    if (stack.Count == 0) { exitOk = ok; exitVal = v; exitErr = e; return true; }
                    Resume(stack.Peek(), popped.After, ok, v, e);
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

        // ---- Wave 2 unboxed CIL fast-path helpers (strict C# 5) ----
        public static int CanRunFast(Rt rt, Frame f, int entryBlock)
        {
            return (!rt._bounded && f.Block == entryBlock && f.Pc == 0 && f.Guards.Count == 0 && f.Depth < 256) ? 1 : 0;
        }
        public static int FrameDepth(Frame f) { return f.Depth; }
        public static Val FrameSlot(Frame f, int slot) { return f.Slots[slot]; }
        public static int FinishVal(Rt rt, Val v)
        {
            rt._ctrl = CtrlKind.ExitOk;
            rt._ctrlVal = v;
            return 0;
        }
        public static void CheckDepth(Rt rt, int depth, int spanId)
        {
            if (depth > rt._maxDepth) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "stack overflow"));
        }
        public static Val CallSyncBridge(Rt rt, string fnName, Val[] args, int spanId, int depth)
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
        public static Val ConstGetSync(Rt rt, string name, int spanId)
        {
            Val cached;
            if (rt._constCache.TryGetValue(name, out cached)) return cached;
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "missing constant " + name));
        }
        public static long UnboxI64(Val v) { return v.I; }
        public static double UnboxF64(Val v) { return v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F; }
        public static bool UnboxBool(Val v) { return v.B; }
        public static int UnboxRune(Val v) { return v.TagInt; }
        public static Val BoxI64(long v) { return Val.MakeInt(v); }
        public static Val BoxF64(double v) { return ScalarOps.FloatFromBits(BitConverter.DoubleToInt64Bits(v)); }
        public static Val BoxBool(bool v) { return Val.MakeBool(v); }
        public static Val BoxRune(int v) { return Val.MakeRune(v); }
        public static Val UnitVal() { return Val.Unit; }
        public static Val StringVal(string s) { return Val.MakeString(s); }
        public static Val BytesHexVal(string hex) { return Val.MakeBytes(BytesFromHex(hex)); }

        public static long AddI64(Rt rt, long a, long b, int spanId)
        {
            long r = unchecked(a + b);
            if (((a ^ r) & (b ^ r)) < 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
            return r;
        }
        public static long SubI64(Rt rt, long a, long b, int spanId)
        {
            long r = unchecked(a - b);
            if (((a ^ b) & (a ^ r)) < 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
            return r;
        }
        public static long MulI64(Rt rt, long a, long b, int spanId)
        {
            long r;
            if (!ScalarOps.CheckedMul(a, b, out r)) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
            return r;
        }
        public static long DivI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "division by zero"));
            if (a == long.MinValue && b == -1L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
            return a / b;
        }
        public static long RemI64(Rt rt, long a, long b, int spanId)
        {
            if (b == 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "division by zero"));
            if (a == long.MinValue && b == -1L) return 0L;
            return a % b;
        }
        public static long NegI64(Rt rt, long a, int spanId)
        {
            if (a == long.MinValue) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
            return -a;
        }
        public static long ShlI64(Rt rt, long a, long b, int spanId)
        {
            if ((b & ~63L) != 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "shift count out of range"));
            return a << (int)b;
        }
        public static long ShrI64(Rt rt, long a, long b, int spanId)
        {
            if ((b & ~63L) != 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "shift count out of range"));
            return a >> (int)b;
        }
        public static long UshrI64(Rt rt, long a, long b, int spanId)
        {
            if ((b & ~63L) != 0L) throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "shift count out of range"));
            return unchecked((long)(((ulong)a) >> (int)b));
        }
        public static long F64ToInt(Rt rt, double f, int spanId)
        {
            double limit = 9223372036854775808.0;
            if (double.IsNaN(f) || f < -limit || f >= limit)
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "float to int out of range"));
            return (long)f;
        }
        public static long F64ToBits(double f) { return BitConverter.DoubleToInt64Bits(f); }
        public static double F64FromBits(long bits) { return BitConverter.Int64BitsToDouble(bits); }

        public static long ColLenI64(Val recv)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.List) return (long)c.ListLen();
            if (c.Kind == ValKind.Bytes || c.Kind == ValKind.Slice) return (long)c.Raw.Length;
            return ColOps.LengthOf(c);
        }
        public static long BytesGetI64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            byte[] raw = c.Raw;
            if (idx < 0L || idx >= (long)raw.Length)
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
            return (long)raw[(int)idx];
        }
        public static long ListGetI64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.List)
            {
                if (c.PrimListKind == 1)
                {
                    if (idx < 0L || idx >= (long)c.TagInt)
                        throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                    return c.I64Arr[(int)idx];
                }
                if (idx < 0L || idx >= (long)c.ListLen())
                    throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                return c.ListGetI64((int)idx);
            }
            return BytesGetI64(rt, c, idx, spanId);
        }
        public static double ListGetF64(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            if (c.PrimListKind == 2)
            {
                if (idx < 0L || idx >= (long)c.TagInt)
                    throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                return c.F64Arr[(int)idx];
            }
            if (idx < 0L || idx >= (long)c.ListLen())
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
            return c.ListGetF64((int)idx);
        }
        public static Val ListGetVal(Rt rt, Val recv, long idx, int spanId)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.List)
            {
                if (idx < 0L || idx >= (long)c.ListLen())
                    throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                return c.ListGetVal((int)idx);
            }
            return Val.MakeInt(BytesGetI64(rt, c, idx, spanId));
        }
        public static void MutListSetI64(Rt rt, Val recv, long idx, long val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PrimListKind == 1)
            {
                if (idx < 0L || idx >= (long)c.TagInt)
                    throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                c.I64Arr[(int)idx] = val;
                m.Version++;
                return;
            }
            if (idx < 0L || idx >= (long)c.ListLen())
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
            c.ListSetI64((int)idx, val);
            m.Version++;
        }
        public static void MutListSetF64(Rt rt, Val recv, long idx, double val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (c.PrimListKind == 2)
            {
                if (idx < 0L || idx >= (long)c.TagInt)
                    throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
                c.F64Arr[(int)idx] = val;
                m.Version++;
                return;
            }
            if (idx < 0L || idx >= (long)c.ListLen())
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
            c.ListSetF64((int)idx, val);
            m.Version++;
        }
        public static void MutListSetVal(Rt rt, Val recv, long idx, Val val, int spanId)
        {
            MutCol m = (MutCol)recv.Obj;
            Val c = m.Content;
            if (idx < 0L || idx >= (long)c.ListLen())
                throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
            c.ListSetVal((int)idx, val);
            m.Version++;
        }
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
        public static Val MutListPopVal(Val recv)
        {
            MutCol m = (MutCol)recv.Obj;
            Val last = m.Content.ListPopVal();
            if (last == null) return Val.NoneVal;
            m.Version++;
            return Val.Some(last);
        }
        public static Val ListMakeI64(long[] vals)
        {
            long[] cp = new long[vals.Length];
            Array.Copy(vals, 0, cp, 0, vals.Length);
            return new Val { Kind = ValKind.List, PrimListKind = 1, I64Arr = cp, TagInt = vals.Length };
        }
        public static Val ListMakeF64(double[] vals)
        {
            double[] cp = new double[vals.Length];
            Array.Copy(vals, 0, cp, 0, vals.Length);
            return new Val { Kind = ValKind.List, PrimListKind = 2, F64Arr = cp, TagInt = vals.Length };
        }
        public static Val ListMakeFast(Val[] vals) { return Val.MakeList(new List<Val>(vals)); }
        public static Val CollectionNewFast(int kind)
        {
            switch (kind)
            {
                case 0: return Val.MakeBytes(new byte[0]);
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
        public static Val FieldGetIdx(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record) return c.Arr[idx];
            return c.GetClassField(idx);
        }
        public static long FieldGetIdxI64(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record) return c.Arr[idx].I;
            return c.GetClassFieldI64(idx);
        }
        public static double FieldGetIdxF64(Val recv, int idx)
        {
            Val c = ColOps.Contents(recv);
            if (c.Kind == ValKind.Record)
            {
                Val v = c.Arr[idx];
                return v.Kind == ValKind.NaN ? BitConverter.Int64BitsToDouble(v.I) : v.F;
            }
            return c.GetClassFieldF64(idx);
        }
        public static void FieldSetIdx(Val recv, int idx, Val val) { ColOps.Contents(recv).SetClassFieldObj(idx, val); }
        public static void FieldSetIdxI64(Val recv, int idx, long val) { ColOps.Contents(recv).SetClassFieldI64(idx, val); }
        public static void FieldSetIdxF64(Val recv, int idx, double val) { ColOps.Contents(recv).SetClassFieldF64(idx, val); }
        public static bool TagIsBool(Val v, string tag) { return v.S2 == tag; }
        public static Val PayloadFast(Val v, int idx) { return v.Arr[idx]; }
        public static Val TupleMakeFast(Val[] args) { return Val.MakeTuple(args); }
        public static Val TupleGetFast(Val v, int idx) { return v.Arr[idx]; }
        public static Val VariantFast(string owner, string tag, Val[] args) { return Val.MakeVariant(owner, tag, args); }
        public static Val ConstructFast(Rt rt, string name, Val[] args)
        {
            SchemaInfo sc = rt._schemas[name];
            string[] names = sc.Fields.ToArray();
            return sc.Kind == 1 ? Val.MakeClass(name, names, args) : Val.MakeRecord(name, names, args);
        }
        public static Val CopyRecordFast(string[] keys, Val[] args)
        {
            Val orig = args[0];
            Val[] next = (Val[])orig.Arr.Clone();
            for (int k = 0; k < keys.Length; k++)
                for (int i = 0; i < orig.Names.Length; i++)
                    if (orig.Names[i] == keys[k]) { next[i] = args[k + 1]; break; }
            return Val.MakeRecord(orig.S, orig.Names, next);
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
        public static Val SliceOpBoxed(Rt rt, int spanId, string op, Val[] args)
        {
            if (op == "write_int" || op == "write_bytes")
            {
                Box<long> hs = (Box<long>)args[0].Obj;
                hs.Value = op == "write_int" ? KeyOps.WriteInt(hs.Value, args[1].I) : KeyOps.WriteView(hs.Value, args[1].Raw);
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
            Frame dummy = new Frame(new FuncInfo { Name = "<fast>", EntryBlock = 0, MaxSlot = 0 }, depth, Continuation.Store, rt.SpanAt(spanId));
            Val r = ColOps.Member(rt, dummy, rt.SpanAt(spanId), op, args, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static Val BuilderNewBoxed(string tyCode, Val[] args) { return ColOps.CreateBuilder(tyCode, args); }
        public static Val BuilderFreezeBoxed(Val recv) { return ColOps.Freeze(recv); }
        public static Val SliceBorrowBoxed(Rt rt, int spanId, Val recv, Val rng)
        {
            Failure err;
            byte[] view = ColOps.AsView(recv);
            byte[] sl = ColOps.SliceBytes(rt.SpanAt(spanId), view, rng.I, rng.Hi, rng.B, out err);
            if (err != null) throw new GuestPanicException(err);
            return Val.MakeSlice(sl);
        }
        public static Val CellNewBoxed(Val init) { return Val.MakeCell(init); }
        public static Val CellGetBoxed(Val cell) { return ((Box<Val>)cell.Obj).Value; }
        public static Val CellSetBoxed(Val cell, Val v) { ((Box<Val>)cell.Obj).Value = v; return Val.Unit; }
        public static Val ClosureMakeBoxed(string name, Val[] caps) { return Val.MakeClosure(name, caps); }
        public static Val EvidenceMakeBoxed(string name, Val[] deps) { return Val.MakeEvidence(name, deps); }
        public static bool RefEqBool(Val a, Val b)
        {
            return object.ReferenceEquals(a.Obj, b.Obj) && (a.Kind == ValKind.Mutable || (a.Kind == ValKind.Class && object.ReferenceEquals(a.Arr, b.Arr)));
        }
        public static bool EqSync(Rt rt, int depth, int spanId, Val a, Val b)
        {
            Failure err;
            Frame dummy = new Frame(new FuncInfo { Name = "<fast>", EntryBlock = 0, MaxSlot = 0 }, depth, Continuation.Store, rt.SpanAt(spanId));
            bool r = KeyOps.Compare(rt, dummy, false, a, b, out err);
            if (err != null) throw new GuestPanicException(err);
            return r;
        }
        public static void PanicMsg(Rt rt, int spanId, Val msg)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), msg.S));
        }

        internal Val ApplyPure(Frame caller, string fnName, Val[] args, out Failure err)
        {
            Stack<Frame> stack = new Stack<Frame>();
            CtrlKind savedCtrl = _ctrl; Val savedVal = _ctrlVal; Failure savedErr = _ctrlErr;
            _ctrl = CtrlKind.Invoke;
            _ctrlFn = fnName;
            _ctrlArgs = args;
            _ctrlAt = caller.At;
            _ctrlDepth = caller.Depth + 1;
            _ctrlAfter = Continuation.Store;
            bool ok; Val v;
            bool done = Drive(stack, out ok, out v, out err);
            _ctrl = savedCtrl; _ctrlVal = savedVal; _ctrlErr = savedErr;
            if (!done) throw new InvalidOperationException("suspended pure callback");
            return ok ? v : null;
        }

        private Failure EvalConsts()
        {
            for (int i = 0; i < _constOrder.Count; i++)
            {
                string name = _constOrder[i];
                if (_constCache.ContainsKey(name)) continue;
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
            }
            return null;
        }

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
                    if (!_sched.Fibers.TryGetValue(item.Id, out next) || item.Gen != next.Generation) continue;
                    if (next.Status == FiberStatus.Finished) continue;
                    FiberStatus st = next.Status;
                    _sched.Current = item.Id;
                    next.Status = FiberStatus.Running;
                    curStack = next.Stack;
                    if (st == FiberStatus.Fresh)
                    {
                        _ctrl = CtrlKind.Invoke; _ctrlFn = next.FreshCb.S; _ctrlArgs = next.FreshCb.Arr; _ctrlAt = next.FreshAt; _ctrlDepth = 1; _ctrlAfter = Continuation.Store;
                        break;
                    }
                    if (st == FiberStatus.Woken)
                    {
                        _ctrl = CtrlKind.AcceptOk; _ctrlVal = next.WokenVal;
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
            bool ok = rt.Execute(args ?? new string[0], out resVal, out resErr, out fatalMsg);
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
                    if (resVal.S2 == "Ok") return 0;
                    Console.Error.WriteLine(resVal.Arr[0].S);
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
