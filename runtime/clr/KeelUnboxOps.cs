// Keel CLR Managed Runtime Shim - Float Formatting, ScalarOps, SIMD & Guard Types (ABI v1)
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

    public sealed partial class Rt
    {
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
    }
}
