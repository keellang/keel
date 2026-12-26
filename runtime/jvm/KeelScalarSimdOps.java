import java.util.Arrays;

/** Scalar integer/IEEE-754 operations, checked/wrapping/saturating arithmetic, and scalarized 2-lane SIMD. */
final class KeelScalarSimdOps {
    private KeelScalarSimdOps() {}

    static long checkedAdd(int spanId, String msg, long a, long b) {
        long r = a + b;
        if (((a ^ r) & (b ^ r)) < 0L) KeelRt.panicAt(spanId, msg);
        return r;
    }
    static long checkedSub(int spanId, String msg, long a, long b) {
        long r = a - b;
        if (((a ^ b) & (a ^ r)) < 0L) KeelRt.panicAt(spanId, msg);
        return r;
    }
    static long checkedMul(int spanId, String msg, long a, long b) {
        long r = a * b;
        long ax = Math.abs(a);
        long ay = Math.abs(b);
        if (((ax | ay) >>> 31) != 0L) {
            if ((b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L)) KeelRt.panicAt(spanId, msg);
        }
        return r;
    }
    static boolean mulOverflows(long a, long b) {
        long r = a * b;
        long ax = Math.abs(a);
        long ay = Math.abs(b);
        if (((ax | ay) >>> 31) != 0L) {
            return (b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L);
        }
        return false;
    }
    static boolean isNanBits(long b) {
        return (b & KeelRt.EXP_MASK) == KeelRt.EXP_MASK && (b & KeelRt.FRAC_MASK) != 0L;
    }
    static KeelRt.KFloat f64Op(String op, long ab, long bb) {
        boolean an = isNanBits(ab);
        boolean bn = isNanBits(bb);
        if (an) return new KeelRt.KFloat(ab | KeelRt.QUIET_BIT);
        if (bn) return new KeelRt.KFloat(bb | KeelRt.QUIET_BIT);
        double a = Double.longBitsToDouble(ab);
        double b = Double.longBitsToDouble(bb);
        double r;
        if ("+".equals(op)) r = a + b;
        else if ("-".equals(op)) r = a - b;
        else if ("*".equals(op)) r = a * b;
        else r = a / b;
        return new KeelRt.KFloat(Double.doubleToRawLongBits(r));
    }
    static boolean f64Cmp(String op, long ab, long bb) {
        if (isNanBits(ab) || isNanBits(bb)) return false;
        double a = Double.longBitsToDouble(ab);
        double b = Double.longBitsToDouble(bb);
        if ("<".equals(op)) return a < b;
        if ("<=".equals(op)) return a <= b;
        if (">".equals(op)) return a > b;
        return a >= b;
    }
    public static Object unary(int spanId, String op, Object a) {
        if ("!".equals(op)) return Boolean.valueOf(!((Boolean) a).booleanValue());
        if ("~".equals(op)) return Long.valueOf(~((Long) a).longValue());
        if ("-".equals(op)) {
            if (a instanceof Long) {
                long n = ((Long) a).longValue();
                if (n == Long.MIN_VALUE) KeelRt.panicAt(spanId, "integer overflow");
                return Long.valueOf(-n);
            }
            return new KeelRt.KFloat(((KeelRt.KFloat) a).bits ^ KeelRt.NEG_ZERO_BITS);
        }
        throw new IllegalStateException("unary: " + op);
    }
    public static Object binary(int spanId, String op, Object a, Object b) {
        if (a instanceof Long) {
            return binaryLong(spanId, op, ((Long) a).longValue(), ((Long) b).longValue());
        }
        if (a instanceof Boolean) {
            boolean x = ((Boolean) a).booleanValue();
            boolean y = ((Boolean) b).booleanValue();
            return Boolean.valueOf("&&".equals(op) ? (x && y) : (x || y));
        }
        return binaryOther(spanId, op, a, b);
    }
    static Object binaryLong(int spanId, String op, long x, long y) {
        if (op == null) return binaryLongSlow(spanId, op, x, y);
        int len = op.length();
        if (len == 1) {
            switch (op.charAt(0)) {
                case '<': return Boolean.valueOf(x < y);
                case '>': return Boolean.valueOf(x > y);
                case '+': return Long.valueOf(checkedAdd(spanId, "integer overflow", x, y));
                case '-': return Long.valueOf(checkedSub(spanId, "integer overflow", x, y));
                case '^': return Long.valueOf(x ^ y);
                case '&': return Long.valueOf(x & y);
                case '|': return Long.valueOf(x | y);
                case '*': return Long.valueOf(checkedMul(spanId, "integer overflow", x, y));
                default: return binaryLongSlow(spanId, op, x, y);
            }
        }
        if (len == 2 && op.charAt(1) == '=') {
            char c0 = op.charAt(0);
            if (c0 == '<') return Boolean.valueOf(x <= y);
            if (c0 == '>') return Boolean.valueOf(x >= y);
        }
        return binaryLongSlow(spanId, op, x, y);
    }
    static Object binaryLongSlow(int spanId, String op, long x, long y) {
        if ("/".equals(op)) {
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            if (x == Long.MIN_VALUE && y == -1L) KeelRt.panicAt(spanId, "integer overflow");
            return Long.valueOf(x / y);
        }
        if ("%".equals(op)) {
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            return Long.valueOf(x % y);
        }
        if ("<<".equals(op)) {
            if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
            return Long.valueOf(x << y);
        }
        if (">>".equals(op)) {
            if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
            return Long.valueOf(x >> y);
        }
        if (">>>".equals(op)) {
            if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
            return Long.valueOf(x >>> y);
        }
        if ("..".equals(op)) return new KeelRt.KRange(x, y, true);
        if ("..<".equals(op)) return new KeelRt.KRange(x, y, false);
        throw new IllegalStateException("int binary: " + op);
    }
    static Object binaryOther(int spanId, String op, Object a, Object b) {
        if (a instanceof KeelRt.KFloat) {
            long ab = ((KeelRt.KFloat) a).bits;
            long bb = ((KeelRt.KFloat) b).bits;
            if ("+".equals(op) || "-".equals(op) || "*".equals(op) || "/".equals(op)) {
                return f64Op(op, ab, bb);
            }
            return Boolean.valueOf(f64Cmp(op, ab, bb));
        }
        int cmp;
        if (a instanceof KeelRt.KRune) cmp = Integer.compare(((KeelRt.KRune) a).code, ((KeelRt.KRune) b).code);
        else cmp = KeelColOps.compareStrings((String) a, (String) b);
        if ("<".equals(op)) return Boolean.valueOf(cmp < 0);
        if ("<=".equals(op)) return Boolean.valueOf(cmp <= 0);
        if (">".equals(op)) return Boolean.valueOf(cmp > 0);
        return Boolean.valueOf(cmp >= 0);
    }
    public static Object binAdd(int spanId, Object a, Object b) {
        if (a instanceof Long) return Long.valueOf(checkedAdd(spanId, "integer overflow", ((Long) a).longValue(), ((Long) b).longValue()));
        return binaryOther(spanId, "+", a, b);
    }
    public static Object binSub(int spanId, Object a, Object b) {
        if (a instanceof Long) return Long.valueOf(checkedSub(spanId, "integer overflow", ((Long) a).longValue(), ((Long) b).longValue()));
        return binaryOther(spanId, "-", a, b);
    }
    public static Object binMul(int spanId, Object a, Object b) {
        if (a instanceof Long) return Long.valueOf(checkedMul(spanId, "integer overflow", ((Long) a).longValue(), ((Long) b).longValue()));
        return binaryOther(spanId, "*", a, b);
    }
    public static Object binDiv(int spanId, Object a, Object b) {
        if (a instanceof Long) {
            long x = ((Long) a).longValue(), y = ((Long) b).longValue();
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            if (x == Long.MIN_VALUE && y == -1L) KeelRt.panicAt(spanId, "integer overflow");
            return Long.valueOf(x / y);
        }
        return binaryOther(spanId, "/", a, b);
    }
    public static Object binRem(int spanId, Object a, Object b) {
        long x = ((Long) a).longValue(), y = ((Long) b).longValue();
        if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
        return Long.valueOf(x % y);
    }
    public static Object binBitAnd(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() & ((Long) b).longValue());
    }
    public static Object binBitOr(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() | ((Long) b).longValue());
    }
    public static Object binBitXor(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() ^ ((Long) b).longValue());
    }
    public static Object binShl(int spanId, Object a, Object b) {
        long x = ((Long) a).longValue(), y = ((Long) b).longValue();
        if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
        return Long.valueOf(x << y);
    }
    public static Object binShr(int spanId, Object a, Object b) {
        long x = ((Long) a).longValue(), y = ((Long) b).longValue();
        if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
        return Long.valueOf(x >> y);
    }
    public static Object binUshr(int spanId, Object a, Object b) {
        long x = ((Long) a).longValue(), y = ((Long) b).longValue();
        if (y < 0L || y >= 64L) KeelRt.panicAt(spanId, "shift count out of range");
        return Long.valueOf(x >>> y);
    }
    public static Object binLt(int spanId, Object a, Object b) {
        if (a instanceof Long) return Boolean.valueOf(((Long) a).longValue() < ((Long) b).longValue());
        return binaryOther(spanId, "<", a, b);
    }
    public static Object binLe(int spanId, Object a, Object b) {
        if (a instanceof Long) return Boolean.valueOf(((Long) a).longValue() <= ((Long) b).longValue());
        return binaryOther(spanId, "<=", a, b);
    }
    public static Object binGt(int spanId, Object a, Object b) {
        if (a instanceof Long) return Boolean.valueOf(((Long) a).longValue() > ((Long) b).longValue());
        return binaryOther(spanId, ">", a, b);
    }
    public static Object binGe(int spanId, Object a, Object b) {
        if (a instanceof Long) return Boolean.valueOf(((Long) a).longValue() >= ((Long) b).longValue());
        return binaryOther(spanId, ">=", a, b);
    }
    public static Object binAnd(Object a, Object b) {
        return Boolean.valueOf(((Boolean) a).booleanValue() && ((Boolean) b).booleanValue());
    }
    public static Object binOr(Object a, Object b) {
        return Boolean.valueOf(((Boolean) a).booleanValue() || ((Boolean) b).booleanValue());
    }
    public static Object intWrapAdd(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() + ((Long) b).longValue());
    }
    public static Object intWrapSub(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() - ((Long) b).longValue());
    }
    public static Object intWrapMul(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() * ((Long) b).longValue());
    }
    public static Object intWrapShl(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() << (int) (((Long) b).longValue() & 63L));
    }
    public static Object intWrapShr(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() >> (int) (((Long) b).longValue() & 63L));
    }
    public static Object intWrapUshr(Object a, Object b) {
        return Long.valueOf(((Long) a).longValue() >>> (int) (((Long) b).longValue() & 63L));
    }
    public static Object intToFloat(Object a) {
        return new KeelRt.KFloat(Double.doubleToRawLongBits((double) ((Long) a).longValue()));
    }
    public static Object intOp(int spanId, String op, Object[] args) {
        if (args.length != 1) {
            long x = ((Long) args[0]).longValue();
            long y = ((Long) args[1]).longValue();
            if ("wrapping_add".equals(op)) return Long.valueOf(x + y);
            if ("wrapping_sub".equals(op)) return Long.valueOf(x - y);
            if ("wrapping_mul".equals(op)) return Long.valueOf(x * y);
            return intOp2Slow(spanId, op, x, y);
        }
        return intOp1Slow(spanId, op, args);
    }
    static Object intOp1Slow(int spanId, String op, Object[] args) {
        Object a = args[0];
        if ("to_string".equals(op)) return KeelValOps.scalarString(a);
        if ("to_bits".equals(op)) return Long.valueOf(((KeelRt.KFloat) a).bits);
        if ("to_int".equals(op)) {
            long bits = ((KeelRt.KFloat) a).bits;
            if (isNanBits(bits)) KeelRt.panicAt(spanId, "float to int out of range");
            double f = Double.longBitsToDouble(bits);
            double limit = 9223372036854775808.0;
            if (f != f || f < -limit || f >= limit) KeelRt.panicAt(spanId, "float to int out of range");
            return Long.valueOf((long) f);
        }
        long x = ((Long) a).longValue();
        if ("to_float".equals(op)) return new KeelRt.KFloat(Double.doubleToRawLongBits((double) x));
        if ("checked_neg".equals(op)) return x == Long.MIN_VALUE ? KeelRt.none() : KeelRt.some(Long.valueOf(-x));
        if ("wrapping_neg".equals(op)) return Long.valueOf(-x);
        if ("saturating_neg".equals(op)) return Long.valueOf(x == Long.MIN_VALUE ? Long.MAX_VALUE : -x);
        throw new IllegalStateException("intOp1: " + op);
    }
    static Object intOp2Slow(int spanId, String op, long x, long y) {
        if ("checked_add".equals(op)) {
            long r = x + y;
            return ((x ^ r) & (y ^ r)) < 0L ? KeelRt.none() : KeelRt.some(Long.valueOf(r));
        }
        if ("checked_sub".equals(op)) {
            long r = x - y;
            return ((x ^ y) & (x ^ r)) < 0L ? KeelRt.none() : KeelRt.some(Long.valueOf(r));
        }
        if ("checked_mul".equals(op)) {
            return mulOverflows(x, y) ? KeelRt.none() : KeelRt.some(Long.valueOf(x * y));
        }
        if ("checked_div".equals(op)) {
            return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? KeelRt.none() : KeelRt.some(Long.valueOf(x / y));
        }
        if ("checked_rem".equals(op)) {
            return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? KeelRt.none() : KeelRt.some(Long.valueOf(x % y));
        }
        if ("checked_shl".equals(op)) return (y < 0L || y >= 64L) ? KeelRt.none() : KeelRt.some(Long.valueOf(x << y));
        if ("checked_shr".equals(op)) return (y < 0L || y >= 64L) ? KeelRt.none() : KeelRt.some(Long.valueOf(x >> y));
        if ("checked_ushr".equals(op)) return (y < 0L || y >= 64L) ? KeelRt.none() : KeelRt.some(Long.valueOf(x >>> y));
        if ("wrapping_div".equals(op)) {
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            return Long.valueOf(x / y);
        }
        if ("wrapping_rem".equals(op)) {
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            return Long.valueOf(x % y);
        }
        if ("wrapping_shl".equals(op)) return Long.valueOf(x << (int) (y & 63L));
        if ("wrapping_shr".equals(op)) return Long.valueOf(x >> (int) (y & 63L));
        if ("wrapping_ushr".equals(op)) return Long.valueOf(x >>> (int) (y & 63L));
        if ("saturating_add".equals(op)) {
            long r = x + y;
            if (((x ^ r) & (y ^ r)) < 0L) return Long.valueOf(x < 0L ? Long.MIN_VALUE : Long.MAX_VALUE);
            return Long.valueOf(r);
        }
        if ("saturating_sub".equals(op)) {
            long r = x - y;
            if (((x ^ y) & (x ^ r)) < 0L) return Long.valueOf(x < 0L ? Long.MIN_VALUE : Long.MAX_VALUE);
            return Long.valueOf(r);
        }
        if ("saturating_mul".equals(op)) {
            if (mulOverflows(x, y)) return Long.valueOf(((x ^ y) < 0L) ? Long.MIN_VALUE : Long.MAX_VALUE);
            return Long.valueOf(x * y);
        }
        if ("saturating_div".equals(op)) {
            if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
            if (x == Long.MIN_VALUE && y == -1L) return Long.valueOf(Long.MAX_VALUE);
            return Long.valueOf(x / y);
        }
        throw new IllegalStateException("intOp2: " + op);
    }
    static int u8Get(long lo, long hi, int idx) {
        int i = idx & 15;
        long w = i < 8 ? lo : hi;
        return (int) ((w >>> ((i & 7) * 8)) & 0xffL);
    }
    static long[] u8Set(long lo, long hi, int idx, long val) {
        int i = idx & 15;
        int sh = (i & 7) * 8;
        long mask = ~(0xffL << sh);
        long put = (val & 0xffL) << sh;
        return i < 8 ? new long[] { (lo & mask) | put, hi } : new long[] { lo, (hi & mask) | put };
    }
    static int i32Get(long lo, long hi, int idx) {
        int i = idx & 3;
        long w = i < 2 ? lo : hi;
        return (int) ((w >>> ((i & 1) * 32)) & 0xffffffffL);
    }
    static long[] i32Set(long lo, long hi, int idx, long val) {
        int i = idx & 3;
        int sh = (i & 1) * 32;
        long mask = ~(0xffffffffL << sh);
        long put = (val & 0xffffffffL) << sh;
        return i < 2 ? new long[] { (lo & mask) | put, hi } : new long[] { lo, (hi & mask) | put };
    }
    static long i64Get(long lo, long hi, int idx) { return (idx & 1) == 0 ? lo : hi; }
    static long[] i64Set(long lo, long hi, int idx, long val) {
        return (idx & 1) == 0 ? new long[] { val, hi } : new long[] { lo, val };
    }
    static long satU8(long x) { return x < 0L ? 0L : (x > 255L ? 255L : x); }
    static long satI32(long x) {
        return x < -2147483648L ? -2147483648L : (x > 2147483647L ? 2147483647L : x);
    }
    static long f64MinBits(long a, long b) {
        if (isNanBits(a) || isNanBits(b)) return KeelRt.QNAN_BITS;
        if ((a & KeelRt.SIGN_MASK) == 0L && (b & KeelRt.SIGN_MASK) == 0L) return (a < 0L || b < 0L) ? KeelRt.NEG_ZERO_BITS : 0L;
        return f64Cmp("<", a, b) ? a : b;
    }
    static long f64MaxBits(long a, long b) {
        if (isNanBits(a) || isNanBits(b)) return KeelRt.QNAN_BITS;
        if ((a & KeelRt.SIGN_MASK) == 0L && (b & KeelRt.SIGN_MASK) == 0L) return (a >= 0L || b >= 0L) ? 0L : KeelRt.NEG_ZERO_BITS;
        return f64Cmp(">", a, b) ? a : b;
    }
    static long sqrtF64Bits(long bits) {
        if ((bits & KeelRt.EXP_MASK) == KeelRt.EXP_MASK) {
            if ((bits & KeelRt.FRAC_MASK) != 0L || bits < 0L) return KeelRt.QNAN_BITS;
            return bits;
        }
        if ((bits & KeelRt.SIGN_MASK) == 0L) return bits;
        if (bits < 0L) return KeelRt.QNAN_BITS;
        double d = Math.sqrt(Double.longBitsToDouble(bits));
        return Double.doubleToRawLongBits(d);
    }
    public static Object simdOp(int spanId, String op, Object[] args) {
        int dot = op.indexOf('.');
        String prefix = op.substring(0, dot);
        String method = op.substring(dot + 1);
        int kind = "u8x16".equals(prefix) ? 0 : ("i32x4".equals(prefix) ? 1 : ("i64x2".equals(prefix) ? 2 : 3));
        if ("load_bytes".equals(method) || "load_slice".equals(method)) {
            KeelRt.KBytes bs = KeelColOps.asView(args[0]);
            long off = ((Long) args[1]).longValue();
            if (off < 0L || off > (long) bs.len || ((long) bs.len - off) < 16L) KeelRt.panicAt(spanId, "index out of bounds");
            int base = bs.start + (int) off;
            return new KeelRt.KSimd(kind, (long) KeelRt.LE_LONG.get(bs.data, base), (long) KeelRt.LE_LONG.get(bs.data, base + 8));
        }
        if ("from_bits".equals(method)) {
            KeelRt.KSimd s = (KeelRt.KSimd) args[0];
            return new KeelRt.KSimd(3, s.lo, s.hi);
        }
        if ("splat".equals(method)) {
            if (kind == 0) {
                long b = ((Long) args[0]).longValue() & 0xffL;
                long w = 0L;
                for (int i = 0; i < 8; i++) w |= b << (i * 8);
                return new KeelRt.KSimd(0, w, w);
            }
            if (kind == 1) {
                long x = ((Long) args[0]).longValue() & 0xffffffffL;
                long w = x | (x << 32);
                return new KeelRt.KSimd(1, w, w);
            }
            if (kind == 2) {
                long x = ((Long) args[0]).longValue();
                return new KeelRt.KSimd(2, x, x);
            }
            long b = ((KeelRt.KFloat) args[0]).bits;
            return new KeelRt.KSimd(3, b, b);
        }
        if ("from_lanes".equals(method)) {
            if (kind == 0) {
                long lo = 0L, hi = 0L;
                for (int i = 0; i < 8; i++) {
                    lo |= (((Long) args[i]).longValue() & 0xffL) << (i * 8);
                    hi |= (((Long) args[8 + i]).longValue() & 0xffL) << (i * 8);
                }
                return new KeelRt.KSimd(0, lo, hi);
            }
            if (kind == 1) {
                long lo = (((Long) args[0]).longValue() & 0xffffffffL) | ((((Long) args[1]).longValue() & 0xffffffffL) << 32);
                long hi = (((Long) args[2]).longValue() & 0xffffffffL) | ((((Long) args[3]).longValue() & 0xffffffffL) << 32);
                return new KeelRt.KSimd(1, lo, hi);
            }
            if (kind == 2) return new KeelRt.KSimd(2, ((Long) args[0]).longValue(), ((Long) args[1]).longValue());
            return new KeelRt.KSimd(3, ((KeelRt.KFloat) args[0]).bits, ((KeelRt.KFloat) args[1]).bits);
        }
        KeelRt.KSimd s = (KeelRt.KSimd) args[0];
        long lo = s.lo, hi = s.hi;
        if ("to_bytes".equals(method)) {
            byte[] out = new byte[16];
            for (int i = 0; i < 8; i++) {
                out[i] = (byte) ((lo >>> (i * 8)) & 0xffL);
                out[8 + i] = (byte) ((hi >>> (i * 8)) & 0xffL);
            }
            return new KeelRt.KBytes(out, 0, 16);
        }
        if ("to_u8x16".equals(method)) return new KeelRt.KSimd(0, lo, hi);
        if ("to_i32x4".equals(method)) return new KeelRt.KSimd(1, lo, hi);
        if ("to_i64x2".equals(method) || "to_bits".equals(method)) return new KeelRt.KSimd(2, lo, hi);
        if ("to_f64x2".equals(method)) return new KeelRt.KSimd(3, lo, hi);
        if ("not".equals(method)) return new KeelRt.KSimd(kind, ~lo, ~hi);
        if ("and".equals(method)) { KeelRt.KSimd r = (KeelRt.KSimd) args[1]; return new KeelRt.KSimd(kind, lo & r.lo, hi & r.hi); }
        if ("or".equals(method)) { KeelRt.KSimd r = (KeelRt.KSimd) args[1]; return new KeelRt.KSimd(kind, lo | r.lo, hi | r.hi); }
        if ("xor".equals(method)) { KeelRt.KSimd r = (KeelRt.KSimd) args[1]; return new KeelRt.KSimd(kind, lo ^ r.lo, hi ^ r.hi); }
        if ("bitselect".equals(method)) {
            KeelRt.KSimd a = (KeelRt.KSimd) args[1]; KeelRt.KSimd b = (KeelRt.KSimd) args[2];
            return new KeelRt.KSimd(kind, (lo & a.lo) | ((~lo) & b.lo), (hi & a.hi) | ((~hi) & b.hi));
        }
        if ("extract".equals(method)) {
            int idx = (int) ((Long) args[1]).longValue();
            if (kind == 0) return Long.valueOf((long) u8Get(lo, hi, idx));
            if (kind == 1) return Long.valueOf((long) i32Get(lo, hi, idx));
            if (kind == 2) return Long.valueOf(i64Get(lo, hi, idx));
            return new KeelRt.KFloat(i64Get(lo, hi, idx));
        }
        if ("replace".equals(method)) {
            int idx = (int) ((Long) args[1]).longValue();
            long[] p;
            if (kind == 0) p = u8Set(lo, hi, idx, ((Long) args[2]).longValue());
            else if (kind == 1) p = i32Set(lo, hi, idx, ((Long) args[2]).longValue());
            else if (kind == 2) p = i64Set(lo, hi, idx, ((Long) args[2]).longValue());
            else p = i64Set(lo, hi, idx, ((KeelRt.KFloat) args[2]).bits);
            return new KeelRt.KSimd(kind, p[0], p[1]);
        }
        if (kind == 0) {
            if ("sum_u64".equals(method) || "wrapping_sum".equals(method)) {
                long sum = 0L;
                for (int i = 0; i < 16; i++) sum += (long) u8Get(lo, hi, i);
                return Long.valueOf("wrapping_sum".equals(method) ? (sum & 0xffL) : sum);
            }
            if ("shl".equals(method) || "shr".equals(method)) {
                int sh = (int) (((Long) args[1]).longValue() & 7L);
                long nlo = 0L, nhi = 0L;
                for (int i = 0; i < 16; i++) {
                    int lane = u8Get(lo, hi, i);
                    int r = "shl".equals(method) ? ((lane << sh) & 0xff) : ((lane >>> sh) & 0xff);
                    long[] p = u8Set(nlo, nhi, i, (long) r);
                    nlo = p[0]; nhi = p[1];
                }
                return new KeelRt.KSimd(0, nlo, nhi);
            }
            KeelRt.KSimd rhs = (KeelRt.KSimd) args[1];
            long nlo = 0L, nhi = 0L;
            for (int i = 0; i < 16; i++) {
                long a = (long) u8Get(lo, hi, i), b = (long) u8Get(rhs.lo, rhs.hi, i), r;
                if ("add".equals(method)) r = (a + b) & 0xffL;
                else if ("sub".equals(method)) r = (a - b) & 0xffL;
                else if ("mul".equals(method)) r = (a * b) & 0xffL;
                else if ("sat_add".equals(method)) r = satU8(a + b);
                else if ("sat_sub".equals(method)) r = satU8(a - b);
                else if ("min".equals(method)) r = Math.min(a, b);
                else if ("max".equals(method)) r = Math.max(a, b);
                else if ("eq_mask".equals(method)) r = a == b ? 0xffL : 0L;
                else if ("lt_mask".equals(method)) r = a < b ? 0xffL : 0L;
                else if ("le_mask".equals(method)) r = a <= b ? 0xffL : 0L;
                else if ("gt_mask".equals(method)) r = a > b ? 0xffL : 0L;
                else r = a >= b ? 0xffL : 0L;
                long[] p = u8Set(nlo, nhi, i, r);
                nlo = p[0]; nhi = p[1];
            }
            return new KeelRt.KSimd(0, nlo, nhi);
        }
        if (kind == 1) {
            if ("wrapping_sum".equals(method) || "sum_i64".equals(method)) {
                long sum = 0L;
                for (int i = 0; i < 4; i++) {
                    long lane = (long) i32Get(lo, hi, i);
                    sum = "wrapping_sum".equals(method) ? (long) ((int) (sum + lane)) : (sum + lane);
                }
                return Long.valueOf(sum);
            }
            if ("neg".equals(method)) {
                long nlo = 0L, nhi = 0L;
                for (int i = 0; i < 4; i++) {
                    long[] p = i32Set(nlo, nhi, i, (long) (-i32Get(lo, hi, i)));
                    nlo = p[0]; nhi = p[1];
                }
                return new KeelRt.KSimd(1, nlo, nhi);
            }
            if ("shl".equals(method) || "shr".equals(method) || "ushr".equals(method)) {
                int sh = (int) (((Long) args[1]).longValue() & 31L);
                long nlo = 0L, nhi = 0L;
                for (int i = 0; i < 4; i++) {
                    int lane = i32Get(lo, hi, i);
                    int r = "shl".equals(method) ? (lane << sh) : ("shr".equals(method) ? (lane >> sh) : (lane >>> sh));
                    long[] p = i32Set(nlo, nhi, i, (long) r);
                    nlo = p[0]; nhi = p[1];
                }
                return new KeelRt.KSimd(1, nlo, nhi);
            }
            KeelRt.KSimd rhs = (KeelRt.KSimd) args[1];
            long nlo = 0L, nhi = 0L;
            for (int i = 0; i < 4; i++) {
                long a = (long) i32Get(lo, hi, i), b = (long) i32Get(rhs.lo, rhs.hi, i), r;
                if ("add".equals(method)) r = a + b;
                else if ("sub".equals(method)) r = a - b;
                else if ("mul".equals(method)) r = a * b;
                else if ("sat_add".equals(method)) r = satI32(a + b);
                else if ("sat_sub".equals(method)) r = satI32(a - b);
                else if ("min".equals(method)) r = Math.min(a, b);
                else if ("max".equals(method)) r = Math.max(a, b);
                else if ("eq_mask".equals(method)) r = a == b ? -1L : 0L;
                else if ("lt_mask".equals(method)) r = a < b ? -1L : 0L;
                else if ("le_mask".equals(method)) r = a <= b ? -1L : 0L;
                else if ("gt_mask".equals(method)) r = a > b ? -1L : 0L;
                else r = a >= b ? -1L : 0L;
                long[] p = i32Set(nlo, nhi, i, r);
                nlo = p[0]; nhi = p[1];
            }
            return new KeelRt.KSimd(1, nlo, nhi);
        }
        if (kind == 2) {
            if ("wrapping_sum".equals(method)) return Long.valueOf(lo + hi);
            if ("neg".equals(method)) return new KeelRt.KSimd(2, -lo, -hi);
            if ("shl".equals(method) || "shr".equals(method) || "ushr".equals(method)) {
                int sh = (int) (((Long) args[1]).longValue() & 63L);
                if ("shl".equals(method)) return new KeelRt.KSimd(2, lo << sh, hi << sh);
                if ("shr".equals(method)) return new KeelRt.KSimd(2, lo >> sh, hi >> sh);
                return new KeelRt.KSimd(2, lo >>> sh, hi >>> sh);
            }
            KeelRt.KSimd rhs = (KeelRt.KSimd) args[1];
            return new KeelRt.KSimd(2, i64LaneBin(method, lo, rhs.lo), i64LaneBin(method, hi, rhs.hi));
        }
        // F64x2
        if ("sum".equals(method)) return f64Op("+", lo, hi);
        if ("neg".equals(method)) return new KeelRt.KSimd(3, lo ^ KeelRt.NEG_ZERO_BITS, hi ^ KeelRt.NEG_ZERO_BITS);
        if ("abs".equals(method)) return new KeelRt.KSimd(3, lo & KeelRt.SIGN_MASK, hi & KeelRt.SIGN_MASK);
        if ("sqrt".equals(method)) return new KeelRt.KSimd(3, sqrtF64Bits(lo), sqrtF64Bits(hi));
        KeelRt.KSimd rhs = (KeelRt.KSimd) args[1];
        if (method.endsWith("_mask")) {
            return new KeelRt.KSimd(2, f64Mask(method, lo, rhs.lo), f64Mask(method, hi, rhs.hi));
        }
        return new KeelRt.KSimd(3, f64LaneBin(method, lo, rhs.lo), f64LaneBin(method, hi, rhs.hi));
    }
    static long i64LaneBin(String m, long a, long b) {
        if ("add".equals(m)) return a + b;
        if ("sub".equals(m)) return a - b;
        if ("mul".equals(m)) return a * b;
        if ("eq_mask".equals(m)) return a == b ? -1L : 0L;
        if ("lt_mask".equals(m)) return a < b ? -1L : 0L;
        if ("le_mask".equals(m)) return a <= b ? -1L : 0L;
        if ("gt_mask".equals(m)) return a > b ? -1L : 0L;
        return a >= b ? -1L : 0L;
    }
    static long f64Mask(String m, long a, long b) {
        if ("eq_mask".equals(m)) return KeelValOps.f64EqBits(a, b) ? -1L : 0L;
        String cmp = "lt_mask".equals(m) ? "<" : ("le_mask".equals(m) ? "<=" : ("gt_mask".equals(m) ? ">" : ">="));
        return f64Cmp(cmp, a, b) ? -1L : 0L;
    }
    static long f64LaneBin(String m, long a, long b) {
        if ("min".equals(m)) return f64MinBits(a, b);
        if ("max".equals(m)) return f64MaxBits(a, b);
        String op = "add".equals(m) ? "+" : ("sub".equals(m) ? "-" : ("mul".equals(m) ? "*" : "/"));
        return f64Op(op, a, b).bits;
    }
    public static long addI64(long a, long b, int spanId) {
        long r = a + b;
        if (((a ^ r) & (b ^ r)) < 0L) KeelRt.panicOverflow(spanId);
        return r;
    }
    public static long addPosI64(long a, int k, int spanId) {
        long r = a + (long) k;
        if (((a ^ r) & r) < 0L) KeelRt.panicOverflow(spanId);
        return r;
    }
    public static long subI64(long a, long b, int spanId) {
        long r = a - b;
        if (((a ^ b) & (a ^ r)) < 0L) KeelRt.panicOverflow(spanId);
        return r;
    }
    static void checkMulSlow(long a, long b, long r, int spanId) {
        if ((b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L)) KeelRt.panicOverflow(spanId);
    }
    public static long mulI64(long a, long b, int spanId) {
        long r = a * b;
        if (((a | b) >>> 31) != 0L) checkMulSlow(a, b, r, spanId);
        return r;
    }
    static long divSlow(long a, long b, int spanId) {
        if (b == 0L) KeelRt.panicDivZero(spanId);
        if (a == Long.MIN_VALUE && b == -1L) KeelRt.panicOverflow(spanId);
        return a / b;
    }
    public static long divI64(long a, long b, int spanId) {
        if (b > 0L) {
            return (((a | b) >>> 31) == 0L) ? (long) ((int) a / (int) b) : (a / b);
        }
        return b < -1L ? (a / b) : divSlow(a, b, spanId);
    }
    public static long remI64(long a, long b, int spanId) {
        if (b == 0L) KeelRt.panicDivZero(spanId);
        if (((a | b) >>> 31) == 0L) return (long) ((int) a % (int) b);
        return a % b;
    }
    public static long negI64(long a, int spanId) {
        if (a == Long.MIN_VALUE) KeelRt.panicOverflow(spanId);
        return -a;
    }
    public static long shlI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) KeelRt.panicShiftRange(spanId);
        return a << (int) b;
    }
    public static long shrI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) KeelRt.panicShiftRange(spanId);
        return a >> (int) b;
    }
    public static long ushrI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) KeelRt.panicShiftRange(spanId);
        return a >>> (int) b;
    }
    public static long f64ToInt(double f, int spanId) {
        double limit = 9223372036854775808.0;
        if (f != f || f < -limit || f >= limit) KeelRt.panicFloatToInt(spanId);
        return (long) f;
    }
    public static long f64ToBits(double f) { return Double.doubleToRawLongBits(f); }
    public static double f64FromBits(long bits) { return Double.longBitsToDouble(bits); }
    public static double simdSqrtF64(double d) {
        long bits = Double.doubleToRawLongBits(d);
        if ((bits & KeelRt.EXP_MASK) == KeelRt.EXP_MASK) {
            if ((bits & KeelRt.FRAC_MASK) != 0L || bits < 0L) return Double.longBitsToDouble(KeelRt.QNAN_BITS);
            return d;
        }
        if ((bits & KeelRt.SIGN_MASK) == 0L) return d;
        if (bits < 0L) return Double.longBitsToDouble(KeelRt.QNAN_BITS);
        return Math.sqrt(d);
    }
    public static double simdMinF64(double a, double b) {
        if (a != a || b != b) return Double.longBitsToDouble(KeelRt.QNAN_BITS);
        if (a == 0.0 && b == 0.0) {
            return (Double.doubleToRawLongBits(a) < 0L || Double.doubleToRawLongBits(b) < 0L) ? -0.0 : 0.0;
        }
        return a < b ? a : b;
    }
    public static double simdMaxF64(double a, double b) {
        if (a != a || b != b) return Double.longBitsToDouble(KeelRt.QNAN_BITS);
        if (a == 0.0 && b == 0.0) {
            return (Double.doubleToRawLongBits(a) >= 0L || Double.doubleToRawLongBits(b) >= 0L) ? 0.0 : -0.0;
        }
        return a > b ? a : b;
    }
    public static double simdAbsF64(double a) {
        return Double.longBitsToDouble(Double.doubleToRawLongBits(a) & KeelRt.SIGN_MASK);
    }
    public static long simdSelectI64(long lo, long hi, long idx) {
        return (idx & 1L) == 0L ? lo : hi;
    }
    public static double simdSelectF64(double lo, double hi, long idx) {
        return (idx & 1L) == 0L ? lo : hi;
    }
    public static long simdLoadLoI64(Object recv, long off, int spanId) {
        KeelRt.KBytes bs = KeelColOps.asView(recv);
        if (off < 0L || off > (long) bs.len || ((long) bs.len - off) < 16L) KeelRt.panicOob(spanId);
        return (long) KeelRt.LE_LONG.get(bs.data, bs.start + (int) off);
    }
    public static long simdLoadHiI64(Object recv, long off) {
        KeelRt.KBytes bs = KeelColOps.asView(recv);
        return (long) KeelRt.LE_LONG.get(bs.data, bs.start + (int) off + 8);
    }
    public static Object simdPackI64x2(long lo, long hi) { return new KeelRt.KSimd(2, lo, hi); }
    public static Object simdPackF64x2(double lo, double hi) {
        return new KeelRt.KSimd(3, Double.doubleToRawLongBits(lo), Double.doubleToRawLongBits(hi));
    }
    public static long simdUnpackLoI64(Object v) { return ((KeelRt.KSimd) v).lo; }
    public static long simdUnpackHiI64(Object v) { return ((KeelRt.KSimd) v).hi; }
    public static double simdUnpackLoF64(Object v) { return Double.longBitsToDouble(((KeelRt.KSimd) v).lo); }
    public static double simdUnpackHiF64(Object v) { return Double.longBitsToDouble(((KeelRt.KSimd) v).hi); }
    public static long simdU8x16Splat(long b) {
        return (b & 0xffL) * 0x0101010101010101L;
    }
    public static long simdU8x16Add(long a, long b) {
        long t = (a & 0x7f7f7f7f7f7f7f7fL) + (b & 0x7f7f7f7f7f7f7f7fL);
        return t ^ ((a ^ b) & 0x8080808080808080L);
    }
    public static long simdU8x16Sub(long a, long b) {
        long d = (a | 0x8080808080808080L) - (b & 0x7f7f7f7f7f7f7f7fL);
        return d ^ ((a ^ ~b) & 0x8080808080808080L);
    }
    public static long simdU8x16SatAdd(long a, long b) {
        long t = (a & 0x7f7f7f7f7f7f7f7fL) + (b & 0x7f7f7f7f7f7f7f7fL);
        long s = a ^ b;
        long ovf = ((a & b) | (s & t)) & 0x8080808080808080L;
        return (t ^ (s & 0x8080808080808080L)) | ((ovf >>> 7) * 0xffL);
    }
    public static long simdU8x16SatSub(long a, long b) {
        return ~simdU8x16SatAdd(~a, b);
    }
    public static long simdU8x16SumU64(long lo, long hi) {
        long mf = 0x00ff00ff00ff00ffL;
        long s0 = ((lo & mf) + ((lo >>> 8) & mf)) + ((hi & mf) + ((hi >>> 8) & mf));
        return (s0 * 0x0001000100010001L) >>> 48;
    }
    public static long wrappingDivI64(long x, long y, int spanId) {
        if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
        return x / y;
    }
    public static long wrappingRemI64(long x, long y, int spanId) {
        if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
        return x % y;
    }
    public static long satNegI64(long x) {
        return x == Long.MIN_VALUE ? Long.MAX_VALUE : -x;
    }
    public static long satAddI64(long x, long y) {
        long r = x + y;
        if (((x ^ r) & (y ^ r)) < 0L) return x < 0L ? Long.MIN_VALUE : Long.MAX_VALUE;
        return r;
    }
    public static long satSubI64(long x, long y) {
        long r = x - y;
        if (((x ^ y) & (x ^ r)) < 0L) return x < 0L ? Long.MIN_VALUE : Long.MAX_VALUE;
        return r;
    }
    public static long satMulI64(long x, long y) {
        if (mulOverflows(x, y)) return ((x ^ y) < 0L) ? Long.MIN_VALUE : Long.MAX_VALUE;
        return x * y;
    }
    public static long satDivI64(long x, long y, int spanId) {
        if (y == 0L) KeelRt.panicAt(spanId, "division by zero");
        if (x == Long.MIN_VALUE && y == -1L) return Long.MAX_VALUE;
        return x / y;
    }
    public static Object checkedNegOpt(long x) {
        return x == Long.MIN_VALUE ? KeelRt.OPT_NONE : KeelRt.someI64(-x);
    }
    public static Object checkedAddOpt(long x, long y) {
        long r = x + y;
        return ((x ^ r) & (y ^ r)) < 0L ? KeelRt.OPT_NONE : KeelRt.someI64(r);
    }
    public static Object checkedSubOpt(long x, long y) {
        long r = x - y;
        return ((x ^ y) & (x ^ r)) < 0L ? KeelRt.OPT_NONE : KeelRt.someI64(r);
    }
    public static Object checkedMulOpt(long x, long y) {
        return mulOverflows(x, y) ? KeelRt.OPT_NONE : KeelRt.someI64(x * y);
    }
    public static Object checkedDivOpt(long x, long y) {
        return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? KeelRt.OPT_NONE : KeelRt.someI64(x / y);
    }
    public static Object checkedRemOpt(long x, long y) {
        return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? KeelRt.OPT_NONE : KeelRt.someI64(x % y);
    }
    public static Object checkedShlOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? KeelRt.OPT_NONE : KeelRt.someI64(x << (int) y);
    }
    public static Object checkedShrOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? KeelRt.OPT_NONE : KeelRt.someI64(x >> (int) y);
    }
    public static Object checkedUshrOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? KeelRt.OPT_NONE : KeelRt.someI64(x >>> (int) y);
    }
    public static Object makeRange(long start, long stop, int incl) {
        return new KeelRt.KRange(start, stop, incl != 0);
    }
}
