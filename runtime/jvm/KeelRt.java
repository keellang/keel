import java.io.IOException;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteOrder;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Set;

/**
 * Self-contained Keel Core v0.3 runtime for JVM (JDK 21 LTS).
 * Public facade and nested value/frame/metadata types; implementation lives in
 * package-private KeelSchedOps, KeelAsyncOps, KeelColOps, KeelScalarSimdOps, and KeelValOps.
 */
public final class KeelRt {
    public interface Dispatch {
        int call(int fnId, KeelRt rt, Frame frame, int pc);
        default long callFastI64(int slot, KeelRt rt, int depth, long x) {
            throw new UnsupportedOperationException("no fastI64 slot " + slot);
        }
        default double callFastF64(int slot, KeelRt rt, int depth, double x) {
            throw new UnsupportedOperationException("no fastF64 slot " + slot);
        }
        default long callFastII_I(int slot, KeelRt rt, int depth, long a, long b) {
            throw new UnsupportedOperationException("no fastII_I slot " + slot);
        }
    }
    public static final int ST_CONTINUE = 0;
    public static final int ST_RETURN = 1;
    public static final int ST_STEP = 2;
    static final int ST_INVOKE = 3;
    static final int ST_PARKED = 4;
    static final int ST_ERR = 5;
    static final int ST_BOUNDED_CONT = 6;
    static final int CTRL_STEP = 0;
    static final int CTRL_ACCEPT_OK = 1;
    static final int CTRL_ACCEPT_ERR = 2;
    static final int CTRL_EXIT_OK = 3;
    static final int CTRL_EXIT_ERR = 4;
    static final int CTRL_INVOKE = 5;
    static final int CTRL_PARKED = 6;
    static final VarHandle LE_LONG =
        MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.LITTLE_ENDIAN);
    static final int MODE_EVAL = 0;
    static final int MODE_CLI = 1;
    static final int CLI_NONE = -1;
    static final int CLI_UNIT = 0;
    static final int CLI_INT = 1;
    static final int CLI_RESULT = 2;
    static final int DEFAULT_MAX_DEPTH = 4096;
    static final int CTFE_MAX_DEPTH = 64;
    static final int CTFE_MAX_FUEL = 10000;
    static final long MAX_TIMER_DELAY_NS = Long.MAX_VALUE / 4L;
    static final long MAX_TIMER_DELAY_MS = MAX_TIMER_DELAY_NS / 1_000_000L;
    static final long FNV_OFFSET = 0xcbf29ce484222325L;
    static final long FNV_PRIME = 0x100000001b3L;
    static final long QNAN_BITS = 0x7ff8000000000000L;
    static final long NEG_ZERO_BITS = 0x8000000000000000L;
    static final long SIGN_MASK = 0x7fffffffffffffffL;
    static final long EXP_MASK = 0x7ff0000000000000L;
    static final long FRAC_MASK = 0x000fffffffffffffL;
    static final long QUIET_BIT = 0x0008000000000000L;
    public static final Object UNIT = new KUnit();
    static final byte[] EMPTY_BYTES = new byte[0];
    static final KBytes EMPTY_KBYTES = new KBytes(EMPTY_BYTES, 0, 0);
    private static final int MAX_TLS_BYTE_BUF = 524288;
    private static final Thread MAIN_THREAD = Thread.currentThread();
    private static byte[] mainByteBuf;
    private static final ThreadLocal<byte[]> TLS_BYTE_BUF = new ThreadLocal<byte[]>();
    private static byte[] borrowTlsByteBuf() {
        byte[] t = TLS_BYTE_BUF.get();
        if (t != null) { TLS_BYTE_BUF.set(null); return t; }
        return new byte[16];
    }
    private static boolean returnTlsByteBuf(byte[] b) {
        byte[] cur = TLS_BYTE_BUF.get();
        if (cur == null || b.length > cur.length) { TLS_BYTE_BUF.set(b); return true; }
        return false;
    }
    static final Object[] EMPTY_OBJS = new Object[0];
    static final String[] EMPTY_STRINGS = new String[0];
    static final int[] EMPTY_INTS = new int[0];
    public static final KVariant OPT_NONE = new KVar0("Option", "None");
    static final KRune[] ASCII_RUNES = new KRune[128];
    static {
        for (int i = 0; i < 128; i++) ASCII_RUNES[i] = new KRune(i);
    }
    static final class KUnit {}
    static final class KFloat {
        final long bits;
        KFloat(long bits) { this.bits = bits; }
    }
    static final class KRune {
        final int code;
        KRune(int code) { this.code = code; }
    }
    static final class KBytes {
        final byte[] data;
        final int start;
        final int len;
        KBytes(byte[] data, int start, int len) {
            this.data = data;
            this.start = start;
            this.len = len;
        }
        byte[] copyExact() {
            byte[] out = new byte[len];
            System.arraycopy(data, start, out, 0, len);
            return out;
        }
        private int checkIdx(long idx, int spanId) {
            if (idx < 0L || idx >= (long) len) panicOob(spanId);
            return (int) idx;
        }
        long getU8(long idx, int spanId) {
            return (long) (data[start + checkIdx(idx, spanId)] & 0xff);
        }
        private int checkOff(long base, long idx, int spanId) {
            if (idx < 0L || idx >= (long) len) panicOff(base, idx, spanId);
            return (int) idx;
        }
        long getU8Off(long base, int off, int spanId) {
            return (long) (data[start + checkOff(base, base + (long) off, spanId)] & 0xff);
        }
        int checkIdx8(long off, int spanId) {
            if (off < 0L || off > (long) len - 8L) panicOob(spanId);
            return start + (int) off;
        }
        long getU64LE(long off, int spanId) {
            return (long) LE_LONG.get(data, checkIdx8(off, spanId));
        }
    }
    static final class KSlice {
        final byte[] data;
        final int start;
        final int len;
        KSlice(byte[] data, int start, int len) {
            this.data = data;
            this.start = start;
            this.len = len;
        }
    }
    static final class KByteBuilder {
        byte[] buf;
        int len = 0;
        KByteBuilder() {
            if (Thread.currentThread() == MAIN_THREAD) {
                byte[] t = mainByteBuf;
                if (t != null) { mainByteBuf = null; this.buf = t; }
                else this.buf = new byte[16];
            } else {
                this.buf = borrowTlsByteBuf();
            }
        }
        void ensure(int extra) {
            if (buf.length - len >= extra) return;
            int need = len + extra;
            if (need < 0) throw new OutOfMemoryError("byte builder overflow");
            int cap = buf.length * 2;
            if (cap < 0 || cap < need) cap = need;
            buf = Arrays.copyOf(buf, cap);
        }
        private void growPush(byte b) { ensure(1); buf[len++] = b; }
        void fastPush(byte b) {
            int i = len;
            byte[] a = buf;
            if (i == a.length) { growPush(b); return; }
            a[i] = b;
            len = i + 1;
        }
        void pushByte(int b) { fastPush((byte) b); }
        void pushBytes(byte[] src, int off, int n) {
            if (n <= 0) return;
            ensure(n);
            System.arraycopy(src, off, buf, len, n);
            len += n;
        }
        KBytes freezeBytes() { return new KBytes(Arrays.copyOf(buf, len), 0, len); }
        KBytes takeBytes() {
            byte[] b = buf;
            int n = len;
            buf = EMPTY_BYTES;
            len = 0;
            if (b.length > 0 && b.length <= MAX_TLS_BYTE_BUF) {
                boolean pooled;
                if (Thread.currentThread() == MAIN_THREAD) {
                    byte[] cur = mainByteBuf;
                    if (cur == null || b.length > cur.length) { mainByteBuf = b; pooled = true; }
                    else pooled = false;
                } else {
                    pooled = returnTlsByteBuf(b);
                }
                if (pooled) return n == 0 ? EMPTY_KBYTES : new KBytes(Arrays.copyOf(b, n), 0, n);
            }
            if (n == 0) return EMPTY_KBYTES;
            return new KBytes(n == b.length ? b : Arrays.copyOf(b, n), 0, n);
        }
    }
    static final class KSimd {
        final int kind; // 0=U8x16, 1=I32x4, 2=I64x2, 3=F64x2
        final long lo;
        final long hi;
        KSimd(int kind, long lo, long hi) {
            this.kind = kind;
            this.lo = lo;
            this.hi = hi;
        }
    }
    static final class KRange {
        final long start;
        final long stop;
        final boolean inclusive;
        KRange(long start, long stop, boolean inclusive) {
            this.start = start;
            this.stop = stop;
            this.inclusive = inclusive;
        }
    }
    static final class KFailure {
        final String primary;
        final String[] supMsgs;
        final int[] supSpans;
        final int spanId;
        KFailure(String primary, String[] supMsgs, int[] supSpans, int spanId) {
            this.primary = primary;
            this.supMsgs = supMsgs;
            this.supSpans = supSpans;
            this.spanId = spanId;
        }
        KFailure withSuppressed(KFailure sec) {
            int n = supMsgs.length;
            int m = sec.supMsgs.length;
            String[] nm = new String[n + 1 + m];
            int[] ns = new int[n + 1 + m];
            System.arraycopy(supMsgs, 0, nm, 0, n);
            System.arraycopy(supSpans, 0, ns, 0, n);
            nm[n] = sec.primary;
            ns[n] = sec.spanId;
            System.arraycopy(sec.supMsgs, 0, nm, n + 1, m);
            System.arraycopy(sec.supSpans, 0, ns, n + 1, m);
            return new KFailure(primary, nm, ns, spanId);
        }
    }
    static final class KTuple {
        // kind: 0 = Object[] items, 1 = 2 objects (a0, a1), 2 = 2 unboxed longs (p0, p1)
        final int arity;
        final byte kind;
        final long p0;
        final long p1;
        final Object a0;
        final Object a1;
        final Object[] items;
        KTuple(Object[] items) {
            this.arity = items.length;
            if (items.length == 2) {
                this.kind = 1;
                this.a0 = items[0];
                this.a1 = items[1];
                this.items = null;
            } else {
                this.kind = 0;
                this.a0 = null;
                this.a1 = null;
                this.items = items;
            }
            this.p0 = 0L;
            this.p1 = 0L;
        }
        KTuple(Object x0, Object x1) {
            this.arity = 2;
            this.kind = 1;
            this.p0 = 0L;
            this.p1 = 0L;
            this.a0 = x0;
            this.a1 = x1;
            this.items = null;
        }
        KTuple(long x0, long x1) {
            this.arity = 2;
            this.kind = 2;
            this.p0 = x0;
            this.p1 = x1;
            this.a0 = null;
            this.a1 = null;
            this.items = null;
        }
        static KTuple ofJJ(long x0, long x1) { return new KTuple(x0, x1); }
        int size() { return arity; }
        Object getObj(int idx) {
            if (kind == 1) return idx == 0 ? a0 : a1;
            if (kind == 2) return Long.valueOf(idx == 0 ? p0 : p1);
            return items[idx];
        }
        long getI64(int idx) {
            if (kind == 2) return idx == 0 ? p0 : p1;
            return ((Long) getObj(idx)).longValue();
        }
        double getF64(int idx) {
            return Double.longBitsToDouble(((KFloat) getObj(idx)).bits);
        }
    }
    public static sealed abstract class KVariant permits KVar0, KVar1O, KVar1J, KVar1D, KVar2O, KVarOOJ, KVarN {
        final int arity;
        final String owner;
        final String tag;
        KVariant(String owner, String tag, int arity) {
            this.owner = owner;
            this.tag = tag;
            this.arity = arity;
        }
        abstract Object getObj(int idx);
        long getI64(int idx) { return ((Long) getObj(idx)).longValue(); }
        double getF64(int idx) { return Double.longBitsToDouble(((KFloat) getObj(idx)).bits); }
        static KVariant of0(String owner, String tag) { return new KVar0(owner, tag); }
        static KVariant of1(String owner, String tag, Object x0) { return new KVar1O(owner, tag, x0); }
        static KVariant of1J(String owner, String tag, long x0) { return new KVar1J(owner, tag, x0); }
        static KVariant of1D(String owner, String tag, double x0) {
            return new KVar1D(owner, tag, Double.doubleToRawLongBits(x0));
        }
        static KVariant of2(String owner, String tag, Object x0, Object x1) { return new KVar2O(owner, tag, x0, x1); }
        static KVariant of3(String owner, String tag, Object x0, Object x1, Object x2) {
            return new KVarN(owner, tag, new Object[] { x0, x1, x2 });
        }
        static KVariant ofOOJ(String owner, String tag, Object x0, Object x1, long x2) {
            return new KVarOOJ(owner, tag, x0, x1, x2);
        }
        static KVariant ofArr(String owner, String tag, Object[] arr) {
            int n = arr.length;
            if (n == 0) return (KVariant) KeelColOps.variant0(owner, tag);
            if (n == 1) return new KVar1O(owner, tag, arr[0]);
            if (n == 2) return new KVar2O(owner, tag, arr[0], arr[1]);
            return new KVarN(owner, tag, arr);
        }
    }
    static final class KVar0 extends KVariant {
        KVar0(String owner, String tag) { super(owner, tag, 0); }
        @Override Object getObj(int idx) { throw new IndexOutOfBoundsException(idx); }
    }
    static final class KVar1O extends KVariant {
        final Object a0;
        KVar1O(String owner, String tag, Object a0) { super(owner, tag, 1); this.a0 = a0; }
        @Override Object getObj(int idx) { return a0; }
    }
    static final class KVar1J extends KVariant {
        final long p0;
        KVar1J(String owner, String tag, long p0) { super(owner, tag, 1); this.p0 = p0; }
        @Override Object getObj(int idx) { return Long.valueOf(p0); }
        @Override long getI64(int idx) { return p0; }
    }
    static final class KVar1D extends KVariant {
        final long p0;
        KVar1D(String owner, String tag, long p0) { super(owner, tag, 1); this.p0 = p0; }
        @Override Object getObj(int idx) { return new KFloat(p0); }
        @Override double getF64(int idx) { return Double.longBitsToDouble(p0); }
    }
    static final class KVar2O extends KVariant {
        final Object a0;
        final Object a1;
        KVar2O(String owner, String tag, Object a0, Object a1) { super(owner, tag, 2); this.a0 = a0; this.a1 = a1; }
        @Override Object getObj(int idx) { return idx == 0 ? a0 : a1; }
    }
    static final class KVarOOJ extends KVariant {
        final Object a0;
        final Object a1;
        final long p2;
        KVarOOJ(String owner, String tag, Object a0, Object a1, long p2) {
            super(owner, tag, 3);
            this.a0 = a0;
            this.a1 = a1;
            this.p2 = p2;
        }
        @Override Object getObj(int idx) { return idx == 0 ? a0 : (idx == 1 ? a1 : Long.valueOf(p2)); }
        @Override long getI64(int idx) { return idx == 2 ? p2 : ((Long) getObj(idx)).longValue(); }
    }
    static final class KVarN extends KVariant {
        final Object[] items;
        KVarN(String owner, String tag, Object[] items) { super(owner, tag, items.length); this.items = items; }
        @Override Object getObj(int idx) { return items[idx]; }
    }
    static final class KRecord {
        final String owner;
        final String[] fieldNames;
        final Object[] fields;
        KRecord(String owner, String[] fieldNames, Object[] fields) {
            this.owner = owner;
            this.fieldNames = fieldNames;
            this.fields = fields;
        }
    }
    static final class KClass {
        final String owner;
        final String[] fieldNames;
        final Object[] fields;
        int primMask; // 2 bits/field for <=16 fields (0=obj, 1=i64, 2=f64); -1 => use primKinds
        long[] primBits;
        byte[] primKinds;
        KClass(String owner, String[] fieldNames, Object[] fields) {
            this.owner = owner;
            this.fieldNames = fieldNames;
            this.fields = fields;
            int n = fields.length;
            boolean wide = n > 16;
            int mask = wide ? -1 : 0;
            long[] pb = null;
            byte[] pk = null;
            for (int i = 0; i < n; i++) {
                Object v = fields[i];
                if (v instanceof Long) {
                    if (pb == null) { pb = new long[n]; if (wide) pk = new byte[n]; }
                    pb[i] = ((Long) v).longValue();
                    if (wide) pk[i] = 1; else mask |= (1 << (i << 1));
                    fields[i] = null;
                } else if (v instanceof KFloat) {
                    if (pb == null) { pb = new long[n]; if (wide) pk = new byte[n]; }
                    pb[i] = ((KFloat) v).bits;
                    if (wide) pk[i] = 2; else mask |= (2 << (i << 1));
                    fields[i] = null;
                }
            }
            this.primMask = mask;
            this.primBits = pb;
            this.primKinds = pk;
        }
        private Object getFieldSlow(int i) {
            int k = primMask < 0 ? (primKinds != null ? primKinds[i] : 0) : ((primMask >>> (i << 1)) & 3);
            if (k == 1) return Long.valueOf(primBits[i]);
            if (k == 2) return new KFloat(primBits[i]);
            return fields[i];
        }
        Object getField(int i) {
            int m = primMask;
            if (m >= 0 && ((m >>> (i << 1)) & 3) == 0) return fields[i];
            return getFieldSlow(i);
        }
        private long getFieldI64Slow(int i) {
            if (primKinds != null && primKinds[i] == 1) return primBits[i];
            return ((Long) fields[i]).longValue();
        }
        long getFieldI64(int i) {
            int m = primMask;
            if (m >= 0 && ((m >>> (i << 1)) & 3) == 1) return primBits[i];
            return getFieldI64Slow(i);
        }
        private double getFieldF64Slow(int i) {
            if (primKinds != null && primKinds[i] == 2) return Double.longBitsToDouble(primBits[i]);
            return Double.longBitsToDouble(((KFloat) fields[i]).bits);
        }
        double getFieldF64(int i) {
            int m = primMask;
            if (m >= 0 && ((m >>> (i << 1)) & 3) == 2) return Double.longBitsToDouble(primBits[i]);
            return getFieldF64Slow(i);
        }
        private void clearWideKind(int i) {
            if (primKinds != null) primKinds[i] = 0;
        }
        void setFieldObj(int i, Object v) {
            int m = primMask;
            if (m >= 0) primMask = m & ~(3 << (i << 1));
            else clearWideKind(i);
            fields[i] = v;
        }
        private void setFieldI64Slow(int i, long v) {
            if (primBits == null) primBits = new long[fields.length];
            primBits[i] = v;
            if (primMask >= 0) {
                primMask = (primMask & ~(3 << (i << 1))) | (1 << (i << 1));
            } else {
                if (primKinds == null) primKinds = new byte[fields.length];
                primKinds[i] = 1;
            }
            fields[i] = null;
        }
        void setFieldI64(int i, long v) {
            int m = primMask;
            if (m >= 0 && ((m >>> (i << 1)) & 3) == 1) { primBits[i] = v; return; }
            setFieldI64Slow(i, v);
        }
        private void setFieldF64Slow(int i, double v) {
            if (primBits == null) primBits = new long[fields.length];
            primBits[i] = Double.doubleToRawLongBits(v);
            if (primMask >= 0) {
                primMask = (primMask & ~(3 << (i << 1))) | (2 << (i << 1));
            } else {
                if (primKinds == null) primKinds = new byte[fields.length];
                primKinds[i] = 2;
            }
            fields[i] = null;
        }
        void setFieldF64(int i, double v) {
            int m = primMask;
            if (m >= 0 && ((m >>> (i << 1)) & 3) == 2) { primBits[i] = Double.doubleToRawLongBits(v); return; }
            setFieldF64Slow(i, v);
        }
    }
    public static final class KList {
        static final int KIND_OBJ = 0;
        static final int KIND_I64 = 1;
        static final int KIND_F64 = 2;
        int kind;
        ArrayList<Object> items;
        public long[] i64;
        public double[] f64;
        public int len;
        KList(ArrayList<Object> items) {
            this.kind = KIND_OBJ;
            this.items = items;
            this.len = items.size();
        }
        static KList newI64(int cap) {
            KList l = new KList(KIND_I64);
            l.i64 = new long[cap > 0 ? cap : 8];
            return l;
        }
        static KList newF64(int cap) {
            KList l = new KList(KIND_F64);
            l.f64 = new double[cap > 0 ? cap : 8];
            return l;
        }
        private KList(int kind) { this.kind = kind; }
        int size() { return kind == KIND_OBJ ? items.size() : len; }
        private int checkLen(long idx, int spanId) {
            if (idx < 0L || idx >= (long) len) panicOob(spanId);
            return (int) idx;
        }
        private int checkItemsLen(long idx, int spanId) {
            int sz = items.size();
            if (idx < 0L || idx >= (long) sz) panicOob(spanId);
            return (int) idx;
        }
        ArrayList<Object> boxed() {
            if (kind == KIND_OBJ) return items;
            ArrayList<Object> out = new ArrayList<Object>(len);
            if (kind == KIND_I64) {
                for (int i = 0; i < len; i++) out.add(Long.valueOf(i64[i]));
                i64 = null;
            } else {
                for (int i = 0; i < len; i++) out.add(new KFloat(Double.doubleToRawLongBits(f64[i])));
                f64 = null;
            }
            items = out;
            kind = KIND_OBJ;
            return out;
        }
        Object getObj(int idx) {
            if (kind == KIND_OBJ) return items.get(idx);
            if (kind == KIND_I64) return Long.valueOf(i64[idx]);
            return new KFloat(Double.doubleToRawLongBits(f64[idx]));
        }
        long getI64(int idx) {
            if (kind == KIND_I64) return i64[idx];
            return ((Long) items.get(idx)).longValue();
        }
        double getF64(int idx) {
            if (kind == KIND_F64) return f64[idx];
            return Double.longBitsToDouble(((KFloat) items.get(idx)).bits);
        }
        private Object slowGetObj(long idx, int spanId) {
            return getObj(KeelColOps.checkIndex(spanId, size(), idx));
        }
        Object fastGetObj(long idx, int spanId) {
            return kind == KIND_OBJ ? items.get(checkItemsLen(idx, spanId)) : slowGetObj(idx, spanId);
        }
        private int checkItemsAt(int idx, int spanId) {
            if (idx >= items.size()) panicOob(spanId);
            return idx;
        }
        Object getAtObj(int idx, int spanId) {
            return kind == KIND_OBJ ? items.get(checkItemsAt(idx, spanId)) : slowGetObj((long) idx, spanId);
        }
        long slowGetI64(long idx, int spanId) {
            return getI64(KeelColOps.checkIndex(spanId, size(), idx));
        }
        long fastGetI64(long idx, int spanId) {
            return kind == KIND_I64 ? i64[checkLen(idx, spanId)] : slowGetI64(idx, spanId);
        }
        long getAtI64(int idx, int spanId) {
            return (kind == KIND_I64 && idx < len) ? i64[idx] : slowGetI64((long) idx, spanId);
        }
        private double slowGetF64(long idx, int spanId) {
            return getF64(KeelColOps.checkIndex(spanId, size(), idx));
        }
        double fastGetF64(long idx, int spanId) {
            return kind == KIND_F64 ? f64[checkLen(idx, spanId)] : slowGetF64(idx, spanId);
        }
        private void slowSetI64(long idx, long v, int spanId) {
            setI64(KeelColOps.checkIndex(spanId, size(), idx), v);
        }
        void fastSetI64(long idx, long v, int spanId) {
            if (kind == KIND_I64) { i64[checkLen(idx, spanId)] = v; return; }
            slowSetI64(idx, v, spanId);
        }
        private void slowSetF64(long idx, double v, int spanId) {
            setF64(KeelColOps.checkIndex(spanId, size(), idx), v);
        }
        void fastSetF64(long idx, double v, int spanId) {
            if (kind == KIND_F64) { f64[checkLen(idx, spanId)] = v; return; }
            slowSetF64(idx, v, spanId);
        }
        private void slowPushObj(Object v) {
            if (kind == KIND_I64 && v instanceof Long) { pushI64(((Long) v).longValue()); return; }
            if (kind == KIND_F64 && v instanceof KFloat) { pushF64(Double.longBitsToDouble(((KFloat) v).bits)); return; }
            boxed().add(v);
        }
        void pushObj(Object v) {
            if (kind == KIND_OBJ) { items.add(v); return; }
            slowPushObj(v);
        }
        private int nextI64Slot() {
            if (kind != KIND_I64 || len == i64.length) return -1;
            int i = len;
            len = i + 1;
            return i;
        }
        private void growPushI64(long v) {
            if (kind == KIND_I64) {
                i64 = Arrays.copyOf(i64, i64.length == 0 ? 8 : i64.length * 2);
                i64[len++] = v;
                return;
            }
            boxed().add(Long.valueOf(v));
        }
        void pushI64(long v) {
            int i = nextI64Slot();
            if (i >= 0) i64[i] = v;
            else growPushI64(v);
        }
        private int nextF64Slot() {
            if (kind != KIND_F64 || len == f64.length) return -1;
            int i = len;
            len = i + 1;
            return i;
        }
        private void growPushF64(double v) {
            if (kind == KIND_F64) {
                f64 = Arrays.copyOf(f64, f64.length == 0 ? 8 : f64.length * 2);
                f64[len++] = v;
                return;
            }
            boxed().add(new KFloat(Double.doubleToRawLongBits(v)));
        }
        void pushF64(double v) {
            int i = nextF64Slot();
            if (i >= 0) f64[i] = v;
            else growPushF64(v);
        }
        void setObj(int idx, Object v) {
            if (kind == KIND_I64 && v instanceof Long) { i64[idx] = ((Long) v).longValue(); return; }
            if (kind == KIND_F64 && v instanceof KFloat) { f64[idx] = Double.longBitsToDouble(((KFloat) v).bits); return; }
            boxed().set(idx, v);
        }
        void setI64(int idx, long v) {
            if (kind == KIND_I64) { i64[idx] = v; return; }
            boxed().set(idx, Long.valueOf(v));
        }
        void setF64(int idx, double v) {
            if (kind == KIND_F64) { f64[idx] = v; return; }
            boxed().set(idx, new KFloat(Double.doubleToRawLongBits(v)));
        }
        public boolean popDiscard() {
            if (size() == 0) return false;
            if (kind == KIND_OBJ) items.remove(items.size() - 1);
            else --len;
            return true;
        }
        Object popObj() {
            if (kind == KIND_OBJ) return items.isEmpty() ? null : items.remove(items.size() - 1);
            if (len == 0) return null;
            len--;
            return kind == KIND_I64 ? Long.valueOf(i64[len]) : new KFloat(Double.doubleToRawLongBits(f64[len]));
        }
        KList copy() {
            if (kind == KIND_I64) {
                KList c = new KList(KIND_I64);
                c.i64 = Arrays.copyOf(i64, len);
                c.len = len;
                return c;
            }
            if (kind == KIND_F64) {
                KList c = new KList(KIND_F64);
                c.f64 = Arrays.copyOf(f64, len);
                c.len = len;
                return c;
            }
            return new KList(new ArrayList<Object>(items));
        }
    }
    static final Object UNBOXED_I64 = new Object();

    static final class KTable {
        static final int SMALL_CAP = 4;
        private static final int INITIAL_CAP = 8;
        private static final int PROMOTE_CAP = 16;
        private static final byte SHARED_META = 1;
        private static final byte SHARED_ITEMS = 2;
        private static final byte SHARED_ITEM_I64 = 4;
        private static final byte SHARED_ALL = 7;
        private static final byte FLAG_REORDERED = 8;
        int[] buckets;
        long[] hashes;
        long[] keyI64;
        Object[] keys;
        long[] itemI64;
        Object[] items;
        int[] bucketNext;
        int[] orderPrev;
        int[] orderNext;
        int count;
        int highWater;
        int freeHead;
        int orderHead;
        int orderTail;
        private byte sharedFlags;

        KTable() {
            this.freeHead = -1;
            this.orderHead = -1;
            this.orderTail = -1;
        }

        KTable(int cap) {
            this.freeHead = -1;
            this.orderHead = -1;
            this.orderTail = -1;
            if (cap > SMALL_CAP) {
                int bcap = INITIAL_CAP;
                while (bcap < cap) {
                    if (bcap > (1 << 28)) throw new OutOfMemoryError("KTable capacity overflow");
                    bcap <<= 1;
                }
                initArrays(bcap);
            } else if (cap > 0) {
                this.hashes = new long[SMALL_CAP];
                this.keys = new Object[SMALL_CAP << 1];
            }
        }

        private KTable(KTable src) {
            this.buckets = src.buckets;
            this.hashes = src.hashes;
            this.keyI64 = src.keyI64;
            this.keys = src.keys;
            this.itemI64 = src.itemI64;
            this.items = src.items;
            this.bucketNext = src.bucketNext;
            this.orderPrev = src.orderPrev;
            this.orderNext = src.orderNext;
            this.count = src.count;
            this.highWater = src.highWater;
            this.freeHead = src.freeHead;
            this.orderHead = src.orderHead;
            this.orderTail = src.orderTail;
            this.sharedFlags = (byte) (src.sharedFlags | SHARED_ALL);
        }

        private void initArrays(int bcap) {
            int[] b = new int[bcap << 1];
            Arrays.fill(b, -1);
            this.buckets = b;
            this.hashes = new long[bcap];
            this.keyI64 = null;
            this.keys = new Object[bcap];
            this.itemI64 = null;
            this.items = new Object[bcap];
            this.bucketNext = new int[bcap];
            this.orderPrev = new int[bcap];
            this.orderNext = new int[bcap];
        }

        static int bucketIdx(long h, int mask) {
            return ((int) (h ^ (h >>> 32))) & mask;
        }

        int firstSlot() {
            return buckets == null ? (count > 0 ? 0 : -1) : orderHead;
        }

        int nextSlot(int cur) {
            return buckets == null ? (cur + 1 < count ? cur + 1 : -1) : orderNext[cur];
        }

        Object keyAt(int slot) {
            Object k = keys[slot];
            return k == UNBOXED_I64 ? Long.valueOf(keyI64[slot]) : k;
        }

        Object rawItemAt(int slot) {
            return items != null ? items[slot] : keys[slot + SMALL_CAP];
        }

        Object itemAt(int slot) {
            Object v = items != null ? items[slot] : keys[slot + SMALL_CAP];
            return v == UNBOXED_I64 ? Long.valueOf(itemI64[slot]) : v;
        }

        Object someItemAt(int slot) {
            Object v = items != null ? items[slot] : keys[slot + SMALL_CAP];
            return v == UNBOXED_I64 ? someI64(itemI64[slot]) : some(v);
        }

        KTable snapshot() {
            if (count == 0) return new KTable();
            sharedFlags |= SHARED_ALL;
            return new KTable(this);
        }

        private void clearEmpty() {
            buckets = null;
            hashes = null;
            keyI64 = null;
            keys = null;
            itemI64 = null;
            items = null;
            bucketNext = null;
            orderPrev = null;
            orderNext = null;
            count = 0;
            highWater = 0;
            freeHead = -1;
            orderHead = -1;
            orderTail = -1;
            sharedFlags = 0;
        }

        private void detachSmall() {
            int n = count;
            if (n == 0 || hashes == null) {
                clearEmpty();
                return;
            }
            long[] nh = new long[SMALL_CAP];
            Object[] nk = new Object[SMALL_CAP << 1];
            System.arraycopy(hashes, 0, nh, 0, n);
            System.arraycopy(keys, 0, nk, 0, n);
            System.arraycopy(keys, SMALL_CAP, nk, SMALL_CAP, n);
            long[] nki = null;
            if (keyI64 != null) {
                nki = new long[SMALL_CAP];
                System.arraycopy(keyI64, 0, nki, 0, n);
            }
            long[] nvi = null;
            if (itemI64 != null) {
                nvi = new long[SMALL_CAP];
                System.arraycopy(itemI64, 0, nvi, 0, n);
            }
            hashes = nh;
            keys = nk;
            keyI64 = nki;
            itemI64 = nvi;
            sharedFlags = 0;
        }

        private void promoteSmall() {
            int newCap = PROMOTE_CAP;
            int[] nb = new int[newCap << 1];
            int mask = nb.length - 1;
            Arrays.fill(nb, -1);
            long[] oldH = hashes;
            Object[] oldK = keys;
            long[] oldKI = keyI64;
            long[] oldVI = itemI64;
            long[] nh = new long[newCap];
            Object[] nk = new Object[newCap];
            Object[] nv = new Object[newCap];
            long[] nki = oldKI != null ? new long[newCap] : null;
            long[] nvi = oldVI != null ? new long[newCap] : null;
            int[] nbn = new int[newCap];
            int[] nop = new int[newCap];
            int[] non = new int[newCap];
            for (int i = 0; i < SMALL_CAP; i++) {
                long h = oldH[i];
                nh[i] = h;
                nk[i] = oldK[i];
                nv[i] = oldK[i + SMALL_CAP];
                if (nki != null) nki[i] = oldKI[i];
                if (nvi != null) nvi[i] = oldVI[i];
                int bi = bucketIdx(h, mask);
                nbn[i] = nb[bi];
                nb[bi] = i;
                nop[i] = i - 1;
                non[i] = i + 1;
            }
            non[SMALL_CAP - 1] = -1;
            buckets = nb;
            hashes = nh;
            keys = nk;
            items = nv;
            keyI64 = nki;
            itemI64 = nvi;
            bucketNext = nbn;
            orderPrev = nop;
            orderNext = non;
            orderHead = 0;
            orderTail = SMALL_CAP - 1;
            highWater = SMALL_CAP;
            freeHead = -1;
            sharedFlags = 0;
        }

        // Preserve slot indices across detach so looked-up slots remain valid.
        private void detach() {
            if (count == 0 || buckets == null) {
                clearEmpty();
                return;
            }
            int cap = hashes.length;
            int hw = highWater;
            byte sf = sharedFlags;
            if ((sf & SHARED_META) != 0) {
                int[] nb = buckets.clone();
                long[] nh = new long[cap];
                long[] nki = keyI64 != null ? new long[cap] : null;
                Object[] nk = new Object[cap];
                int[] nbn = new int[cap];
                int[] nop = new int[cap];
                int[] non = new int[cap];
                System.arraycopy(hashes, 0, nh, 0, hw);
                if (nki != null) System.arraycopy(keyI64, 0, nki, 0, hw);
                System.arraycopy(keys, 0, nk, 0, hw);
                System.arraycopy(bucketNext, 0, nbn, 0, hw);
                System.arraycopy(orderPrev, 0, nop, 0, hw);
                System.arraycopy(orderNext, 0, non, 0, hw);
                buckets = nb;
                hashes = nh;
                keyI64 = nki;
                keys = nk;
                bucketNext = nbn;
                orderPrev = nop;
                orderNext = non;
            }
            if ((sf & SHARED_ITEMS) != 0) {
                Object[] nv = new Object[cap];
                System.arraycopy(items, 0, nv, 0, hw);
                items = nv;
            }
            if ((sf & SHARED_ITEM_I64) != 0 && itemI64 != null) {
                long[] nvi = new long[cap];
                System.arraycopy(itemI64, 0, nvi, 0, hw);
                itemI64 = nvi;
            }
            sharedFlags &= ~SHARED_ALL;
        }

        private void detachItems() {
            int cap = hashes.length;
            Object[] nv = new Object[cap];
            System.arraycopy(items, 0, nv, 0, highWater);
            items = nv;
            sharedFlags &= ~SHARED_ITEMS;
        }

        private void detachItemI64() {
            int cap = hashes.length;
            long[] nvi = new long[cap];
            if (itemI64 != null) System.arraycopy(itemI64, 0, nvi, 0, highWater);
            itemI64 = nvi;
            sharedFlags &= ~SHARED_ITEM_I64;
        }

        private void rehashCompact(int newCap) {
            if ((sharedFlags & FLAG_REORDERED) != 0) {
                rehashCompactReordered(newCap);
                return;
            }
            int n = count;
            int[] nb = new int[newCap << 1];
            Arrays.fill(nb, -1);
            int mask = nb.length - 1;
            long[] nh = Arrays.copyOf(hashes, newCap);
            int[] nbn = new int[newCap];
            for (int i = 0; i < n; i++) {
                int bi = bucketIdx(nh[i], mask);
                nbn[i] = nb[bi];
                nb[bi] = i;
            }
            buckets = nb;
            hashes = nh;
            if (keyI64 != null) keyI64 = Arrays.copyOf(keyI64, newCap);
            keys = Arrays.copyOf(keys, newCap);
            if (itemI64 != null) itemI64 = Arrays.copyOf(itemI64, newCap);
            items = Arrays.copyOf(items, newCap);
            bucketNext = nbn;
            orderPrev = Arrays.copyOf(orderPrev, newCap);
            orderNext = Arrays.copyOf(orderNext, newCap);
            sharedFlags = 0;
        }

        // Rehash strictly by walking live insertion-order chain (orderHead -> orderNext),
        // compacting live entries into [0..count) and clearing the free list.
        private void rehashCompactReordered(int newCap) {
            int[] nb = new int[newCap << 1];
            Arrays.fill(nb, -1);
            int mask = nb.length - 1;
            long[] oldH = hashes;
            long[] oldKI = keyI64;
            Object[] oldK = keys;
            long[] oldVI = itemI64;
            Object[] oldV = items;
            int[] oldON = orderNext;
            long[] nh = new long[newCap];
            long[] nki = oldKI != null ? new long[newCap] : null;
            Object[] nk = new Object[newCap];
            long[] nvi = oldVI != null ? new long[newCap] : null;
            Object[] nv = new Object[newCap];
            int[] nbn = new int[newCap];
            int[] nop = new int[newCap];
            int[] non = new int[newCap];
            int dst = 0;
            for (int cur = orderHead; cur >= 0; cur = oldON[cur]) {
                long h = oldH[cur];
                nh[dst] = h;
                if (nki != null) nki[dst] = oldKI[cur];
                nk[dst] = oldK[cur];
                if (nvi != null) nvi[dst] = oldVI[cur];
                nv[dst] = oldV[cur];
                int bi = bucketIdx(h, mask);
                nbn[dst] = nb[bi];
                nb[bi] = dst;
                nop[dst] = dst - 1;
                non[dst] = dst + 1;
                dst++;
            }
            if (dst == 0) {
                orderHead = -1;
                orderTail = -1;
            } else {
                orderHead = 0;
                orderTail = dst - 1;
                non[dst - 1] = -1;
            }
            buckets = nb;
            hashes = nh;
            keyI64 = nki;
            keys = nk;
            itemI64 = nvi;
            items = nv;
            bucketNext = nbn;
            orderPrev = nop;
            orderNext = non;
            highWater = dst;
            freeHead = -1;
            sharedFlags = 0;
        }

        private void ensureSmallWritable() {
            if (hashes == null || ((sharedFlags & SHARED_ALL) != 0 && count == 0)) {
                if ((sharedFlags & SHARED_ALL) != 0) clearEmpty();
                hashes = new long[SMALL_CAP];
                keys = new Object[SMALL_CAP << 1];
            } else if ((sharedFlags & SHARED_ALL) != 0) {
                detachSmall();
            }
        }

        private int[] ensureHashedWritable(int[] b) {
            if (b == null) {
                promoteSmall();
                return buckets;
            }
            int cap = hashes.length;
            if (count >= cap) {
                if (cap > (1 << 28)) throw new OutOfMemoryError("KTable capacity overflow");
                rehashCompact(cap << 1);
                return buckets;
            }
            if ((sharedFlags & SHARED_ALL) != 0) detach();
            return buckets;
        }

        private void putKeyI64(int slot, long ki, int cap) {
            if (keyI64 == null) keyI64 = new long[cap];
            keyI64[slot] = ki;
        }

        private void putItemI64(int slot, long vi, int cap) {
            if (itemI64 == null) itemI64 = new long[cap];
            itemI64[slot] = vi;
        }

        private void addSmallOrPromote(long h, long ki, Object k, long vi, Object v) {
            if (count < SMALL_CAP) {
                if (hashes == null || (sharedFlags & SHARED_ALL) != 0) ensureSmallWritable();
                int slot = count;
                hashes[slot] = h;
                if (k == UNBOXED_I64) putKeyI64(slot, ki, SMALL_CAP);
                keys[slot] = k;
                if (v == UNBOXED_I64) putItemI64(slot, vi, SMALL_CAP);
                keys[slot + SMALL_CAP] = v;
                count = slot + 1;
                return;
            }
            promoteSmall();
            addRaw(h, ki, k, vi, v);
        }

        void addI64I64(long h, long ki, long vi) {
            int[] b = buckets;
            long[] kiArr = keyI64;
            long[] viArr = itemI64;
            if (b == null || count >= hashes.length || (sharedFlags & SHARED_ALL) != 0 || kiArr == null || viArr == null) {
                addRaw(h, ki, UNBOXED_I64, vi, UNBOXED_I64);
                return;
            }
            int slot = freeHead;
            if (slot >= 0) freeHead = bucketNext[slot];
            else slot = highWater++;
            int bi = bucketIdx(h, b.length - 1);
            hashes[slot] = h;
            kiArr[slot] = ki;
            keys[slot] = UNBOXED_I64;
            viArr[slot] = vi;
            items[slot] = UNBOXED_I64;
            bucketNext[slot] = b[bi];
            b[bi] = slot;
            int tail = orderTail;
            orderPrev[slot] = tail;
            orderNext[slot] = -1;
            if (tail < 0) orderHead = slot;
            else orderNext[tail] = slot;
            orderTail = slot;
            count++;
        }

        void addRaw(long h, long ki, Object k, long vi, Object v) {
            int[] b = buckets;
            if (b == null) {
                addSmallOrPromote(h, ki, k, vi, v);
                return;
            }
            if (count >= hashes.length || (sharedFlags & SHARED_ALL) != 0) b = ensureHashedWritable(b);
            int slot = freeHead;
            if (slot >= 0) freeHead = bucketNext[slot];
            else slot = highWater++;
            int cap = hashes.length;
            int bi = bucketIdx(h, b.length - 1);
            hashes[slot] = h;
            if (k == UNBOXED_I64) putKeyI64(slot, ki, cap);
            keys[slot] = k;
            if (v == UNBOXED_I64) putItemI64(slot, vi, cap);
            items[slot] = v;
            bucketNext[slot] = b[bi];
            b[bi] = slot;
            int tail = orderTail;
            orderPrev[slot] = tail;
            orderNext[slot] = -1;
            if (tail < 0) orderHead = slot;
            else orderNext[tail] = slot;
            orderTail = slot;
            count++;
        }

        void add(long h, Object key, Object item) {
            if (key instanceof Long) {
                long ki = ((Long) key).longValue();
                if (item instanceof Long) addI64I64(h, ki, ((Long) item).longValue());
                else addRaw(h, ki, UNBOXED_I64, 0L, item);
            } else if (item instanceof Long) {
                addRaw(h, 0L, key, ((Long) item).longValue(), UNBOXED_I64);
            } else {
                addRaw(h, 0L, key, 0L, item);
            }
        }

        private void replaceAtSmallI64(int slot, long vi) {
            if ((sharedFlags & SHARED_ALL) != 0) detachSmall();
            if (itemI64 == null) itemI64 = new long[SMALL_CAP];
            itemI64[slot] = vi;
            keys[slot + SMALL_CAP] = UNBOXED_I64;
        }

        private void replaceAtSmall(int slot, Object item) {
            if ((sharedFlags & SHARED_ALL) != 0) detachSmall();
            if (item instanceof Long) {
                if (itemI64 == null) itemI64 = new long[SMALL_CAP];
                itemI64[slot] = ((Long) item).longValue();
                keys[slot + SMALL_CAP] = UNBOXED_I64;
            } else {
                if (itemI64 != null) itemI64[slot] = 0L;
                keys[slot + SMALL_CAP] = item;
            }
        }

        void replaceAtI64(int slot, long vi) {
            if (buckets == null) { replaceAtSmallI64(slot, vi); return; }
            if ((sharedFlags & SHARED_ITEM_I64) != 0 || itemI64 == null) detachItemI64();
            itemI64[slot] = vi;
            if (items[slot] != UNBOXED_I64) {
                if ((sharedFlags & SHARED_ITEMS) != 0) detachItems();
                items[slot] = UNBOXED_I64;
            }
        }

        void replaceAt(int slot, Object item) {
            if (item instanceof Long) { replaceAtI64(slot, ((Long) item).longValue()); return; }
            if (buckets == null) { replaceAtSmall(slot, item); return; }
            if ((sharedFlags & SHARED_ITEMS) != 0) detachItems();
            items[slot] = item;
            if (itemI64 != null && (sharedFlags & SHARED_ITEM_I64) == 0) itemI64[slot] = 0L;
        }

        private void removeAtSmall(int slot) {
            if ((sharedFlags & SHARED_ALL) != 0) detachSmall();
            int last = count - 1;
            for (int i = slot; i < last; i++) {
                hashes[i] = hashes[i + 1];
                keys[i] = keys[i + 1];
                keys[i + SMALL_CAP] = keys[i + 1 + SMALL_CAP];
                if (keyI64 != null) keyI64[i] = keyI64[i + 1];
                if (itemI64 != null) itemI64[i] = itemI64[i + 1];
            }
            hashes[last] = 0L;
            keys[last] = null;
            keys[last + SMALL_CAP] = null;
            if (keyI64 != null) keyI64[last] = 0L;
            if (itemI64 != null) itemI64[last] = 0L;
            count = last;
        }

        void removeAt(int slot) {
            if (buckets == null) { removeAtSmall(slot); return; }
            if ((sharedFlags & SHARED_ALL) != 0) detach();
            sharedFlags |= FLAG_REORDERED;
            int[] b = buckets;
            int bi = bucketIdx(hashes[slot], b.length - 1);
            int prev = -1;
            for (int cur = b[bi]; cur >= 0; cur = bucketNext[cur]) {
                if (cur == slot) {
                    if (prev < 0) b[bi] = bucketNext[cur];
                    else bucketNext[prev] = bucketNext[cur];
                    break;
                }
                prev = cur;
            }
            int op = orderPrev[slot];
            int on = orderNext[slot];
            if (op < 0) orderHead = on;
            else orderNext[op] = on;
            if (on < 0) orderTail = op;
            else orderPrev[on] = op;
            if (keyI64 != null) keyI64[slot] = 0L;
            keys[slot] = null;
            if (itemI64 != null) itemI64[slot] = 0L;
            items[slot] = null;
            orderPrev[slot] = -1;
            orderNext[slot] = -1;
            bucketNext[slot] = freeHead;
            freeHead = slot;
            count--;
        }
    }
    static final class KSet { final KTable table; KSet(KTable t) { this.table = t; } }
    static final class KMap { final KTable table; KMap(KTable t) { this.table = t; } }
    static final class KMutable {
        final Object content;
        int version;
        KMutable(Object content) { this.content = content; this.version = 0; }
    }
    static final class KBuilder {
        Object inner;
        boolean frozen;
        KBuilder(Object inner) { this.inner = inner; this.frozen = false; }
    }
    static final class KCell { Object value; KCell(Object v) { this.value = v; } }
    static final class KClosure {
        final int fnId;
        final Object[] caps;
        KClosure(int fnId, Object[] caps) { this.fnId = fnId; this.caps = caps; }
    }
    static final class KEvidence {
        final String name;
        final Object[] deps;
        KEvidence(String name, Object[] deps) { this.name = name; this.deps = deps; }
    }
    static final class KAtomic { Object value; KAtomic(Object v) { this.value = v; } }
    static final class IntRing {
        int[] buf;
        int head;
        int tail;
        int size;
        boolean isEmpty() { return size == 0; }
        void addLast(int v) {
            if (buf == null) {
                buf = new int[4];
            } else if (size == buf.length) {
                int oldCap = buf.length;
                int[] nb = new int[oldCap << 1];
                int first = oldCap - head;
                System.arraycopy(buf, head, nb, 0, first);
                System.arraycopy(buf, 0, nb, first, head);
                buf = nb;
                head = 0;
                tail = oldCap;
            }
            buf[tail] = v;
            tail = (tail + 1) & (buf.length - 1);
            size++;
        }
        int pollFirst() {
            int v = buf[head];
            head = (head + 1) & (buf.length - 1);
            size--;
            return v;
        }
        void removeAll(int id) {
            int n = size;
            for (int i = 0; i < n; i++) {
                int x = pollFirst();
                if (x != id) addLast(x);
            }
        }
    }
    static final class KMutex {
        Object contents;
        boolean locked;
        boolean poisoned;
        final KGuard guard;
        final Cont unlockCont;
        KMutex(Object c) {
            this.contents = c;
            this.guard = new KGuard(this);
            this.unlockCont = new Cont(Cont.UNLOCK, this.guard);
        }
    }
    static final class KGuard { final KMutex mutex; KGuard(KMutex m) { this.mutex = m; } }
    static final class LongRing {
        private long[] data = new long[8];
        private int head;
        int size;

        void add(long v) {
            if (size == data.length) {
                long[] next = new long[size << 1];
                System.arraycopy(data, head, next, 0, size - head);
                System.arraycopy(data, 0, next, size - head, head);
                head = 0;
                data = next;
            }
            data[(head + size) & (data.length - 1)] = v;
            size++;
        }
        long poll() {
            long v = data[head];
            head = (head + 1) & (data.length - 1);
            size--;
            return v;
        }
    }
    static final class KChannel {
        static final Object NULL_MSG = new Object();
        LongRing longs;
        ArrayDeque<Object> msgs;

        void send(Object val) {
            if (msgs == null && val instanceof Long) {
                if (longs == null) longs = new LongRing();
                longs.add((Long) val);
                return;
            }
            // Once a heterogeneous value arrives, all later messages follow it.
            // Any remaining primitive prefix drains first.
            if (msgs == null) msgs = new ArrayDeque<Object>();
            msgs.addLast(val == null ? NULL_MSG : val);
        }
        final IntRing readers = new IntRing();
        boolean closed;
    }
    static final class KTask {
        final int id;
        Object okVal;
        KFailure errVal;
        boolean done;
        boolean joined;
        KTask(int id) { this.id = id; }
    }
    static final class KScope { final int id; KScope(int id) { this.id = id; } }
    static final class KHashState { long hash; KHashState(long h) { this.hash = h; } }
    @SuppressWarnings("serial")
    static final class GuestPanic extends RuntimeException {
        final transient KFailure failure;
        GuestPanic(KFailure failure) { this.failure = failure; }
        @Override public Throwable fillInStackTrace() { return this; }
    }
    static final class IterState {
        final Object recv;
        final int version;
        final ArrayList<Object> items;
        final KClosure cb;
        final ArrayList<Object> mapped; // null for for_each
        int index;
        IterState(Object recv, int version, ArrayList<Object> items, KClosure cb, ArrayList<Object> mapped) {
            this.recv = recv;
            this.version = version;
            this.items = items;
            this.cb = cb;
            this.mapped = mapped;
        }
    }
    static final class ReduceStep {
        final boolean isRight;
        final int lo;
        final int len;
        final Object left;
        ReduceStep(int lo, int len) { this.isRight = true; this.lo = lo; this.len = len; this.left = null; }
        ReduceStep(Object left) { this.isRight = false; this.lo = 0; this.len = 0; this.left = left; }
    }
    static final class ReduceState {
        final ArrayList<Object> items;
        final KClosure cb;
        final ArrayDeque<ReduceStep> pending = new ArrayDeque<ReduceStep>();
        ReduceState(ArrayList<Object> items, KClosure cb) { this.items = items; this.cb = cb; }
    }
    static final class Cont {
        static final int STORE = 0;
        static final int INIT = 1;
        static final int DISCARD = 2;
        static final int UNWIND = 3;
        static final int UNLOCK = 4;
        static final int SCOPE_EXIT = 5;
        static final int NEXT_ITEM = 6;
        static final int REDUCE = 7;
        static final int EQ_PENDING = 8;
        final int kind;
        final Object a;
        final Object b;
        final int flag;
        static final Cont CONT_STORE = new Cont(Cont.STORE);
        static final Cont CONT_DISCARD = new Cont(Cont.DISCARD);
        static final Cont CONT_SCOPE_EXIT = new Cont(Cont.SCOPE_EXIT);
        Cont(int kind) { this(kind, null, null, 0); }
        Cont(int kind, Object a) { this(kind, a, null, 0); }
        Cont(int kind, Object a, Object b, int flag) { this.kind = kind; this.a = a; this.b = b; this.flag = flag; }
    }
    public static final class Frame {
        int fnId;
        int depth;
        Cont after;
        public final Object[] slots;
        public int pc;
        public int dst;
        public int spanId;
        KClosure[] guardCleanups;
        long[] guardHandlers;
        int guardTop;
        Frame(int fnId, int depth, Cont after, int slotCount, int spanId) {
            this.fnId = fnId;
            this.depth = depth;
            this.after = after;
            this.slots = new Object[slotCount];
            this.spanId = spanId;
        }
        void pushDefer(KClosure cb) {
            KClosure[] gc = guardCleanups;
            int t = guardTop;
            if (gc == null) {
                guardCleanups = gc = new KClosure[4];
                guardHandlers = new long[4];
            } else if (t == gc.length) {
                int ncap = gc.length << 1;
                guardCleanups = gc = Arrays.copyOf(gc, ncap);
                guardHandlers = Arrays.copyOf(guardHandlers, ncap);
            }
            gc[t] = cb;
            guardTop = t + 1;
        }
        void pushRecover(int handlerPc, int handlerParamSlot) {
            KClosure[] gc = guardCleanups;
            int t = guardTop;
            if (gc == null) {
                guardCleanups = gc = new KClosure[4];
                guardHandlers = new long[4];
            } else if (t == gc.length) {
                int ncap = gc.length << 1;
                guardCleanups = gc = Arrays.copyOf(gc, ncap);
                guardHandlers = Arrays.copyOf(guardHandlers, ncap);
            }
            gc[t] = null;
            guardHandlers[t] = (((long) handlerPc) << 32) | ((long) handlerParamSlot & 0xffffffffL);
            guardTop = t + 1;
        }
        void clearGuards() {
            int gt = guardTop;
            if (gt > 0) {
                Arrays.fill(guardCleanups, 0, gt, null);
                guardTop = 0;
            }
        }
    }
    static final class Group {
        final int previous;
        final int spanId;
        ArrayList<Integer> children = new ArrayList<Integer>();
        Group(int previous, int spanId) { this.previous = previous; this.spanId = spanId; }
    }
    static final class Drain {
        boolean failed;
        Object okVal;
        KFailure errVal;
        ArrayList<Integer> batch = new ArrayList<Integer>();
        Drain(boolean failed, Object okVal, KFailure errVal) {
            this.failed = failed; this.okVal = okVal; this.errVal = errVal;
        }
    }
    static final class Fiber {
        static final int FRESH = 0;
        static final int RUNNING = 1;
        static final int RECEIVING = 2;
        static final int WOKEN = 3;
        static final int JOINING = 4;
        static final int DRAINING = 5;
        static final int INTERRUPTED = 6;
        static final int FINISHED = 7;
        static final int IO_WAITING = 8;
        final KTask task;
        int status;
        int group;
        final IntRing waiters = new IntRing();
        ArrayList<Frame> stack;
        KFailure pending;
        int generation;
        SelectionKey ioKey;
        int ioOp;
        KClosure freshCb;
        int freshSpan;
        KChannel waitChan;
        Object wokenVal;
        KTask joinTarget;
        Drain drain;
        int drainChild;
        KFailure interruptErr;
        boolean finFailed;
        Object finOk;
        KFailure finErr;
        Fiber(KTask task, int status, int group) {
            this.task = task; this.status = status; this.group = group;
        }
    }
    static final class SchemaInfo {
        final String name;
        final int kind;
        final String[] fields;
        SchemaInfo(String name, int kind, String[] fields) {
            this.name = name; this.kind = kind; this.fields = fields;
        }
    }
    static final class FuncInfo {
        final String name;
        final int[] paramSlots;
        final boolean acceptsCliArgs;
        final int slotCount;
        FuncInfo(String name, int[] paramSlots, boolean acceptsCliArgs, int slotCount) {
            this.name = name; this.paramSlots = paramSlots;
            this.acceptsCliArgs = acceptsCliArgs; this.slotCount = slotCount;
        }
    }
    static final class SpanInfo {
        final String src;
        final int start, stop, line, col;
        SpanInfo(String src, int start, int stop, int line, int col) {
            this.src = src; this.start = start; this.stop = stop; this.line = line; this.col = col;
        }
    }
    final Dispatch dispatch;
    final KeelIo io;
    final HashMap<String, SchemaInfo> schemas;
    final ArrayList<SchemaInfo> schemaById;
    final HashMap<Integer, FuncInfo> funcs;
    FuncInfo[] funcArr;
    int[] fastI64Slot;
    int[] fastF64Slot;
    int[] fastII_ISlot;
    final HashMap<String, Integer> funcByName;
    final HashMap<Integer, SpanInfo> spans;
    final ArrayList<String> constNames;
    final HashMap<String, Integer> constInit;
    final HashMap<String, Object> constCache;
    Object[] constSlots;
    final Set<String> constActive;
    final ArrayList<String> traceLog;
    int entryFnId = 0;
    int entryMode = MODE_EVAL;
    int cliRet = CLI_NONE;
    static final class NetWaiter {
        int inFid = -1; // OP_ACCEPT / OP_CONNECT / OP_READ waiter
        int inGen;
        int inOp;
        long readMax;
        int outFid = -1; // OP_WRITE waiter
        int outGen;
        KBytes writeBuf;
    }
    int currentFiber = 0;
    int nextFiber = 1;
    int nextGroup = 1;
    Fiber[] fiberArr;
    Group[] groupArr;
    long[] readyBuf;
    int readyHead = 0;
    int readyTail = 0;
    int readySize = 0;
    int ioWaitingCount = 0;
    volatile Selector netSelector;
    long[] timerDeadlines;
    int[] timerFids;
    int[] timerGens;
    int timerSize = 0;
    int ctrlKind;
    int ctrlFnId;
    Object[] ctrlArgs;
    int ctrlSpanId;
    int ctrlDepth;
    Cont ctrlAfter;
    Object ctrlVal;
    KFailure ctrlErr;
    ArrayList<Frame> curStack;
    private static final int FRAME_BY_SIZE_LEN = 32;
    final Frame[] frameBySize = new Frame[FRAME_BY_SIZE_LEN];
    Frame[] framePool;
    int framePoolSize = 0;
    Object retVal;
    int invFnId;
    Object[] invArgs;
    int invSpanId;
    int invDepth;
    Cont invAfter;
    KFailure errVal;
    boolean bounded;
    int fuel;
    int maxDepth;
    KFailure fatal;
    String lastHashOwner;
    int lastHashFnId;
    String lastEqOwner;
    int lastEqFnId;
    Frame borrowFrame(int fnId, int depth, Cont after, int slotCount, int spanId) {
        if (slotCount < FRAME_BY_SIZE_LEN) {
            Frame f = frameBySize[slotCount];
            if (f != null) {
                frameBySize[slotCount] = null;
                f.fnId = fnId;
                f.depth = depth;
                f.after = after;
                f.pc = 0;
                f.dst = -1;
                f.spanId = spanId;
                return f;
            }
        }
        return borrowFrameSlow(fnId, depth, after, slotCount, spanId);
    }
    private Frame borrowFrameSlow(int fnId, int depth, Cont after, int slotCount, int spanId) {
        if (framePool != null) {
            for (int i = framePoolSize - 1; i >= 0; i--) {
                Frame f = framePool[i];
                if (f.slots.length == slotCount) {
                    framePool[i] = framePool[--framePoolSize];
                    framePool[framePoolSize] = null;
                    f.fnId = fnId;
                    f.depth = depth;
                    f.after = after;
                    f.pc = 0;
                    f.dst = -1;
                    f.spanId = spanId;
                    return f;
                }
            }
        }
        return new Frame(fnId, depth, after, slotCount, spanId);
    }
    void recycleFrame(Frame f) {
        Object[] s = f.slots;
        int slen = s.length;
        if (slen < FRAME_BY_SIZE_LEN && frameBySize[slen] == null) {
            for (int i = 0; i < slen; i++) s[i] = null;
            f.after = null;
            if (f.guardTop > 0) f.clearGuards();
            frameBySize[slen] = f;
            return;
        }
        recycleFrameSlow(f, s);
    }
    private void recycleFrameSlow(Frame f, Object[] s) {
        if (framePool == null) framePool = new Frame[8];
        if (framePoolSize < framePool.length) {
            Arrays.fill(s, null);
            f.after = null;
            if (f.guardTop > 0) f.clearGuards();
            framePool[framePoolSize++] = f;
        }
    }
    void setCtrlStep() { ctrlKind = CTRL_STEP; }
    void setCtrlParked() { ctrlKind = CTRL_PARKED; }
    void setCtrlAcceptOk(Object v) { ctrlKind = CTRL_ACCEPT_OK; ctrlVal = v; }
    void setCtrlAcceptErr(KFailure e) { ctrlKind = CTRL_ACCEPT_ERR; ctrlErr = e; }
    void setCtrlExitOk(Object v) { ctrlKind = CTRL_EXIT_OK; ctrlVal = v; }
    void setCtrlExitErr(KFailure e) { ctrlKind = CTRL_EXIT_ERR; ctrlErr = e; }
    void setCtrlInvoke(int fnId, Object[] args, int spanId, int depth, Cont after) {
        ctrlKind = CTRL_INVOKE;
        ctrlFnId = fnId;
        ctrlArgs = args;
        ctrlSpanId = spanId;
        ctrlDepth = depth;
        ctrlAfter = after;
    }
    public KeelRt(Dispatch dispatch) {
        this.dispatch = dispatch;
        this.io = new KeelIo();
        this.schemas = new HashMap<String, SchemaInfo>();
        this.schemaById = new ArrayList<SchemaInfo>();
        this.funcs = new HashMap<Integer, FuncInfo>();
        this.funcArr = new FuncInfo[64];
        this.funcByName = new HashMap<String, Integer>();
        this.spans = new HashMap<Integer, SpanInfo>();
        this.constNames = new ArrayList<String>();
        this.constInit = new HashMap<String, Integer>();
        this.constCache = new HashMap<String, Object>();
        this.constActive = new HashSet<String>();
        this.traceLog = new ArrayList<String>();
        this.fiberArr = new Fiber[64];
        this.groupArr = new Group[32];
        this.readyBuf = new long[64];
        this.framePool = new Frame[8];
    }
    KeelRt(KeelRt parent) {
        this.dispatch = parent.dispatch;
        this.io = null;
        this.schemas = parent.schemas;
        this.schemaById = parent.schemaById;
        this.funcs = parent.funcs;
        this.funcArr = parent.funcArr;
        this.fastI64Slot = parent.fastI64Slot;
        this.fastF64Slot = parent.fastF64Slot;
        this.fastII_ISlot = parent.fastII_ISlot;
        this.funcByName = parent.funcByName;
        this.spans = parent.spans;
        this.constNames = parent.constNames;
        this.constInit = parent.constInit;
        this.constCache = parent.constCache;
        this.constSlots = parent.constSlots;
        this.constActive = null;
        this.traceLog = null;
        this.bounded = false;
        this.maxDepth = parent.maxDepth;
    }
    FuncInfo getFunc(int id) {
        FuncInfo[] fa = funcArr;
        return (id >= 0 && id < fa.length) ? fa[id] : funcs.get(Integer.valueOf(id));
    }
    Fiber getFiber(int id) {
        Fiber[] fa = fiberArr;
        return (id >= 0 && id < fa.length) ? fa[id] : null;
    }
    void putFiber(int id, Fiber f) {
        if (id >= fiberArr.length) {
            int ncap = fiberArr.length << 1;
            while (ncap <= id) ncap <<= 1;
            fiberArr = Arrays.copyOf(fiberArr, ncap);
        }
        fiberArr[id] = f;
    }
    Group getGroup(int id) {
        Group[] ga = groupArr;
        return (id >= 0 && id < ga.length) ? ga[id] : null;
    }
    void putGroup(int id, Group g) {
        if (id >= groupArr.length) {
            int ncap = groupArr.length << 1;
            while (ncap <= id) ncap <<= 1;
            groupArr = Arrays.copyOf(groupArr, ncap);
        }
        groupArr[id] = g;
    }
    void readyPush(int fid, int gen) {
        if (readySize == readyBuf.length) {
            int oldCap = readyBuf.length;
            long[] nb = new long[oldCap << 1];
            int first = oldCap - readyHead;
            System.arraycopy(readyBuf, readyHead, nb, 0, first);
            System.arraycopy(readyBuf, 0, nb, first, readyHead);
            readyBuf = nb;
            readyHead = 0;
            readyTail = oldCap;
        }
        readyBuf[readyTail] = (((long) fid) << 32) | ((long) gen & 0xffffffffL);
        readyTail = (readyTail + 1) & (readyBuf.length - 1);
        readySize++;
    }
    long readyPoll() {
        long v = readyBuf[readyHead];
        readyHead = (readyHead + 1) & (readyBuf.length - 1);
        readySize--;
        return v;
    }
    public static void addSchema(KeelRt rt, int id, String name, int kind, String[] fields) {
        SchemaInfo info = new SchemaInfo(name, kind, fields);
        rt.schemas.put(name, info);
        while (rt.schemaById.size() <= id) rt.schemaById.add(null);
        rt.schemaById.set(id, info);
    }
    public static void addConst(KeelRt rt, String name, int initFnId) {
        rt.constNames.add(name);
        rt.constInit.put(name, Integer.valueOf(initFnId));
    }
    public static void addFunc(KeelRt rt, int id, String name, int[] paramSlots, boolean acceptsCliArgs, int slotCount) {
        FuncInfo fi = new FuncInfo(name, paramSlots, acceptsCliArgs, slotCount);
        rt.funcs.put(Integer.valueOf(id), fi);
        if (id >= 0) {
            if (id >= rt.funcArr.length) {
                int ncap = rt.funcArr.length << 1;
                while (ncap <= id) ncap <<= 1;
                rt.funcArr = Arrays.copyOf(rt.funcArr, ncap);
            }
            rt.funcArr[id] = fi;
        }
        rt.funcByName.put(name, Integer.valueOf(id));
    }
    public static void addSpan(KeelRt rt, int id, String src, int start, int stop, int line, int col) {
        rt.spans.put(Integer.valueOf(id), new SpanInfo(src, start, stop, line, col));
    }
    public static void setFastI64(KeelRt rt, int fnId, int slot) {
        if (fnId < 0) return;
        int[] arr = rt.fastI64Slot;
        if (arr == null || fnId >= arr.length) {
            int ncap = arr == null ? 64 : arr.length << 1;
            while (ncap <= fnId) ncap <<= 1;
            int[] na = new int[ncap];
            Arrays.fill(na, -1);
            if (arr != null) System.arraycopy(arr, 0, na, 0, arr.length);
            rt.fastI64Slot = arr = na;
        }
        arr[fnId] = slot;
    }
    public static void setFastF64(KeelRt rt, int fnId, int slot) {
        if (fnId < 0) return;
        int[] arr = rt.fastF64Slot;
        if (arr == null || fnId >= arr.length) {
            int ncap = arr == null ? 64 : arr.length << 1;
            while (ncap <= fnId) ncap <<= 1;
            int[] na = new int[ncap];
            Arrays.fill(na, -1);
            if (arr != null) System.arraycopy(arr, 0, na, 0, arr.length);
            rt.fastF64Slot = arr = na;
        }
        arr[fnId] = slot;
    }
    public static void setFastII_I(KeelRt rt, int fnId, int slot) {
        if (fnId < 0) return;
        int[] arr = rt.fastII_ISlot;
        if (arr == null || fnId >= arr.length) {
            int ncap = arr == null ? 64 : arr.length << 1;
            while (ncap <= fnId) ncap <<= 1;
            int[] na = new int[ncap];
            Arrays.fill(na, -1);
            if (arr != null) System.arraycopy(arr, 0, na, 0, arr.length);
            rt.fastII_ISlot = arr = na;
        }
        arr[fnId] = slot;
    }
    int getFastI64Slot(int fnId) {
        int[] arr = fastI64Slot;
        return (arr != null && fnId >= 0 && fnId < arr.length) ? arr[fnId] : -1;
    }
    int getFastF64Slot(int fnId) {
        int[] arr = fastF64Slot;
        return (arr != null && fnId >= 0 && fnId < arr.length) ? arr[fnId] : -1;
    }
    int getFastII_ISlot(int fnId) {
        int[] arr = fastII_ISlot;
        return (arr != null && fnId >= 0 && fnId < arr.length) ? arr[fnId] : -1;
    }
    public static void setEntry(KeelRt rt, int entryFnId, int entryMode, int cliRet) {
        rt.entryFnId = entryFnId;
        rt.entryMode = entryMode;
        rt.cliRet = cliRet;
    }
    public static Object unit() { return UNIT; }
    public static Object boolVal(int b) { return Boolean.valueOf(b != 0); }
    public static Object intVal(long n) { return Long.valueOf(n); }
    public static Object floatVal(long bits) { return new KFloat(bits); }
    public static Object runeVal(int cp) { return (cp >= 0 && cp < 128) ? ASCII_RUNES[cp] : new KRune(cp); }
    static KBytes emptyBytes() { return EMPTY_KBYTES; }
    static Object none() { return OPT_NONE; }
    static Object some(Object x) { return new KVar1O("Option", "Some", x); }
    static Object someI64(long x) { return new KVar1J("Option", "Some", x); }
    static Object someF64(double x) { return new KVar1D("Option", "Some", Double.doubleToRawLongBits(x)); }
    static Object ok(Object x) { return new KVar1O("Result", "Ok", x); }
    static Object err(Object x) { return new KVar1O("Result", "Err", x); }
    static Object option(Object x) { return x == null ? OPT_NONE : some(x); }
    static KFailure failure(int spanId, String msg) { return new KFailure(msg, EMPTY_STRINGS, EMPTY_INTS, spanId); }
    static void panicAt(int spanId, String msg) { throw new GuestPanic(failure(spanId, msg)); }
    public static void panicOob(int spanId) { panicAt(spanId, "index out of bounds"); }
    static void panicOverflow(int spanId) { panicAt(spanId, "integer overflow"); }
    static long panicOverflowJ(int spanId) { panicAt(spanId, "integer overflow"); return 0L; }
    static void panicDivZero(int spanId) { panicAt(spanId, "division by zero"); }
    static void panicShiftRange(int spanId) { panicAt(spanId, "shift count out of range"); }
    static void panicByteRange(int spanId) { panicAt(spanId, "byte out of range"); }
    static void panicFloatToInt(int spanId) { panicAt(spanId, "float to int out of range"); }
    static void panicOff(long base, long idx, int spanId) {
        if (base >= 0L && idx < 0L) panicOverflow(spanId);
        panicOob(spanId);
    }
    static void panicFrozen() { throw new IllegalStateException("frozen builder"); }
    public static int asBool(Object v) { return ((Boolean) v).booleanValue() ? 1 : 0; }
    public static Object payload(Object v, int idx) { return v instanceof KVar1O ? ((KVar1O) v).a0 : ((KVariant) v).getObj(idx); }
    public static Object cellNew(Object v) { return new KCell(v); }
    public static Object cellGet(Object c) { return ((KCell) c).value; }
    public static Object cellSet(Object c, Object v) { ((KCell) c).value = v; return UNIT; }
    public static Object closureMake(int fnId, Object[] caps) { return new KClosure(fnId, caps); }
    public static Object evidenceMake(String name, Object[] deps) { return new KEvidence(name, deps); }
    public static Object deferPush(Frame f, Object cb) { f.pushDefer((KClosure) cb); return UNIT; }
    public static Object recoverEnter(Frame f, int handlerPc, int handlerParamSlot) { f.pushRecover(handlerPc, handlerParamSlot); return UNIT; }
    public static Object recoverExit(Frame f) { int t = --f.guardTop; f.guardCleanups[t] = null; return UNIT; }
    public static Object trace(KeelRt rt, Object msg) { rt.traceLog.add((String) msg); return UNIT; }
    public static Object refEq(Object a, Object b) { return Boolean.valueOf(a == b); }
    public static long unboxI64(Object v) { return ((Long) v).longValue(); }
    public static double unboxF64(Object v) { return Double.longBitsToDouble(((KFloat) v).bits); }
    public static int unboxBool(Object v) { return ((Boolean) v).booleanValue() ? 1 : 0; }
    public static int unboxRune(Object v) { return ((KRune) v).code; }
    public static Object boxI64(long v) { return Long.valueOf(v); }
    public static Object boxF64(double v) { return new KFloat(Double.doubleToRawLongBits(v)); }
    public static Object boxBool(int v) { return Boolean.valueOf(v != 0); }
    public static Object boxRune(int v) { return (v >= 0 && v < 128) ? ASCII_RUNES[v] : new KRune(v); }
    public static long payloadI64(Object v, int idx) { return v instanceof KVar1J ? ((KVar1J) v).p0 : ((KVariant) v).getI64(idx); }
    public static double payloadF64(Object v, int idx) { return v instanceof KVar1D ? Double.longBitsToDouble(((KVar1D) v).p0) : ((KVariant) v).getF64(idx); }
    public static int payloadBool(Object v, int idx) { return ((Boolean) (v instanceof KVar1O ? ((KVar1O) v).a0 : ((KVariant) v).getObj(idx))).booleanValue() ? 1 : 0; }
    public static int payloadRune(Object v, int idx) { return ((KRune) (v instanceof KVar1O ? ((KVar1O) v).a0 : ((KVariant) v).getObj(idx))).code; }
    public static Object tupleMake2(Object a0, Object a1) { return new KTuple(a0, a1); }
    public static Object tupleMakeJJ(long a0, long a1) { return new KTuple(a0, a1); }
    public static long tupleGetI64(Object t, int idx) { KTuple tup = (KTuple) t; return tup.kind == 2 ? (idx == 0 ? tup.p0 : tup.p1) : tup.getI64(idx); }
    public static double tupleGetF64(Object t, int idx) { return ((KTuple) t).getF64(idx); }

    // ---- Delegators preserving exact KeelRt public bytecode descriptors ----
    static int compareStrings(String a, String b) { return KeelColOps.compareStrings(a, b); }
    public int run(String[] args) { return KeelSchedOps.run(this, args); }
    public static int doReturn(KeelRt rt, Object val) { rt.retVal = val; return ST_RETURN; }
    public static int doPanic(KeelRt rt, Frame f, Object msg, int spanId) { return KeelSchedOps.doPanic(rt, f, msg, spanId); }
    public static int doUnreachable(KeelRt rt, Frame f, int spanId) { return KeelSchedOps.doUnreachable(rt, f, spanId); }
    public static int constGetIdxStep(KeelRt rt, Frame f, int idx, String name, int dst, int nextPc, int spanId) { return KeelSchedOps.constGetIdxStep(rt, f, idx, name, dst, nextPc, spanId); }
    public static int constGet(KeelRt rt, Frame f, String name, int dst, int nextPc, int spanId) { return KeelSchedOps.constGet(rt, f, name, dst, nextPc, spanId); }
    public static int callDirect(KeelRt rt, Frame f, int fnId, Object[] args, int dst, int nextPc, int spanId) { return KeelSchedOps.callDirect(rt, f, fnId, args, dst, nextPc, spanId); }
    public static int callIndirect(KeelRt rt, Frame f, Object[] args, int dst, int nextPc, int spanId) { return KeelSchedOps.callIndirect(rt, f, args, dst, nextPc, spanId); }
    public static int callWitness(KeelRt rt, Frame f, String method, Object[] args, int dst, int nextPc, int spanId) { return KeelSchedOps.callWitness(rt, f, method, args, dst, nextPc, spanId); }
    public static int binaryEq(KeelRt rt, Frame f, int positive, Object a, Object b, int dst, int nextPc, int spanId) { if (a instanceof Long && b instanceof Long) { boolean eq = ((Long) a).longValue() == ((Long) b).longValue(); if (dst >= 0) f.slots[dst] = Boolean.valueOf(eq == (positive != 0)); f.pc = nextPc; f.spanId = spanId; return ST_CONTINUE; } return KeelSchedOps.binaryEq(rt, f, positive, a, b, dst, nextPc, spanId); }
    public static int deferRun(KeelRt rt, Frame f, int dst, int nextPc, int spanId) { return KeelSchedOps.deferRun(rt, f, dst, nextPc, spanId); }
    public static int collectionGet(KeelRt rt, Frame f, Object recv, Object idxObj, int dst, int nextPc, int spanId) { return KeelSchedOps.collectionGet(rt, f, recv, idxObj, dst, nextPc, spanId); }
    public static Object fieldGetLen(int spanId, Object recv) { return KeelSchedOps.fieldGetLen(spanId, recv); }
    public static int collectionOpCall(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelSchedOps.collectionOpCall(rt, f, op, args, dst, nextPc, spanId); }
    public static int builderOpCall(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelSchedOps.builderOpCall(rt, f, op, args, dst, nextPc, spanId); }
    public static int mutexNew(KeelRt rt, Frame f, Object initVal, int dst, int nextPc, int spanId) { return KeelAsyncOps.mutexNew(rt, f, initVal, dst, nextPc, spanId); }
    public static int mutexGet(KeelRt rt, Frame f, Object gObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.mutexGet(rt, f, gObj, dst, nextPc, spanId); }
    public static int mutexSet(KeelRt rt, Frame f, Object gObj, Object val, int dst, int nextPc, int spanId) { return KeelAsyncOps.mutexSet(rt, f, gObj, val, dst, nextPc, spanId); }
    public static int mutexWithLock(KeelRt rt, Frame f, Object mObj, Object cbObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.mutexWithLock(rt, f, mObj, cbObj, dst, nextPc, spanId); }
    public static int mutexOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelAsyncOps.mutexOp(rt, f, op, args, dst, nextPc, spanId); }
    public static int channelNew(KeelRt rt, Frame f, int dst, int nextPc, int spanId) { return KeelAsyncOps.channelNew(rt, f, dst, nextPc, spanId); }
    public static int channelSend(KeelRt rt, Frame f, Object chObj, Object val, int dst, int nextPc, int spanId) { return KeelAsyncOps.channelSend(rt, f, chObj, val, dst, nextPc, spanId); }
    public static int channelRecv(KeelRt rt, Frame f, Object chObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.channelRecv(rt, f, chObj, dst, nextPc, spanId); }
    public static int channelClose(KeelRt rt, Frame f, Object chObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.channelClose(rt, f, chObj, dst, nextPc, spanId); }
    public static int channelOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelAsyncOps.channelOp(rt, f, op, args, dst, nextPc, spanId); }
    public static int taskJoin(KeelRt rt, Frame f, Object hObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.taskJoin(rt, f, hObj, dst, nextPc, spanId); }
    public static int taskCancel(KeelRt rt, Frame f, Object hObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.taskCancel(rt, f, hObj, dst, nextPc, spanId); }
    public static int taskOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelAsyncOps.taskOp(rt, f, op, args, dst, nextPc, spanId); }
    public static int asyncAwait(KeelRt rt, Frame f, Object val, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncAwait(rt, f, val, dst, nextPc, spanId); }
    public static int asyncScope(KeelRt rt, Frame f, Object cbObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncScope(rt, f, cbObj, dst, nextPc, spanId); }
    public static int asyncPool(KeelRt rt, Frame f, Object threadsObj, Object cbObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncPool(rt, f, threadsObj, cbObj, dst, nextPc, spanId); }
    public static int parMap(KeelRt rt, Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.parMap(rt, f, listObj, cbObj, dst, nextPc, spanId); }
    public static int parReduce(KeelRt rt, Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.parReduce(rt, f, listObj, cbObj, dst, nextPc, spanId); }
    public static int ioOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelAsyncOps.ioOp(rt, f, op, args, dst, nextPc, spanId); }
    public static int asyncSleepMs(KeelRt rt, Frame f, Object msObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncSleepMs(rt, f, msObj, dst, nextPc, spanId); }
    public static int asyncTcpRead(KeelRt rt, Frame f, Object handleObj, Object maxObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncTcpRead(rt, f, handleObj, maxObj, dst, nextPc, spanId); }
    public static int asyncTcpWrite(KeelRt rt, Frame f, Object handleObj, Object dataObj, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncTcpWrite(rt, f, handleObj, dataObj, dst, nextPc, spanId); }
    public static int asyncIoOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) { return KeelAsyncOps.asyncIoOp(rt, f, op, args, dst, nextPc, spanId); }
    public static Object bytesFromHex(String hex) { return KeelColOps.bytesFromHex(hex); }
    public static Object bytesConcat(Object aObj, Object bObj) { return KeelColOps.bytesConcat(aObj, bObj); }
    public static void moveEdge(Object[] slots, int[] dsts, int[] srcs) { KeelValOps.moveEdge(slots, dsts, srcs); }
    public static void resetTail(Object[] slots, int[] dsts, int[] srcs) { KeelValOps.resetTail(slots, dsts, srcs); }
    public static int tagIndex(Object v, String[] tags) { return KeelValOps.tagIndex(v, tags); }
    public static Object tupleMake(Object[] args) { return new KTuple(args); }
    public static Object tupleGet(Object t, int idx) { KTuple tup = (KTuple) t; return tup.kind == 1 ? (idx == 0 ? tup.a0 : tup.a1) : tup.getObj(idx); }
    public static Object construct(KeelRt rt, String name, Object[] args) { return KeelValOps.construct(rt, name, args); }
    public static Object fieldGet(int spanId, String name, Object recv) { return KeelValOps.fieldGet(spanId, name, recv); }
    public static Object fieldSet(String name, Object recv, Object val) { return KeelValOps.fieldSet(name, recv, val); }
    public static Object copyRecord(String[] names, Object[] args) { return KeelValOps.copyRecord(names, args); }
    public static Object variant(String owner, String tag, Object[] args) { return KVariant.ofArr(owner, tag, args); }
    public static Object tagIs(Object v, String tag) { String vt = ((KVariant) v).tag; return Boolean.valueOf(vt == tag || vt.equals(tag)); }
    public static Object listMake(Object[] args) { return KeelColOps.listMake(args); }
    public static Object collectionNew(int kind) { return kind == 6 ? new KMutable(new KMap(new KTable())) : (kind == 4 ? new KMutable(new KList(new ArrayList<Object>())) : (kind == 5 ? new KMutable(new KSet(new KTable())) : (kind == 1 ? new KList(new ArrayList<Object>()) : KeelColOps.collectionNew(kind)))); }
    public static Object builderNew(int kind, Object[] args) { return KeelColOps.builderNew(kind, args); }
    public static Object builderFreeze(Object bObj) { KBuilder b = (KBuilder) bObj; if (b.frozen) panicFrozen(); Object x = b.inner; b.frozen = true; b.inner = null; return x instanceof KByteBuilder ? ((KByteBuilder) x).takeBytes() : x; }
    public static Object sliceBorrow(int spanId, Object recv, Object rangeObj) { return KeelColOps.sliceBorrow(spanId, recv, rangeObj); }
    public static Object sliceOp(int spanId, String op, Object[] args) { return KeelColOps.sliceOp(spanId, op, args); }
    public static Object asyncSpawn(KeelRt rt, int spanId, Object cbObj) { return KeelAsyncOps.asyncSpawn(rt, spanId, cbObj); }
    public static Object atomicOp(int spanId, String op, Object[] args) { return KeelAsyncOps.atomicOp(spanId, op, args); }
    public static Object unary(int spanId, String op, Object a) { return KeelScalarSimdOps.unary(spanId, op, a); }
    public static Object binary(int spanId, String op, Object a, Object b) { return KeelScalarSimdOps.binary(spanId, op, a, b); }
    public static Object binAdd(int spanId, Object a, Object b) { return KeelScalarSimdOps.binAdd(spanId, a, b); }
    public static Object binSub(int spanId, Object a, Object b) { return KeelScalarSimdOps.binSub(spanId, a, b); }
    public static Object binMul(int spanId, Object a, Object b) { return KeelScalarSimdOps.binMul(spanId, a, b); }
    public static Object binDiv(int spanId, Object a, Object b) { return KeelScalarSimdOps.binDiv(spanId, a, b); }
    public static Object binRem(int spanId, Object a, Object b) { return KeelScalarSimdOps.binRem(spanId, a, b); }
    public static Object binBitAnd(Object a, Object b) { return KeelScalarSimdOps.binBitAnd(a, b); }
    public static Object binBitOr(Object a, Object b) { return KeelScalarSimdOps.binBitOr(a, b); }
    public static Object binBitXor(Object a, Object b) { return KeelScalarSimdOps.binBitXor(a, b); }
    public static Object binShl(int spanId, Object a, Object b) { return KeelScalarSimdOps.binShl(spanId, a, b); }
    public static Object binShr(int spanId, Object a, Object b) { return KeelScalarSimdOps.binShr(spanId, a, b); }
    public static Object binUshr(int spanId, Object a, Object b) { return KeelScalarSimdOps.binUshr(spanId, a, b); }
    public static Object binLt(int spanId, Object a, Object b) { return KeelScalarSimdOps.binLt(spanId, a, b); }
    public static Object binLe(int spanId, Object a, Object b) { return KeelScalarSimdOps.binLe(spanId, a, b); }
    public static Object binGt(int spanId, Object a, Object b) { return KeelScalarSimdOps.binGt(spanId, a, b); }
    public static Object binGe(int spanId, Object a, Object b) { return KeelScalarSimdOps.binGe(spanId, a, b); }
    public static Object binAnd(Object a, Object b) { return KeelScalarSimdOps.binAnd(a, b); }
    public static Object binOr(Object a, Object b) { return KeelScalarSimdOps.binOr(a, b); }
    public static Object intWrapAdd(Object a, Object b) { return KeelScalarSimdOps.intWrapAdd(a, b); }
    public static Object intWrapSub(Object a, Object b) { return KeelScalarSimdOps.intWrapSub(a, b); }
    public static Object intWrapMul(Object a, Object b) { return KeelScalarSimdOps.intWrapMul(a, b); }
    public static Object intWrapShl(Object a, Object b) { return KeelScalarSimdOps.intWrapShl(a, b); }
    public static Object intWrapShr(Object a, Object b) { return KeelScalarSimdOps.intWrapShr(a, b); }
    public static Object intWrapUshr(Object a, Object b) { return KeelScalarSimdOps.intWrapUshr(a, b); }
    public static Object intToFloat(Object a) { return KeelScalarSimdOps.intToFloat(a); }
    public static Object intOp(int spanId, String op, Object[] args) { return KeelScalarSimdOps.intOp(spanId, op, args); }
    public static Object stringOp(int spanId, String op, Object[] args) { return KeelColOps.stringOp(spanId, op, args); }
    public static Object index(int spanId, Object recvObj, Object sub) { return KeelColOps.index(spanId, recvObj, sub); }
    public static Object simdOp(int spanId, String op, Object[] args) { return KeelScalarSimdOps.simdOp(spanId, op, args); }
    public static int canRunFast(KeelRt rt, Frame f) { return (!rt.bounded && rt.maxDepth > 260 && f.guardTop == 0 && f.depth < 256) ? 1 : 0; }
    public static int canCallDirectFast(KeelRt rt, Frame f) { return (!rt.bounded && rt.maxDepth > 260 && f.depth < 255) ? 1 : 0; }
    public static int frameDepth(Frame f) { return f.depth; }
    public static void checkDepth(KeelRt rt, int depth, int spanId) { if (depth > rt.maxDepth) panicAt(spanId, "stack overflow"); }
    public static Object callSyncBridge(KeelRt rt, int fnId, Object[] args, int spanId, int depth) { return KeelSchedOps.callSyncBridge(rt, fnId, args, spanId, depth); }
    public static Object callIndirectSync(KeelRt rt, Object cloObj, Object[] extraArgs, int spanId, int depth) { KClosure cb = (KClosure) cloObj; return KeelSchedOps.callSyncBridge(rt, cb.fnId, extraArgs.length == 0 ? cb.caps : KeelColOps.concatArrays(cb.caps, extraArgs), spanId, depth); }
    public static long callIndirectII_I(KeelRt rt, Object cloObj, long a, long b, int spanId, int depth) { return KeelSchedOps.callIndirectII_I(rt, cloObj, a, b, spanId, depth); }
    public static Object callWitnessSync(KeelRt rt, int depth, int spanId, String method, Object[] args) { return KeelSchedOps.callWitnessSync(rt, depth, spanId, method, args); }
    public static Object constGetSync(KeelRt rt, String name, int spanId) { return KeelSchedOps.constGetSync(rt, name, spanId); }
    public static Object constGetIdx(KeelRt rt, int idx) { return rt.constSlots[idx]; }
    public static long addI64(long a, long b, int spanId) { long r = a + b; if (((a ^ r) & (b ^ r)) < 0L) panicOverflow(spanId); return r; }
    public static long addPosI64(long a, int k, int spanId) { long r = a + (long) k; if (r < a) panicOverflow(spanId); return r; }
    public static long subI64(long a, long b, int spanId) { long r = a - b; if (((a ^ b) & (a ^ r)) < 0L) panicOverflow(spanId); return r; }
    public static long mulI64(long a, long b, int spanId) { long r = a * b; if (((a | b) >>> 31) != 0L) KeelScalarSimdOps.checkMulSlow(a, b, r, spanId); return r; }
    public static long divI64(long a, long b, int spanId) { return KeelScalarSimdOps.divI64(a, b, spanId); }
    public static long remI64(long a, long b, int spanId) { return KeelScalarSimdOps.remI64(a, b, spanId); }
    public static long negI64(long a, int spanId) { if (a == Long.MIN_VALUE) panicOverflow(spanId); return -a; }
    public static long shlI64(long a, long b, int spanId) { if ((b & ~63L) != 0L) panicShiftRange(spanId); return a << (int) b; }
    public static long shrI64(long a, long b, int spanId) { if ((b & ~63L) != 0L) panicShiftRange(spanId); return a >> (int) b; }
    public static long ushrI64(long a, long b, int spanId) { if ((b & ~63L) != 0L) panicShiftRange(spanId); return a >>> (int) b; }
    public static long f64ToInt(double f, int spanId) { return KeelScalarSimdOps.f64ToInt(f, spanId); }
    public static long f64ToBits(double f) { return Double.doubleToRawLongBits(f); }
    public static double f64FromBits(long bits) { return Double.longBitsToDouble(bits); }
    public static long kbytesLenI64(Object recv) { return (long) ((KBytes) recv).len; }
    public static long klistLenI64(Object recv) { KList l = (KList) recv; return (long) (l.kind == KList.KIND_OBJ ? l.items.size() : l.len); }
    public static long mutListLenI64(Object recv) { KList l = (KList) ((KMutable) recv).content; return (long) (l.kind == KList.KIND_OBJ ? l.items.size() : l.len); }
    public static long colLenI64(Object recv) { return KeelColOps.colLenI64(recv); }
    public static long kbytesGetI64(Object recv, long idx, int spanId) { KBytes b = (KBytes) recv; if (idx < 0L || idx >= (long) b.len) panicOob(spanId); return (long) (b.data[b.start + (int) idx] & 0xff); }
    public static long kbytesGetOffI64(Object recv, long base, int off, int spanId) { return ((KBytes) recv).getU8Off(base, off, spanId); }
    public static long kbytesGetU64LE(Object recv, long off, int spanId) { return ((KBytes) recv).getU64LE(off, spanId); }
    public static long bytesGetI64(Object recv, long idx, int spanId) { return recv instanceof KBytes ? ((KBytes) recv).getU8(idx, spanId) : KeelColOps.bytesGetSlow(recv, idx, spanId); }
    public static long klistGetI64(Object recv, long idx, int spanId) { return ((KList) recv).fastGetI64(idx, spanId); }
    public static long klistGetAtI64(Object recv, int idx, int spanId) { return ((KList) recv).getAtI64(idx, spanId); }
    public static double klistGetF64(Object recv, long idx, int spanId) { return ((KList) recv).fastGetF64(idx, spanId); }
    public static Object klistGetObj(Object recv, long idx, int spanId) { return ((KList) recv).fastGetObj(idx, spanId); }
    public static Object klistGetAtObj(Object recv, int idx, int spanId) { return ((KList) recv).getAtObj(idx, spanId); }
    public static long mutListGetI64(Object recv, long idx, int spanId) { return ((KList) ((KMutable) recv).content).fastGetI64(idx, spanId); }
    public static double mutListGetF64(Object recv, long idx, int spanId) { return ((KList) ((KMutable) recv).content).fastGetF64(idx, spanId); }
    public static Object mutListGetObj(Object recv, long idx, int spanId) { return ((KList) ((KMutable) recv).content).fastGetObj(idx, spanId); }
    public static long listGetI64(Object recv, long idx, int spanId) { return KeelColOps.listGetI64(recv, idx, spanId); }
    public static double listGetF64(Object recv, long idx, int spanId) { return KeelColOps.listGetF64(recv, idx, spanId); }
    public static Object listGetObj(Object recv, long idx, int spanId) { return recv instanceof KList ? ((KList) recv).fastGetObj(idx, spanId) : KeelColOps.listGetObjSlow(recv, idx, spanId); }
    public static void mutListWriteI64(Object recv, long idx, long val, int spanId) { KMutable m = (KMutable) recv; ((KList) m.content).fastSetI64(idx, val, spanId); m.version++; }
    public static void mutListWriteF64(Object recv, long idx, double val, int spanId) { KMutable m = (KMutable) recv; ((KList) m.content).fastSetF64(idx, val, spanId); m.version++; }
    public static void mutListSetI64(Object recv, long idx, long val, int spanId) { KeelColOps.mutListSetI64(recv, idx, val, spanId); }
    public static void mutListSetF64(Object recv, long idx, double val, int spanId) { KeelColOps.mutListSetF64(recv, idx, val, spanId); }
    public static void mutListSetObj(Object recv, long idx, Object val, int spanId) { KeelColOps.mutListSetObj(recv, idx, val, spanId); }
    public static void mutListAddI64(Object recv, long val) { KMutable m = (KMutable) recv; ((KList) m.content).pushI64(val); m.version++; }
    public static void mutListAddF64(Object recv, double val) { KMutable m = (KMutable) recv; ((KList) m.content).pushF64(val); m.version++; }
    public static void mutListAddObj(Object recv, Object val) { KMutable m = (KMutable) recv; KList l = (KList) m.content; if (l.kind == KList.KIND_OBJ) l.items.add(val); else l.pushObj(val); m.version++; }
    public static void listBuilderAddI64(Object recv, long val) { KBuilder b = (KBuilder) recv; if (b.frozen) panicFrozen(); ((KList) b.inner).pushI64(val); }
    public static void listBuilderAddF64(Object recv, double val) { KBuilder b = (KBuilder) recv; if (b.frozen) panicFrozen(); ((KList) b.inner).pushF64(val); }
    public static void listBuilderAddObj(Object recv, Object val) { KBuilder b = (KBuilder) recv; if (b.frozen) panicFrozen(); KList l = (KList) b.inner; if (l.kind == KList.KIND_OBJ) l.items.add(val); else l.pushObj(val); }
    public static void mutListPushI64(Object recv, long val) { KeelColOps.mutListPushI64(recv, val); }
    public static void mutListPushF64(Object recv, double val) { KeelColOps.mutListPushF64(recv, val); }
    public static void mutListPushObj(Object recv, Object val) { KeelColOps.mutListPushObj(recv, val); }
    public static void mutListPopDiscard(Object recv) { KeelColOps.mutListPopDiscard(recv); }
    public static Object mutListPopObj(Object recv) { return KeelColOps.mutListPopObj(recv); }
    public static Object listMakeI64(long[] vals) { return KeelColOps.listMakeI64(vals); }
    public static Object listMakeF64(double[] vals) { return KeelColOps.listMakeF64(vals); }
    public static Object recordGetObj(Object recv, int idx) { return ((KRecord) recv).fields[idx]; }
    public static long recordGetI64(Object recv, int idx) { return ((Long) ((KRecord) recv).fields[idx]).longValue(); }
    public static double recordGetF64(Object recv, int idx) { return Double.longBitsToDouble(((KFloat) ((KRecord) recv).fields[idx]).bits); }
    public static Object classGetObj(Object recv, int idx) { KClass c = (KClass) recv; int m = c.primMask; return (m >= 0 && ((m >>> (idx << 1)) & 3) == 0) ? c.fields[idx] : c.getField(idx); }
    public static long classGetI64(Object recv, int idx) { KClass c = (KClass) recv; int m = c.primMask; return (m >= 0 && ((m >>> (idx << 1)) & 3) == 1) ? c.primBits[idx] : c.getFieldI64(idx); }
    public static double classGetF64(Object recv, int idx) { return ((KClass) recv).getFieldF64(idx); }
    public static void classSetObj(Object recv, int idx, Object val) { ((KClass) recv).setFieldObj(idx, val); }
    public static void classSetI64(Object recv, int idx, long val) { KClass c = (KClass) recv; int m = c.primMask; if (m >= 0 && ((m >>> (idx << 1)) & 3) == 1) c.primBits[idx] = val; else c.setFieldI64(idx, val); }
    public static void classSetF64(Object recv, int idx, double val) { ((KClass) recv).setFieldF64(idx, val); }
    public static Object fieldGetIdx(Object recv, int idx) { return KeelColOps.fieldGetIdx(recv, idx); }
    public static long fieldGetIdxI64(Object recv, int idx) { return KeelColOps.fieldGetIdxI64(recv, idx); }
    public static double fieldGetIdxF64(Object recv, int idx) { return KeelColOps.fieldGetIdxF64(recv, idx); }
    public static void fieldSetIdx(Object recv, int idx, Object val) { KeelColOps.fieldSetIdx(recv, idx, val); }
    public static void fieldSetIdxI64(Object recv, int idx, long val) { KeelColOps.fieldSetIdxI64(recv, idx, val); }
    public static void fieldSetIdxF64(Object recv, int idx, double val) { KeelColOps.fieldSetIdxF64(recv, idx, val); }
    public static int tagIsBool(Object v, String tag) { String vt = ((KVariant) v).tag; return (vt == tag || vt.equals(tag)) ? 1 : 0; }
    public static String variantTag(Object v) { return ((KVariant) v).tag; }
    public static int strTagEq(Object a, String b) { return (a == b || ((String) a).equals(b)) ? 1 : 0; }
    public static int muxIdx(long idx, int limit) { int m = (int) ((idx >> 63) | (((long) (limit - 1) - idx) >> 63)); return ((int) idx & ~m) | (limit & m); }
    public static Object variant0Key(String owner, String tag, String key) { KVariant v = KeelValOps.ZERO_VARIANTS.get(key); return v != null ? v : KeelColOps.variant0Key(owner, tag, key); }
    public static Object variant0(String owner, String tag) { return KeelColOps.variant0(owner, tag); }
    public static KList localListNewI64() { return KList.newI64(8); }
    public static KList localListNewF64() { return KList.newF64(8); }
    public static long klistI64Get(KList l, long idx, int spanId) { if (idx < 0L || idx >= (long) l.len) panicOob(spanId); return l.i64[(int) idx]; }
    public static void klistI64Set(KList l, long idx, long val, int spanId) { if (idx < 0L || idx >= (long) l.len) panicOob(spanId); l.i64[(int) idx] = val; }
    public static void klistI64Add(KList l, long val) { l.pushI64(val); }
    public static long klistI64Len(KList l) { return (long) l.len; }
    public static long klistI64PopUnchecked(KList l) { return l.i64[--l.len]; }
    public static double klistF64Get(KList l, long idx, int spanId) { if (idx < 0L || idx >= (long) l.len) panicOob(spanId); return l.f64[(int) idx]; }
    public static void klistF64Set(KList l, long idx, double val, int spanId) { if (idx < 0L || idx >= (long) l.len) panicOob(spanId); l.f64[(int) idx] = val; }
    public static void klistF64Add(KList l, double val) { l.pushF64(val); }
    public static long klistF64Len(KList l) { return (long) l.len; }
    public static double klistF64PopUnchecked(KList l) { return l.f64[--l.len]; }
    public static Object klistCopy(KList l) { return l.copy(); }
    public static Object klistPopObj(KList l) { return KeelColOps.klistPopObj(l); }
    public static Object klistGetOptObj(KList l, long idx) { return KeelColOps.klistGetOptObj(l, idx); }
    public static int klistHasIdx(KList l, long idx) { return (idx >= 0L && idx < (long) l.len) ? 1 : 0; }
    public static int klistNonEmpty(KList l) { return l.len > 0 ? 1 : 0; }
    public static Object listGetOrNull(Object recv, long idx) { return KeelColOps.listGetOrNull(recv, idx); }
    public static Object mutListPopOrNull(Object recv) { return KeelColOps.mutListPopOrNull(recv); }
    public static int listHasIdx(Object recv, long idx) { return KeelColOps.listHasIdx(recv, idx); }
    public static int mutListNonEmpty(Object recv) { return KeelColOps.mutListNonEmpty(recv); }
    public static long mutListPopUncheckedI64(Object recv) { return KeelColOps.mutListPopUncheckedI64(recv); }
    public static double simdSqrtF64(double d) { return Math.sqrt(d); }
    public static double simdMinF64(double a, double b) { return KeelScalarSimdOps.simdMinF64(a, b); }
    public static double simdMaxF64(double a, double b) { return KeelScalarSimdOps.simdMaxF64(a, b); }
    public static double simdAbsF64(double a) { return Double.longBitsToDouble(Double.doubleToRawLongBits(a) & SIGN_MASK); }
    public static long simdSelectI64(long lo, long hi, long idx) { return idx == 0L ? lo : hi; }
    public static double simdSelectF64(double lo, double hi, long idx) { return idx == 0L ? lo : hi; }
    public static long simdLoadLoI64(Object recv, long off, int spanId) { return ((KBytes) recv).getU64LE(off, spanId); }
    public static long simdLoadHiI64(Object recv, long off) { KBytes b = (KBytes) recv; return (long) LE_LONG.get(b.data, b.start + (int) off + 8); }
    public static Object simdPackI64x2(long lo, long hi) { return new KSimd(2, lo, hi); }
    public static Object simdPackF64x2(double lo, double hi) { return new KSimd(3, Double.doubleToRawLongBits(lo), Double.doubleToRawLongBits(hi)); }
    public static long simdUnpackLoI64(Object v) { return ((KSimd) v).lo; }
    public static long simdUnpackHiI64(Object v) { return ((KSimd) v).hi; }
    public static double simdUnpackLoF64(Object v) { return Double.longBitsToDouble(((KSimd) v).lo); }
    public static double simdUnpackHiF64(Object v) { return Double.longBitsToDouble(((KSimd) v).hi); }
    public static long simdU8x16Splat(long b) { return (b & 0xffL) * 0x0101010101010101L; }
    public static long simdU8x16Add(long a, long b) { return KeelScalarSimdOps.simdU8x16Add(a, b); }
    public static long simdU8x16Sub(long a, long b) { return KeelScalarSimdOps.simdU8x16Sub(a, b); }
    public static long simdU8x16SatAdd(long a, long b) { return KeelScalarSimdOps.simdU8x16SatAdd(a, b); }
    public static long simdU8x16SatSub(long a, long b) { return KeelScalarSimdOps.simdU8x16SatSub(a, b); }
    public static long simdU8x16SumU64(long lo, long hi) { return KeelScalarSimdOps.simdU8x16SumU64(lo, hi); }
    public static Object variant1(String owner, String tag, Object a0) { return new KVar1O(owner, tag, a0); }
    public static Object variant1I64(String owner, String tag, long a0) { return new KVar1J(owner, tag, a0); }
    public static Object variant1F64(String owner, String tag, double a0) { return new KVar1D(owner, tag, Double.doubleToRawLongBits(a0)); }
    public static Object variant2(String owner, String tag, Object a0, Object a1) { return new KVar2O(owner, tag, a0, a1); }
    public static Object variant3(String owner, String tag, Object a0, Object a1, Object a2) { return KVariant.of3(owner, tag, a0, a1, a2); }
    public static Object variantOOJ(String owner, String tag, Object a0, Object a1, long a2) { return new KVarOOJ(owner, tag, a0, a1, a2); }
    public static Object constructIdx(KeelRt rt, int schemaId, Object[] args) { return KeelValOps.constructIdx(rt, schemaId, args); }
    public static Object constructIdx1(KeelRt rt, int schemaId, Object a0) { return KeelValOps.constructIdx1(rt, schemaId, a0); }
    public static Object constructIdx2(KeelRt rt, int schemaId, Object a0, Object a1) { return KeelValOps.constructIdx2(rt, schemaId, a0, a1); }
    public static Object constructIdx3(KeelRt rt, int schemaId, Object a0, Object a1, Object a2) { return KeelValOps.constructIdx3(rt, schemaId, a0, a1, a2); }
    public static Object builderNewSimple(int kind) { return kind == 0 ? new KBuilder(new KByteBuilder()) : (kind == 1 ? new KBuilder(new KList(new ArrayList<Object>())) : (kind == 3 ? new KBuilder(new KMap(new KTable())) : KeelColOps.builderNew(kind, EMPTY_OBJS))); }
    public static void byteBuilderPushByte(Object bObj, long byteVal, int spanId) { if ((byteVal & ~255L) != 0L) panicByteRange(spanId); KBuilder b = (KBuilder) bObj; if (b.frozen) panicFrozen(); ((KByteBuilder) b.inner).fastPush((byte) byteVal); }
    public static void checkByteRange(long byteVal, int spanId) { if ((byteVal & ~255L) != 0L) panicByteRange(spanId); }
    public static void byteBuilderPushU64LE(Object bObj, long word) { KeelColOps.byteBuilderPushU64LE(bObj, word); }
    public static boolean byteBuilderTryPush8(Object bObj, long b0, long b1, long b2, long b3, long b4, long b5, long b6, long b7) { return KeelColOps.byteBuilderTryPush8(bObj, b0, b1, b2, b3, b4, b5, b6, b7); }
    public static void byteBuilderSetByte(Object bObj, long idx, long byteVal, int spanId) { KeelColOps.byteBuilderSetByte(bObj, idx, byteVal, spanId); }
    public static void byteBuilderPushString(Object bObj, Object sObj) { KeelColOps.byteBuilderPushString(bObj, sObj); }
    public static void byteBuilderPushSlice(Object bObj, Object sliceObj) { KeelColOps.byteBuilderPushSlice(bObj, sliceObj); }
    public static Object strEmptyBytes() { return EMPTY_KBYTES; }
    public static Object utf8View(Object source) { String s = source instanceof String ? (String) source : (String) KeelColOps.unwrapContents(source); return s.length() <= 256 ? KeelIo.encodeUtf8(s) : KeelColOps.utf8ViewLarge(s); }
    public static long utf8Len(Object view) { return view instanceof byte[] ? (long) ((byte[]) view).length : KeelColOps.utf8LenSlow(view); }
    public static long utf8At(Object view, long index, int spanId) { if (view instanceof byte[]) { byte[] b = (byte[]) view; if (index < 0L || index >= (long) b.length) panicOob(spanId); return (long) (b[(int) index] & 0xff); } return KeelColOps.utf8AtSlow(view, index, spanId); }
    public static Object strToBytes(Object sObj) { return KeelColOps.strToBytes(sObj); }
    public static long strByteLen(Object sObj) { return KeelColOps.strByteLen(sObj); }
    public static Object strConcat(Object aObj, Object bObj) { return ((String) aObj).concat((String) bObj); }
    public static Object strRunes(Object sObj) { return KeelColOps.strRunes(sObj); }
    public static long strRuneLen(Object sObj) { return KeelColOps.strRuneLen(sObj); }
    public static Object strRuneSpans(Object sObj) { return KeelColOps.strRuneSpans(sObj); }
    public static Object bytesToStrResult(Object bObj) { return KeelColOps.bytesToStrResult(bObj); }
    public static Object showI64(long v) { return Long.toString(v); }
    public static Object showF64(double v) { return KeelValOps.showF64(v); }
    public static Object showBool(int v) { return v != 0 ? "true" : "false"; }
    public static Object showRune(int cp) { return KeelValOps.showRune(cp); }
    public static Object showObj(Object v) { return KeelValOps.showObj(v); }
    public static void hashWriteInt(Object hsObj, long v) { KHashState hs = (KHashState) hsObj; hs.hash = KeelValOps.fnvWriteInt(hs.hash, v); }
    public static void hashWriteBytes(Object hsObj, Object bObj) { KeelValOps.hashWriteBytes(hsObj, bObj); }
    public static Object listGetOptObj(Object recv, long idx) { return KeelColOps.listGetOptObj(recv, idx); }
    public static Object listJoin(Object recv, Object sepObj) { return KeelColOps.listJoin(recv, sepObj); }
    public static Object colSnapshot(Object recv) { Object c = recv instanceof KMutable ? ((KMutable) recv).content : KeelColOps.unwrapContents(recv); return c instanceof KMap ? new KMap(((KMap) c).table.snapshot()) : (c instanceof KList ? ((KList) c).copy() : new KSet(((KSet) c).table.snapshot())); }
    public static Object mapEntries(Object recv) { Object c = recv instanceof KMap ? recv : KeelColOps.unwrapContents(recv); return KeelColOps.tableEntries(((KMap) c).table); }
    public static Object mapInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) { if (key instanceof Long) return KeelColOps.mapInsertSyncI64(rt, depth, spanId, rawRecv, ((Long) key).longValue(), val); if (key instanceof String) return KeelColOps.mapInsertSyncStr(rawRecv, (String) key, val); return KeelColOps.mapInsertSyncObj(rt, depth, spanId, rawRecv, key, val); }
    public static void mapInsertDiscard(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) { if (key instanceof Long) { KeelColOps.mapInsertDiscardI64(rt, depth, spanId, rawRecv, ((Long) key).longValue(), val); return; } if (key instanceof String) { KeelColOps.mapInsertDiscardStr(rawRecv, (String) key, val); return; } KeelColOps.mapInsertDiscardObj(rt, depth, spanId, rawRecv, key, val); }
    public static int setInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) { KTable t = ((KSet) KeelColOps.unwrapContents(rawRecv)).table; long h = KeelValOps.hashValue(rt, spanId, depth, FNV_OFFSET, key); if (KeelValOps.tableLookup(rt, spanId, depth, t, h, key) >= 0) return 0; t.add(h, key, UNIT); if (rawRecv instanceof KMutable) ((KMutable) rawRecv).version++; return 1; }
    public static Object mapGetSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) { if (key instanceof Long) return KeelColOps.mapGetI64(rt, depth, spanId, rawRecv, ((Long) key).longValue()); if (key instanceof String) return KeelColOps.mapGetStr(rawRecv, (String) key); return KeelColOps.mapGetObj(rt, depth, spanId, rawRecv, key); }
    public static int colContainsSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) { Object c = KeelColOps.unwrapContents(rawRecv); KTable t = c instanceof KSet ? ((KSet) c).table : ((KMap) c).table; long h = KeelValOps.hashValue(rt, spanId, depth, FNV_OFFSET, key); return KeelValOps.tableLookup(rt, spanId, depth, t, h, key) >= 0 ? 1 : 0; }
    public static Object mapRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) { if (key instanceof Long) return KeelColOps.mapRemoveI64(rt, depth, spanId, rawRecv, ((Long) key).longValue()); if (key instanceof String) return KeelColOps.mapRemoveStr(rawRecv, (String) key); return KeelColOps.mapRemoveObj(rt, depth, spanId, rawRecv, key); }
    public static int setRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) { return KeelColOps.setRemoveSync(rt, depth, spanId, rawRecv, key); }
    public static long wrappingDivI64(long x, long y, int spanId) { return KeelScalarSimdOps.wrappingDivI64(x, y, spanId); }
    public static long wrappingRemI64(long x, long y, int spanId) { return KeelScalarSimdOps.wrappingRemI64(x, y, spanId); }
    public static long satNegI64(long x) { return KeelScalarSimdOps.satNegI64(x); }
    public static long satAddI64(long x, long y) { return KeelScalarSimdOps.satAddI64(x, y); }
    public static long satSubI64(long x, long y) { return KeelScalarSimdOps.satSubI64(x, y); }
    public static long satMulI64(long x, long y) { return KeelScalarSimdOps.satMulI64(x, y); }
    public static long satDivI64(long x, long y, int spanId) { return KeelScalarSimdOps.satDivI64(x, y, spanId); }
    public static Object checkedNegOpt(long x) { return KeelScalarSimdOps.checkedNegOpt(x); }
    public static Object checkedAddOpt(long x, long y) { return KeelScalarSimdOps.checkedAddOpt(x, y); }
    public static Object checkedSubOpt(long x, long y) { return KeelScalarSimdOps.checkedSubOpt(x, y); }
    public static Object checkedMulOpt(long x, long y) { return KeelScalarSimdOps.checkedMulOpt(x, y); }
    public static Object checkedDivOpt(long x, long y) { return KeelScalarSimdOps.checkedDivOpt(x, y); }
    public static Object checkedRemOpt(long x, long y) { return KeelScalarSimdOps.checkedRemOpt(x, y); }
    public static Object checkedShlOpt(long x, long y) { return KeelScalarSimdOps.checkedShlOpt(x, y); }
    public static Object checkedShrOpt(long x, long y) { return KeelScalarSimdOps.checkedShrOpt(x, y); }
    public static Object checkedUshrOpt(long x, long y) { return KeelScalarSimdOps.checkedUshrOpt(x, y); }
    public static Object makeRange(long start, long stop, int incl) { return KeelScalarSimdOps.makeRange(start, stop, incl); }
    public static int strCmp(Object a, Object b) { return KeelValOps.strCmp(a, b); }
    public static int eqSync(KeelRt rt, int depth, int spanId, Object a, Object b) { return KeelValOps.eqSync(rt, depth, spanId, a, b); }
    public static void panicMsg(int spanId, Object msg) { KeelValOps.panicMsg(spanId, msg); }
    public static Object collectionMemberSync(KeelRt rt, int depth, int spanId, String op, Object[] args) { return KeelColOps.collectionMemberSync(rt, depth, spanId, op, args); }
}
