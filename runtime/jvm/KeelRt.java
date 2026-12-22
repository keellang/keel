import java.io.ByteArrayOutputStream;
import java.math.BigInteger;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

/**
 * Self-contained Keel Core v0.3 runtime for JVM & Android ART (D8).
 * Compiled with `javac --release 8 -g:none` — zero invokedynamic, zero reflection,
 * zero platform threads, deterministic cooperative FIFO scheduler.
 */
public final class KeelRt {
    public interface Dispatch {
        int call(int fnId, KeelRt rt, Frame frame, int pc);
    }

    public static final int ST_STEP = 0;
    public static final int ST_RETURN = 1;

    static final int MODE_EVAL = 0;
    static final int MODE_CLI = 1;
    static final int CLI_NONE = -1;
    static final int CLI_UNIT = 0;
    static final int CLI_INT = 1;
    static final int CLI_RESULT = 2;

    static final int DEFAULT_MAX_DEPTH = 4096;
    static final int CTFE_MAX_DEPTH = 64;
    static final int CTFE_MAX_FUEL = 10000;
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
    static final Object[] EMPTY_OBJS = new Object[0];
    public static final KVariant OPT_NONE = KVariant.of0("Option", "None");
    static final KRune[] ASCII_RUNES = new KRune[128];
    static {
        for (int i = 0; i < 128; i++) ASCII_RUNES[i] = new KRune(i);
    }

    // ---- Value representation ----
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
        static int getI32LE(byte[] d, int p) {
            return (d[p] & 0xff) | ((d[p + 1] & 0xff) << 8) | ((d[p + 2] & 0xff) << 16) | (d[p + 3] << 24);
        }
        int checkIdx8(long off, int spanId) {
            if (off < 0L || off > (long) len - 8L) panicOob(spanId);
            return start + (int) off;
        }
        long getU64LE(long off, int spanId) {
            int p = checkIdx8(off, spanId);
            byte[] d = data;
            return ((long) getI32LE(d, p) & 0xffffffffL) | ((long) getI32LE(d, p + 4) << 32);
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
        byte[] buf = new byte[16];
        int len = 0;
        void ensure(int extra) {
            int need = len + extra;
            if (need <= buf.length) return;
            int cap = buf.length * 2;
            if (cap < need) cap = need;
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
        private KTuple(long x0, long x1) {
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
    static final class KVariant {
        // pKind: 0 = objects only (a0..a2 when arity <= 3, items[] when arity > 3)
        //        1..3 = slot (pKind - 1) is unboxed long in p0
        //        4..6 = slot (pKind - 4) is unboxed double raw bits in p0
        final String owner;
        final String tag;
        final int arity;
        final byte pKind;
        final long p0;
        final Object a0;
        final Object a1;
        final Object a2;
        final Object[] items;
        private KVariant(String owner, String tag, int arity, byte pKind, long p0,
                         Object a0, Object a1, Object a2, Object[] items) {
            this.owner = owner;
            this.tag = tag;
            this.arity = arity;
            this.pKind = pKind;
            this.p0 = p0;
            this.a0 = a0;
            this.a1 = a1;
            this.a2 = a2;
            this.items = items;
        }
        KVariant(String owner, String tag, Object[] arr) {
            this.owner = owner;
            this.tag = tag;
            int n = arr.length;
            this.arity = n;
            this.pKind = 0;
            this.p0 = 0L;
            if (n == 0) {
                this.a0 = null; this.a1 = null; this.a2 = null; this.items = null;
            } else if (n == 1) {
                this.a0 = arr[0]; this.a1 = null; this.a2 = null; this.items = null;
            } else if (n == 2) {
                this.a0 = arr[0]; this.a1 = arr[1]; this.a2 = null; this.items = null;
            } else if (n == 3) {
                this.a0 = arr[0]; this.a1 = arr[1]; this.a2 = arr[2]; this.items = null;
            } else {
                this.a0 = null; this.a1 = null; this.a2 = null; this.items = arr;
            }
        }
        static KVariant of0(String owner, String tag) {
            return new KVariant(owner, tag, 0, (byte) 0, 0L, null, null, null, null);
        }
        static KVariant of1(String owner, String tag, Object x0) {
            return new KVariant(owner, tag, 1, (byte) 0, 0L, x0, null, null, null);
        }
        static KVariant of1J(String owner, String tag, long x0) {
            return new KVariant(owner, tag, 1, (byte) 1, x0, null, null, null, null);
        }
        static KVariant of1D(String owner, String tag, double x0) {
            return new KVariant(owner, tag, 1, (byte) 4, Double.doubleToRawLongBits(x0), null, null, null, null);
        }
        static KVariant of2(String owner, String tag, Object x0, Object x1) {
            return new KVariant(owner, tag, 2, (byte) 0, 0L, x0, x1, null, null);
        }
        static KVariant of3(String owner, String tag, Object x0, Object x1, Object x2) {
            return new KVariant(owner, tag, 3, (byte) 0, 0L, x0, x1, x2, null);
        }
        static KVariant ofOOJ(String owner, String tag, Object x0, Object x1, long x2) {
            return new KVariant(owner, tag, 3, (byte) 3, x2, x0, x1, null, null);
        }
        Object getObj(int idx) {
            if (pKind >= 1 && pKind <= 3 && (pKind - 1) == idx) return Long.valueOf(p0);
            if (pKind >= 4 && pKind <= 6 && (pKind - 4) == idx) return new KFloat(p0);
            if (items != null) return items[idx];
            return idx == 0 ? a0 : (idx == 1 ? a1 : a2);
        }
        long getI64(int idx) {
            if (pKind >= 1 && pKind <= 3 && (pKind - 1) == idx) return p0;
            return ((Long) getObj(idx)).longValue();
        }
        double getF64(int idx) {
            if (pKind >= 4 && pKind <= 6 && (pKind - 4) == idx) return Double.longBitsToDouble(p0);
            return Double.longBitsToDouble(((KFloat) getObj(idx)).bits);
        }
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
        long[] primBits;
        byte[] primKinds;
        KClass(String owner, String[] fieldNames, Object[] fields) {
            this.owner = owner;
            this.fieldNames = fieldNames;
            this.fields = fields;
            long[] pb = null;
            byte[] pk = null;
            for (int i = 0; i < fields.length; i++) {
                Object v = fields[i];
                if (v instanceof Long) {
                    if (pk == null) { pb = new long[fields.length]; pk = new byte[fields.length]; }
                    pb[i] = ((Long) v).longValue();
                    pk[i] = 1;
                    fields[i] = null;
                } else if (v instanceof KFloat) {
                    if (pk == null) { pb = new long[fields.length]; pk = new byte[fields.length]; }
                    pb[i] = ((KFloat) v).bits;
                    pk[i] = 2;
                    fields[i] = null;
                }
            }
            this.primBits = pb;
            this.primKinds = pk;
        }
        private Object getFieldSlow(int i) {
            byte k = primKinds[i];
            if (k == 1) return Long.valueOf(primBits[i]);
            if (k == 2) return new KFloat(primBits[i]);
            return fields[i];
        }
        Object getField(int i) {
            return (primKinds != null && primKinds[i] != 0) ? getFieldSlow(i) : fields[i];
        }
        private long getFieldI64Slow(int i) {
            return ((Long) fields[i]).longValue();
        }
        long getFieldI64(int i) {
            return (primKinds != null && primKinds[i] == 1) ? primBits[i] : getFieldI64Slow(i);
        }
        private double getFieldF64Slow(int i) {
            return Double.longBitsToDouble(((KFloat) fields[i]).bits);
        }
        double getFieldF64(int i) {
            return (primKinds != null && primKinds[i] == 2) ? Double.longBitsToDouble(primBits[i]) : getFieldF64Slow(i);
        }
        void setFieldObj(int i, Object v) {
            if (primKinds != null) primKinds[i] = 0;
            fields[i] = v;
        }
        private void setFieldI64Slow(int i, long v) {
            if (primKinds == null) {
                primBits = new long[fields.length];
                primKinds = new byte[fields.length];
            }
            primBits[i] = v;
            primKinds[i] = 1;
            fields[i] = null;
        }
        void setFieldI64(int i, long v) {
            if (primKinds != null && primKinds[i] == 1) { primBits[i] = v; return; }
            setFieldI64Slow(i, v);
        }
        private void setFieldF64Slow(int i, double v) {
            if (primKinds == null) {
                primBits = new long[fields.length];
                primKinds = new byte[fields.length];
            }
            primBits[i] = Double.doubleToRawLongBits(v);
            primKinds[i] = 2;
            fields[i] = null;
        }
        void setFieldF64(int i, double v) {
            if (primKinds != null && primKinds[i] == 2) { primBits[i] = Double.doubleToRawLongBits(v); return; }
            setFieldF64Slow(i, v);
        }
    }
    static final class KList {
        static final int KIND_OBJ = 0;
        static final int KIND_I64 = 1;
        static final int KIND_F64 = 2;
        int kind;
        ArrayList<Object> items;
        long[] i64;
        double[] f64;
        int len;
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
            return getObj(checkIndex(spanId, size(), idx));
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
            return getI64(checkIndex(spanId, size(), idx));
        }
        long fastGetI64(long idx, int spanId) {
            return kind == KIND_I64 ? i64[checkLen(idx, spanId)] : slowGetI64(idx, spanId);
        }
        long getAtI64(int idx, int spanId) {
            return (kind == KIND_I64 && idx < len) ? i64[idx] : slowGetI64((long) idx, spanId);
        }
        private double slowGetF64(long idx, int spanId) {
            return getF64(checkIndex(spanId, size(), idx));
        }
        double fastGetF64(long idx, int spanId) {
            return kind == KIND_F64 ? f64[checkLen(idx, spanId)] : slowGetF64(idx, spanId);
        }
        private void slowSetI64(long idx, long v, int spanId) {
            setI64(checkIndex(spanId, size(), idx), v);
        }
        void fastSetI64(long idx, long v, int spanId) {
            if (kind == KIND_I64) { i64[checkLen(idx, spanId)] = v; return; }
            slowSetI64(idx, v, spanId);
        }
        private void slowSetF64(long idx, double v, int spanId) {
            setF64(checkIndex(spanId, size(), idx), v);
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
    static final class KEntry {
        final long hash;
        final Object key;
        Object item;
        KEntry next;
        KEntry(long hash, Object key, Object item, KEntry next) {
            this.hash = hash;
            this.key = key;
            this.item = item;
            this.next = next;
        }
    }
    static final class KTable {
        final ArrayList<KEntry> ordered;
        KEntry[] buckets;
        KTable() {
            this.ordered = new ArrayList<KEntry>(4);
        }
        KTable(int cap) {
            this.ordered = new ArrayList<KEntry>(cap > 4 ? cap : 4);
            if (cap > 0) {
                int bcap = 8;
                while (bcap < cap) bcap <<= 1;
                this.buckets = new KEntry[bcap];
            }
        }
        private static int bucketIdx(long h, int mask) {
            return ((int) (h ^ (h >>> 32))) & mask;
        }
        KTable copy() {
            int n = ordered.size();
            KTable out = new KTable(n);
            for (int i = 0; i < n; i++) {
                KEntry e = ordered.get(i);
                out.add(e.hash, e.key, e.item);
            }
            return out;
        }
        void add(long h, Object k, Object v) {
            if (buckets == null) {
                buckets = new KEntry[8];
            } else if (ordered.size() >= buckets.length) {
                int newCap = buckets.length << 1;
                KEntry[] ntab = new KEntry[newCap];
                int nmask = newCap - 1;
                int n = ordered.size();
                for (int i = 0; i < n; i++) {
                    KEntry cur = ordered.get(i);
                    int bi = bucketIdx(cur.hash, nmask);
                    cur.next = ntab[bi];
                    ntab[bi] = cur;
                }
                buckets = ntab;
            }
            int slot = bucketIdx(h, buckets.length - 1);
            KEntry e = new KEntry(h, k, v, buckets[slot]);
            buckets[slot] = e;
            ordered.add(e);
        }
        void remove(KEntry e) {
            if (buckets != null) {
                int slot = bucketIdx(e.hash, buckets.length - 1);
                KEntry prev = null;
                for (KEntry cur = buckets[slot]; cur != null; cur = cur.next) {
                    if (cur == e) {
                        if (prev == null) buckets[slot] = cur.next;
                        else prev.next = cur.next;
                        break;
                    }
                    prev = cur;
                }
            }
            for (int i = 0; i < ordered.size(); i++) {
                if (ordered.get(i) == e) { ordered.remove(i); break; }
            }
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
    static final class KMutex {
        Object contents;
        boolean locked;
        boolean poisoned;
        KMutex(Object c) { this.contents = c; }
    }
    static final class KGuard { final KMutex mutex; KGuard(KMutex m) { this.mutex = m; } }
    static final class KChannel {
        final ArrayDeque<Object> msgs = new ArrayDeque<Object>();
        final ArrayDeque<Integer> readers = new ArrayDeque<Integer>();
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

    // ---- Frame & Control ----
    static final class GuardEntry {
        final KClosure cleanup;
        final int handlerPc;
        final int handlerParamSlot;
        GuardEntry(KClosure cleanup, int handlerPc, int handlerParamSlot) {
            this.cleanup = cleanup;
            this.handlerPc = handlerPc;
            this.handlerParamSlot = handlerParamSlot;
        }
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
        Cont(int kind) { this(kind, null, null, 0); }
        Cont(int kind, Object a) { this(kind, a, null, 0); }
        Cont(int kind, Object a, Object b, int flag) { this.kind = kind; this.a = a; this.b = b; this.flag = flag; }
    }
    public static final class Frame {
        final int fnId;
        final int depth;
        final Cont after;
        public final Object[] slots;
        public int pc;
        public int dst;
        public int spanId;
        final ArrayDeque<GuardEntry> guards = new ArrayDeque<GuardEntry>();
        Frame(int fnId, int depth, Cont after, int slotCount, int spanId) {
            this.fnId = fnId;
            this.depth = depth;
            this.after = after;
            this.slots = new Object[slotCount];
            this.spanId = spanId;
        }
    }
    static final class Ctrl {
        static final int STEP = 0;
        static final int ACCEPT_OK = 1;
        static final int ACCEPT_ERR = 2;
        static final int EXIT_OK = 3;
        static final int EXIT_ERR = 4;
        static final int INVOKE = 5;
        static final int PARKED = 6;
        int kind;
        int fnId;
        Object[] args;
        int spanId;
        int depth;
        Cont after;
        Object val;
        KFailure err;
        Ctrl(int kind) { this.kind = kind; }
        static Ctrl acceptOk(Object v) { Ctrl c = new Ctrl(ACCEPT_OK); c.val = v; return c; }
        static Ctrl acceptErr(KFailure e) { Ctrl c = new Ctrl(ACCEPT_ERR); c.err = e; return c; }
        static Ctrl exitOk(Object v) { Ctrl c = new Ctrl(EXIT_OK); c.val = v; return c; }
        static Ctrl exitErr(KFailure e) { Ctrl c = new Ctrl(EXIT_ERR); c.err = e; return c; }
        static Ctrl invoke(int fnId, Object[] args, int spanId, int depth, Cont after) {
            Ctrl c = new Ctrl(INVOKE);
            c.fnId = fnId;
            c.args = args;
            c.spanId = spanId;
            c.depth = depth;
            c.after = after;
            return c;
        }
    }

    // ---- Scheduler ----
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
        final KTask task;
        int status;
        int group;
        final ArrayDeque<Integer> waiters = new ArrayDeque<Integer>();
        KFailure pending;
        int generation;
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

    // ---- Program Metadata ----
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

    // ---- Runtime state ----
    final Dispatch dispatch;
    final KeelIo io = new KeelIo();
    final HashMap<String, SchemaInfo> schemas = new HashMap<String, SchemaInfo>();
    final ArrayList<SchemaInfo> schemaById = new ArrayList<SchemaInfo>();
    final HashMap<Integer, FuncInfo> funcs = new HashMap<Integer, FuncInfo>();
    final HashMap<String, Integer> funcByName = new HashMap<String, Integer>();
    final HashMap<Integer, SpanInfo> spans = new HashMap<Integer, SpanInfo>();
    final ArrayList<String> constNames = new ArrayList<String>();
    final HashMap<String, Integer> constInit = new HashMap<String, Integer>();
    final HashMap<String, Object> constCache = new HashMap<String, Object>();
    Object[] constSlots;
    final Set<String> constActive = new HashSet<String>();
    final ArrayList<String> traceLog = new ArrayList<String>();

    int entryFnId = 0;
    int entryMode = MODE_EVAL;
    int cliRet = CLI_NONE;

    // Scheduler state
    int currentFiber = 0;
    int nextFiber = 1;
    int nextGroup = 1;
    final HashMap<Integer, Fiber> fibers = new HashMap<Integer, Fiber>();
    final HashMap<Integer, Group> groups = new HashMap<Integer, Group>();
    final ArrayDeque<long[]> ready = new ArrayDeque<long[]>();

    // Execution control state
    Ctrl nextCtrl;
    Object retVal;
    boolean bounded;
    int fuel;
    int maxDepth;
    KFailure fatal;

    public KeelRt(Dispatch dispatch) {
        this.dispatch = dispatch;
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
        rt.funcByName.put(name, Integer.valueOf(id));
    }
    public static void addSpan(KeelRt rt, int id, String src, int start, int stop, int line, int col) {
        rt.spans.put(Integer.valueOf(id), new SpanInfo(src, start, stop, line, col));
    }
    public static void setEntry(KeelRt rt, int entryFnId, int entryMode, int cliRet) {
        rt.entryFnId = entryFnId;
        rt.entryMode = entryMode;
        rt.cliRet = cliRet;
    }

    // ---- Entrypoint ----
    public int run(String[] args) {
        String envDepth = System.getenv("KEEL_RT_MAX_CALL_DEPTH");
        int depthLimit = DEFAULT_MAX_DEPTH;
        if (envDepth != null && !envDepth.isEmpty()) {
            try {
                int parsed = Integer.parseInt(envDepth.trim());
                if (parsed > 0) depthLimit = parsed;
            } catch (NumberFormatException ignored) {}
        }

        // Evaluate all top-level constants in topological/source order under CTFE bounds.
        for (int i = 0; i < constNames.size(); i++) {
            String cname = constNames.get(i);
            if (!constCache.containsKey(cname)) {
                int initFn = constInit.get(cname).intValue();
                KFailure err = evalInitializer(initFn, cname);
                if (err != null) {
                    System.err.println("E_CTFE: " + err.primary);
                    return 1;
                }
            }
        }
        constSlots = new Object[constNames.size()];
        for (int i = 0; i < constNames.size(); i++) {
            constSlots[i] = constCache.get(constNames.get(i));
        }

        bounded = false;
        maxDepth = depthLimit;
        fatal = null;
        groups.put(Integer.valueOf(0), new Group(0, 0));
        fibers.put(Integer.valueOf(0), new Fiber(new KTask(0), Fiber.RUNNING, 0));

        HashMap<Integer, ArrayList<Frame>> stacks = new HashMap<Integer, ArrayList<Frame>>();
        ArrayList<Frame> stack = new ArrayList<Frame>();
        stacks.put(Integer.valueOf(0), stack);
        boolean draining = false;

        FuncInfo entryInfo = funcs.get(Integer.valueOf(entryFnId));
        Object[] entryArgs = EMPTY_OBJS;
        if (entryInfo != null && entryInfo.acceptsCliArgs) {
            ArrayList<Object> argList = new ArrayList<Object>(args.length);
            for (int i = 0; i < args.length; i++) argList.add(args[i]);
            entryArgs = new Object[] { new KList(argList) };
        }
        Ctrl next = Ctrl.invoke(entryFnId, entryArgs, 0, 1, new Cont(Cont.STORE));
        boolean runFailed = false;
        Object runOk = UNIT;
        KFailure runErr = null;

        while (true) {
            Ctrl ev = drive(stack, next);
            boolean switchTask = false;
            if (ev.kind == Ctrl.PARKED) {
                switchTask = true;
            } else if (ev.kind == Ctrl.EXIT_OK || ev.kind == Ctrl.EXIT_ERR) {
                boolean isErr = ev.kind == Ctrl.EXIT_ERR;
                if (currentFiber == 0 && !draining) {
                    draining = true;
                    Ctrl act = leaveScope(isErr, ev.val, ev.err);
                    if (act.kind == Ctrl.ACCEPT_OK) finishFiber(0, false, act.val, null);
                    else if (act.kind == Ctrl.ACCEPT_ERR) finishFiber(0, true, null, act.err);
                } else {
                    stacks.remove(Integer.valueOf(currentFiber));
                    finishFiber(currentFiber, isErr, ev.val, ev.err);
                }
                switchTask = true;
            } else {
                throw new IllegalStateException("unexpected control escaped drive: " + ev.kind);
            }
            while (switchTask) {
                Fiber root = fibers.get(Integer.valueOf(0));
                if (root.status == Fiber.FINISHED) {
                    runFailed = root.finFailed;
                    runOk = root.finOk;
                    runErr = root.finErr;
                    break;
                }
                if (ready.isEmpty()) {
                    KFailure dl = new KFailure("async deadlock: no runnable tasks", new String[0], new int[0], groups.get(Integer.valueOf(0)).spanId);
                    if (root.status == Fiber.RUNNING || root.status == Fiber.INTERRUPTED) {
                        runFailed = true;
                        runErr = dl;
                        break;
                    }
                    interrupt(0, dl);
                }
                long[] item = ready.pollFirst();
                int fid = (int) item[0];
                int gen = (int) item[1];
                Fiber f = fibers.get(Integer.valueOf(fid));
                if (f == null || gen != f.generation || f.status == Fiber.FINISHED) continue;
                currentFiber = fid;
                int st = f.status;
                f.status = Fiber.RUNNING;
                if (st == Fiber.FRESH) {
                    stack = new ArrayList<Frame>();
                    stacks.put(Integer.valueOf(fid), stack);
                    next = Ctrl.invoke(f.freshCb.fnId, f.freshCb.caps, f.freshSpan, 1, new Cont(Cont.STORE));
                    switchTask = false;
                } else if (st == Fiber.WOKEN) {
                    stack = stacks.get(Integer.valueOf(fid));
                    next = Ctrl.acceptOk(f.wokenVal);
                    switchTask = false;
                } else if (st == Fiber.JOINING) {
                    stack = stacks.get(Integer.valueOf(fid));
                    next = Ctrl.acceptOk(joined(f.joinTarget));
                    switchTask = false;
                } else if (st == Fiber.DRAINING) {
                    Ctrl act = drainScope(f.drain);
                    if (act.kind == Ctrl.PARKED) continue;
                    stack = stacks.get(Integer.valueOf(fid));
                    next = act;
                    switchTask = false;
                } else if (st == Fiber.INTERRUPTED) {
                    if (f.drain == null) {
                        stack = stacks.get(Integer.valueOf(fid));
                        next = Ctrl.acceptErr(f.interruptErr);
                        switchTask = false;
                    } else {
                        addFailure(f.drain, f.interruptErr);
                        int child = f.drain.batch.get(f.drain.batch.size() - 1).intValue();
                        interrupt(child, failure(groups.get(Integer.valueOf(f.group)).spanId, "cancelled"));
                        Ctrl act = drainScope(f.drain);
                        if (act.kind == Ctrl.PARKED) continue;
                        stack = stacks.get(Integer.valueOf(fid));
                        next = act;
                        switchTask = false;
                    }
                } else {
                    throw new IllegalStateException("bad wake status: " + st);
                }
            }
            if (fibers.get(Integer.valueOf(0)).status == Fiber.FINISHED || (ready.isEmpty() && runFailed)) {
                break;
            }
        }

        if (fatal != null) {
            System.err.println("E_RUNTIME: " + fatal.primary);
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
        if (entryMode == MODE_CLI && cliRet != CLI_NONE) {
            if (cliRet == CLI_UNIT) return 0;
            if (cliRet == CLI_INT) {
                long n = ((Long) runOk).longValue();
                if (n == 0L) return 0;
                int code = (int) (n & 0xffL);
                return code == 0 ? 1 : code;
            }
            if (cliRet == CLI_RESULT && runOk instanceof KVariant) {
                KVariant v = (KVariant) runOk;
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
        for (int i = 0; i < traceLog.size(); i++) {
            if (i > 0) tr.append(", ");
            appendQuoted(tr, KeelIo.encodeUtf8(traceLog.get(i)));
        }
        System.out.print("value: " + showValue(runOk) + "\ntrace: [" + tr.toString() + "]\n");
        System.out.flush();
        return 0;
    }

    private KFailure evalInitializer(int fnId, String name) {
        boolean prevBounded = bounded;
        int prevFuel = fuel;
        int prevMaxDepth = maxDepth;
        KFailure prevFatal = fatal;
        bounded = true;
        fuel = CTFE_MAX_FUEL;
        maxDepth = CTFE_MAX_DEPTH;
        fatal = null;
        constActive.add(name);
        ArrayList<Frame> stack = new ArrayList<Frame>();
        Ctrl res = drive(stack, Ctrl.invoke(fnId, EMPTY_OBJS, 0, 1, new Cont(Cont.STORE)));
        constActive.remove(name);
        KFailure outErr = null;
        if (res.kind == Ctrl.EXIT_OK) {
            constCache.put(name, res.val);
        } else if (res.kind == Ctrl.EXIT_ERR) {
            if (fatal != null) outErr = res.err;
            else outErr = failure(res.err.spanId, "constant " + name + " panicked: " + res.err.primary);
        } else {
            outErr = failure(0, "suspended initializer");
        }
        bounded = prevBounded;
        fuel = prevFuel;
        maxDepth = prevMaxDepth;
        fatal = prevFatal;
        return outErr;
    }

    private Ctrl drive(ArrayList<Frame> stack, Ctrl initial) {
        Ctrl next = initial;
        while (true) {
            if (fatal != null) return Ctrl.exitErr(fatal);
            int kind = next.kind;
            if (kind == Ctrl.INVOKE) {
                if (next.depth > maxDepth) {
                    if (bounded) {
                        fatal = failure(next.spanId, "constant evaluation call depth budget exceeded");
                        return Ctrl.exitErr(fatal);
                    }
                    KFailure err = failure(next.spanId, "stack overflow");
                    if (stack.isEmpty()) return Ctrl.exitErr(err);
                    next = resume(stack.get(stack.size() - 1), next.after, true, null, err);
                    continue;
                }
                FuncInfo fi = funcs.get(Integer.valueOf(next.fnId));
                if (fi == null) {
                    fatal = failure(next.spanId, "unknown function id " + next.fnId);
                    return Ctrl.exitErr(fatal);
                }
                if (next.args.length != fi.paramSlots.length) {
                    fatal = failure(next.spanId, "wrong number of arguments for " + fi.name);
                    return Ctrl.exitErr(fatal);
                }
                Frame f = new Frame(next.fnId, next.depth, next.after, fi.slotCount, next.spanId);
                for (int i = 0; i < next.args.length; i++) f.slots[fi.paramSlots[i]] = next.args[i];
                stack.add(f);
                next = new Ctrl(Ctrl.STEP);
            } else if (kind == Ctrl.STEP) {
                Frame f = stack.get(stack.size() - 1);
                if (bounded) {
                    if (fuel <= 0) {
                        fatal = failure(f.spanId, "constant evaluation step budget exceeded");
                        return Ctrl.exitErr(fatal);
                    }
                    fuel--;
                }
                nextCtrl = null;
                int st;
                try {
                    st = dispatch.call(f.fnId, this, f, f.pc);
                } catch (GuestPanic gp) {
                    next = unwindFrame(f, gp.failure);
                    continue;
                }
                if (st == ST_RETURN) {
                    next = Ctrl.exitOk(retVal);
                } else if (nextCtrl != null) {
                    next = nextCtrl;
                    nextCtrl = null;
                } else {
                    throw new IllegalStateException("step method returned ST_STEP without setting nextCtrl");
                }
            } else if (kind == Ctrl.ACCEPT_OK || kind == Ctrl.ACCEPT_ERR) {
                if (stack.isEmpty()) {
                    return kind == Ctrl.ACCEPT_OK ? Ctrl.exitOk(next.val) : Ctrl.exitErr(next.err);
                }
                Frame f = stack.get(stack.size() - 1);
                if (kind == Ctrl.ACCEPT_OK) {
                    if (f.dst >= 0) f.slots[f.dst] = next.val;
                    next = new Ctrl(Ctrl.STEP);
                } else {
                    next = unwindFrame(f, next.err);
                }
            } else if (kind == Ctrl.EXIT_OK || kind == Ctrl.EXIT_ERR) {
                Frame f = stack.remove(stack.size() - 1);
                if (stack.isEmpty()) return next;
                next = resume(stack.get(stack.size() - 1), f.after, kind == Ctrl.EXIT_ERR, next.val, next.err);
            } else if (kind == Ctrl.PARKED) {
                return next;
            }
        }
    }

    private Ctrl unwindFrame(Frame f, KFailure err) {
        if (f.guards.isEmpty()) return Ctrl.exitErr(err);
        GuardEntry g = f.guards.pop();
        if (g.cleanup != null) {
            return Ctrl.invoke(g.cleanup.fnId, g.cleanup.caps, err.spanId, f.depth, new Cont(Cont.UNWIND, err));
        }
        f.pc = g.handlerPc;
        f.dst = g.handlerParamSlot;
        return Ctrl.acceptOk(err);
    }

    private Ctrl resume(Frame f, Cont after, boolean failed, Object val, KFailure err) {
        switch (after.kind) {
            case Cont.STORE:
                return failed ? Ctrl.acceptErr(err) : Ctrl.acceptOk(val);
            case Cont.INIT: {
                String name = (String) after.a;
                constActive.remove(name);
                if (!failed) constCache.put(name, val);
                return failed ? Ctrl.acceptErr(err) : Ctrl.acceptOk(val);
            }
            case Cont.DISCARD:
                return failed ? Ctrl.acceptErr(err) : Ctrl.acceptOk(UNIT);
            case Cont.UNWIND: {
                KFailure primary = (KFailure) after.a;
                KFailure combined = failed ? primary.withSuppressed(err) : primary;
                return unwindFrame(f, combined);
            }
            case Cont.UNLOCK: {
                KGuard g = (KGuard) after.a;
                g.mutex.locked = false;
                if (failed) g.mutex.poisoned = true;
                return failed ? Ctrl.acceptErr(err) : Ctrl.acceptOk(val);
            }
            case Cont.SCOPE_EXIT:
                return leaveScope(failed, val, err);
            case Cont.NEXT_ITEM: {
                if (failed) return Ctrl.acceptErr(err);
                IterState it = (IterState) after.a;
                if (colVersion(it.recv) != it.version) {
                    return Ctrl.acceptErr(failure(f.spanId, "collection modified during iteration"));
                }
                if (it.mapped != null) it.mapped.add(val);
                it.index++;
                return advanceIter(f, it);
            }
            case Cont.REDUCE: {
                if (failed) return Ctrl.acceptErr(err);
                return reduceDeliver(f, (ReduceState) after.a, val);
            }
            default:
                throw new IllegalStateException("unknown continuation: " + after.kind);
        }
    }

    private Ctrl advanceIter(Frame f, IterState it) {
        if (it.index == it.items.size()) {
            return Ctrl.acceptOk(it.mapped == null ? UNIT : new KList(it.mapped));
        }
        Object item = it.items.get(it.index);
        return Ctrl.invoke(it.cb.fnId, concatArgs(it.cb.caps, item), f.spanId, f.depth + 1, new Cont(Cont.NEXT_ITEM, it));
    }

    private Ctrl reduceStep(Frame f, ReduceState rs, int start, int count) {
        int i = start;
        int len = count;
        while (len > 1) {
            int n = len / 2;
            rs.pending.push(new ReduceStep(i + n, len - n));
            len = n;
        }
        return reduceDeliver(f, rs, rs.items.get(i));
    }

    private Ctrl reduceDeliver(Frame f, ReduceState rs, Object val) {
        if (rs.pending.isEmpty()) return Ctrl.acceptOk(some(val));
        ReduceStep s = rs.pending.pop();
        if (s.isRight) {
            rs.pending.push(new ReduceStep(val));
            return reduceStep(f, rs, s.lo, s.len);
        }
        return Ctrl.invoke(rs.cb.fnId, concatArgs2(rs.cb.caps, s.left, val), f.spanId, f.depth + 1, new Cont(Cont.REDUCE, rs));
    }

    private Object applyPure(int spanId, int depth, KClosure cb, Object[] args) {
        ArrayList<Frame> stack = new ArrayList<Frame>();
        Ctrl res = drive(stack, Ctrl.invoke(cb.fnId, concatArrays(cb.caps, args), spanId, depth + 1, new Cont(Cont.STORE)));
        if (res.kind == Ctrl.EXIT_OK) return res.val;
        if (res.kind == Ctrl.EXIT_ERR) throw new GuestPanic(res.err);
        throw new IllegalStateException("suspended pure callback");
    }

    // ---- Scheduler helpers ----
    private void enqueue(int id) {
        Fiber f = fibers.get(Integer.valueOf(id));
        f.generation++;
        ready.addLast(new long[] { (long) id, (long) f.generation });
    }
    private void finishFiber(int id, boolean failed, Object okVal, KFailure errVal) {
        Fiber f = fibers.get(Integer.valueOf(id));
        f.task.done = true;
        f.task.okVal = okVal;
        f.task.errVal = errVal;
        f.finFailed = failed;
        f.finOk = okVal;
        f.finErr = errVal;
        f.status = Fiber.FINISHED;
        while (!f.waiters.isEmpty()) enqueue(f.waiters.pollFirst().intValue());
    }
    private void unregister(ArrayDeque<Integer> q, int id) {
        int n = q.size();
        for (int i = 0; i < n; i++) {
            Integer x = q.pollFirst();
            if (x.intValue() != id) q.addLast(x);
        }
    }
    private void interrupt(int id, KFailure reason) {
        Fiber f = fibers.get(Integer.valueOf(id));
        if (f == null || f.status == Fiber.FINISHED) return;
        if (f.status == Fiber.FRESH) {
            finishFiber(id, true, null, reason);
            return;
        }
        if (f.status == Fiber.RUNNING || f.status == Fiber.INTERRUPTED) {
            f.pending = reason;
            return;
        }
        Drain d = null;
        if (f.status == Fiber.RECEIVING) {
            unregister(f.waitChan.readers, id);
            f.waitChan = null;
        } else if (f.status == Fiber.JOINING) {
            Fiber tf = fibers.get(Integer.valueOf(f.joinTarget.id));
            if (tf != null) unregister(tf.waiters, id);
            f.joinTarget = null;
        } else if (f.status == Fiber.DRAINING) {
            Fiber cf = fibers.get(Integer.valueOf(f.drainChild));
            if (cf != null) unregister(cf.waiters, id);
            d = f.drain;
        }
        f.drain = d;
        f.interruptErr = reason;
        f.status = Fiber.INTERRUPTED;
        enqueue(id);
    }
    private Ctrl suspend(int status) {
        Fiber f = fibers.get(Integer.valueOf(currentFiber));
        f.status = status;
        if (status == Fiber.WOKEN) enqueue(currentFiber);
        if (f.pending != null) {
            KFailure p = f.pending;
            f.pending = null;
            interrupt(currentFiber, p);
        }
        return new Ctrl(Ctrl.PARKED);
    }
    private void addFailure(Drain d, KFailure reason) {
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
            d.errVal = new KFailure(em[0], tailM, tailS, es[0]);
        } else {
            int n = d.errVal.supMsgs.length;
            String[] nm = Arrays.copyOf(d.errVal.supMsgs, n + em.length);
            int[] ns = Arrays.copyOf(d.errVal.supSpans, n + es.length);
            System.arraycopy(em, 0, nm, n, em.length);
            System.arraycopy(es, 0, ns, n, es.length);
            d.errVal = new KFailure(d.errVal.primary, nm, ns, d.errVal.spanId);
        }
    }
    private Ctrl leaveScope(boolean failed, Object okVal, KFailure errVal) {
        return drainScope(new Drain(failed, okVal, errVal));
    }
    private Ctrl drainScope(Drain d) {
        Fiber owner = fibers.get(Integer.valueOf(currentFiber));
        int gid = owner.group;
        Group g = groups.get(Integer.valueOf(gid));
        while (!d.batch.isEmpty() || !g.children.isEmpty()) {
            if (d.batch.isEmpty()) {
                d.batch = g.children;
                g.children = new ArrayList<Integer>();
                for (int i = d.batch.size() - 1; i >= 0; i--) {
                    interrupt(d.batch.get(i).intValue(), failure(g.spanId, "cancelled"));
                }
            }
            int lastIdx = d.batch.size() - 1;
            int id = d.batch.get(lastIdx).intValue();
            Fiber child = fibers.get(Integer.valueOf(id));
            if (child == null) {
                d.batch.remove(lastIdx);
            } else if (child.status == Fiber.FINISHED) {
                if (child.finFailed && !child.task.joined) addFailure(d, child.finErr);
                fibers.remove(Integer.valueOf(id));
                d.batch.remove(lastIdx);
            } else {
                child.waiters.addLast(Integer.valueOf(currentFiber));
                owner.drain = d;
                owner.drainChild = id;
                return suspend(Fiber.DRAINING);
            }
        }
        owner.group = g.previous;
        if (gid != 0) groups.remove(Integer.valueOf(gid));
        return d.failed ? Ctrl.acceptErr(d.errVal) : Ctrl.acceptOk(d.okVal);
    }
    private static Object joined(KTask h) {
        h.joined = true;
        return h.errVal != null ? err(h.errVal) : ok(h.okVal);
    }

    // ---- Step-returning runtime entrypoints called by generated bytecode ----
    private static int hand(KeelRt rt, Frame f, int dst, int nextPc, int spanId, Ctrl c) {
        f.dst = dst;
        f.pc = nextPc;
        f.spanId = spanId;
        rt.nextCtrl = c;
        return ST_STEP;
    }
    public static int doReturn(KeelRt rt, Object val) {
        rt.retVal = val;
        return ST_RETURN;
    }
    public static int doPanic(KeelRt rt, Frame f, Object msg, int spanId) {
        f.spanId = spanId;
        rt.nextCtrl = Ctrl.acceptErr(failure(spanId, (String) msg));
        return ST_STEP;
    }
    public static int doUnreachable(KeelRt rt, Frame f, int spanId) {
        throw new IllegalStateException("unreachable terminator at span " + spanId);
    }
    public static int constGet(KeelRt rt, Frame f, String name, int dst, int nextPc, int spanId) {
        Object cached = rt.constCache.get(name);
        if (cached != null) {
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(cached));
        }
        if (!rt.bounded) {
            rt.fatal = failure(spanId, "missing constant " + name);
            return hand(rt, f, dst, nextPc, spanId, Ctrl.exitErr(rt.fatal));
        }
        if (!rt.constActive.add(name)) {
            rt.fatal = failure(spanId, "cyclic constant " + name);
            return hand(rt, f, dst, nextPc, spanId, Ctrl.exitErr(rt.fatal));
        }
        int initFn = rt.constInit.get(name).intValue();
        return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(initFn, EMPTY_OBJS, spanId, f.depth + 1, new Cont(Cont.INIT, name)));
    }
    public static int callDirect(KeelRt rt, Frame f, int fnId, Object[] args, int dst, int nextPc, int spanId) {
        return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(fnId, args, spanId, f.depth + 1, new Cont(Cont.STORE)));
    }
    public static int callIndirect(KeelRt rt, Frame f, Object[] args, int dst, int nextPc, int spanId) {
        KClosure cb = (KClosure) args[0];
        Object[] callArgs = concatArrays(cb.caps, Arrays.copyOfRange(args, 1, args.length));
        return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(cb.fnId, callArgs, spanId, f.depth + 1, new Cont(Cont.STORE)));
    }
    public static int callWitness(KeelRt rt, Frame f, String method, Object[] args, int dst, int nextPc, int spanId) {
        KEvidence ev = (KEvidence) args[0];
        String target = ev.name + "." + method;
        Integer tid = rt.funcByName.get(target);
        if (tid != null) {
            Object[] callArgs = concatArrays(ev.deps, Arrays.copyOfRange(args, 1, args.length));
            return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(tid.intValue(), callArgs, spanId, f.depth + 1, new Cont(Cont.STORE)));
        }
        if ("show".equals(method)) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(scalarString(args[1])));
        if ("eq".equals(method)) return binaryEq(rt, f, 1, args[1], args[2], dst, nextPc, spanId, true);
        if ("hash".equals(method)) {
            KHashState hs = (KHashState) args[2];
            hs.hash = rt.hashValue(spanId, f.depth, hs.hash, args[1]);
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(UNIT));
        }
        throw new IllegalStateException("unknown witness method: " + target);
    }
    public static int binaryEq(KeelRt rt, Frame f, int positive, Object a, Object b, int dst, int nextPc, int spanId) {
        return binaryEq(rt, f, positive, a, b, dst, nextPc, spanId, false);
    }
    private static int binaryEq(KeelRt rt, Frame f, int positive, Object a, Object b, int dst, int nextPc, int spanId, boolean asKey) {
        boolean eq = rt.compareValue(spanId, f.depth, asKey, a, b);
        return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(Boolean.valueOf(eq == (positive != 0))));
    }
    public static int deferRun(KeelRt rt, Frame f, int dst, int nextPc, int spanId) {
        GuardEntry g = f.guards.pop();
        return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(g.cleanup.fnId, g.cleanup.caps, spanId, f.depth, new Cont(Cont.DISCARD)));
    }
    public static int collectionOpCall(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if (("map".equals(op) || "for_each".equals(op)) && args.length == 2) {
            Object recv = args[0];
            KList list = (KList) unwrapContents(recv);
            KClosure cb = (KClosure) args[1];
            ArrayList<Object> mapped = "map".equals(op) ? new ArrayList<Object>() : null;
            IterState it = new IterState(recv, colVersion(recv), list.boxed(), cb, mapped);
            return hand(rt, f, dst, nextPc, spanId, rt.advanceIter(f, it));
        }
        Object res = rt.collectionMember(spanId, f.depth, op, args);
        return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(res));
    }
    public static int builderOpCall(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        Object res = rt.collectionMember(spanId, f.depth, op, args);
        return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(res));
    }
    public static int mutexOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("new".equals(op)) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(new KMutex(args[0])));
        if ("get".equals(op)) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(((KGuard) args[0]).mutex.contents));
        if ("set".equals(op)) {
            ((KGuard) args[0]).mutex.contents = args[1];
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(UNIT));
        }
        if ("with_lock".equals(op)) {
            KMutex m = (KMutex) args[0];
            if (m.poisoned) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptErr(failure(spanId, "mutex poisoned")));
            if (m.locked) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptErr(failure(spanId, "mutex already locked")));
            m.locked = true;
            KGuard g = new KGuard(m);
            KClosure cb = (KClosure) args[1];
            return hand(rt, f, dst, nextPc, spanId,
                Ctrl.invoke(cb.fnId, concatArgs(cb.caps, g), spanId, f.depth + 1, new Cont(Cont.UNLOCK, g)));
        }
        throw new IllegalStateException("unknown mutex op: " + op);
    }
    public static int channelOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if ("new".equals(op)) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(new KChannel()));
        KChannel ch = (KChannel) args[0];
        if ("send".equals(op)) {
            if (ch.closed) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptErr(failure(spanId, "send on closed channel")));
            if (!ch.readers.isEmpty()) {
                int reader = ch.readers.pollFirst().intValue();
                Fiber rf = rt.fibers.get(Integer.valueOf(reader));
                rf.wokenVal = some(args[1]);
                rf.status = Fiber.WOKEN;
                rt.enqueue(reader);
            } else {
                ch.msgs.addLast(args[1]);
            }
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(UNIT));
        }
        if ("recv".equals(op)) {
            if (!ch.msgs.isEmpty()) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(some(ch.msgs.pollFirst())));
            if (ch.closed) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(none()));
            ch.readers.addLast(Integer.valueOf(rt.currentFiber));
            Fiber cf = rt.fibers.get(Integer.valueOf(rt.currentFiber));
            cf.waitChan = ch;
            return hand(rt, f, dst, nextPc, spanId, rt.suspend(Fiber.RECEIVING));
        }
        if ("close".equals(op)) {
            ch.closed = true;
            while (!ch.readers.isEmpty()) {
                int reader = ch.readers.pollFirst().intValue();
                Fiber rf = rt.fibers.get(Integer.valueOf(reader));
                rf.wokenVal = none();
                rf.status = Fiber.WOKEN;
                rt.enqueue(reader);
            }
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(UNIT));
        }
        throw new IllegalStateException("unknown channel op: " + op);
    }
    public static int taskOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        KTask h = (KTask) args[0];
        if ("join".equals(op)) {
            if (h.done) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(joined(h)));
            Fiber tf = rt.fibers.get(Integer.valueOf(h.id));
            tf.waiters.addLast(Integer.valueOf(rt.currentFiber));
            Fiber cf = rt.fibers.get(Integer.valueOf(rt.currentFiber));
            cf.joinTarget = h;
            return hand(rt, f, dst, nextPc, spanId, rt.suspend(Fiber.JOINING));
        }
        if ("cancel".equals(op)) {
            if (!h.done) rt.interrupt(h.id, failure(spanId, "cancelled"));
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(UNIT));
        }
        throw new IllegalStateException("unknown task op: " + op);
    }
    public static int asyncAwait(KeelRt rt, Frame f, Object val, int dst, int nextPc, int spanId) {
        Fiber cf = rt.fibers.get(Integer.valueOf(rt.currentFiber));
        cf.wokenVal = val;
        return hand(rt, f, dst, nextPc, spanId, rt.suspend(Fiber.WOKEN));
    }
    public static int asyncScope(KeelRt rt, Frame f, Object cbObj, int dst, int nextPc, int spanId) {
        KClosure cb = (KClosure) cbObj;
        Fiber owner = rt.fibers.get(Integer.valueOf(rt.currentFiber));
        int gid = rt.nextGroup++;
        rt.groups.put(Integer.valueOf(gid), new Group(owner.group, spanId));
        owner.group = gid;
        FuncInfo fi = rt.funcs.get(Integer.valueOf(cb.fnId));
        Object[] args = (fi != null && fi.paramSlots.length == cb.caps.length) ? cb.caps : concatArgs(cb.caps, new KScope(gid));
        return hand(rt, f, dst, nextPc, spanId, Ctrl.invoke(cb.fnId, args, spanId, f.depth + 1, new Cont(Cont.SCOPE_EXIT)));
    }
    public static int parMap(KeelRt rt, Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) {
        KList list = (KList) unwrapContents(listObj);
        KClosure cb = (KClosure) cbObj;
        IterState it = new IterState(listObj, colVersion(listObj), list.boxed(), cb, new ArrayList<Object>());
        return hand(rt, f, dst, nextPc, spanId, rt.advanceIter(f, it));
    }
    public static int parReduce(KeelRt rt, Frame f, Object listObj, Object cbObj, int dst, int nextPc, int spanId) {
        KList list = (KList) unwrapContents(listObj);
        ArrayList<Object> items = list.boxed();
        if (items.isEmpty()) return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(none()));
        KClosure cb = (KClosure) cbObj;
        ReduceState rs = new ReduceState(items, cb);
        return hand(rt, f, dst, nextPc, spanId, rt.reduceStep(f, rs, 0, items.size()));
    }
    public static int ioOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = failure(spanId, "IO operation io." + op + " is not allowed in constant evaluation");
            return hand(rt, f, dst, nextPc, spanId, Ctrl.exitErr(rt.fatal));
        }
        Object res = rt.io.ioOp(rt, spanId, op, args);
        return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(res));
    }
    public static int asyncIoOp(KeelRt rt, Frame f, String op, Object[] args, int dst, int nextPc, int spanId) {
        if (rt.bounded) {
            rt.fatal = failure(spanId, "async IO operation net." + op + " is not allowed in constant evaluation");
            return hand(rt, f, dst, nextPc, spanId, Ctrl.exitErr(rt.fatal));
        }
        Fiber cf = rt.fibers.get(Integer.valueOf(rt.currentFiber));
        if (cf.pending != null) {
            KFailure p = cf.pending;
            cf.pending = null;
            return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptErr(p));
        }
        if ("sleep_ms".equals(op) && ((Long) args[0]).longValue() == 0L) {
            cf.wokenVal = ok(UNIT);
            return hand(rt, f, dst, nextPc, spanId, rt.suspend(Fiber.WOKEN));
        }
        return hand(rt, f, dst, nextPc, spanId, Ctrl.acceptOk(err("unsupported")));
    }

    // ---- Synchronous helpers called directly by emitted bytecode ----
    public static Object unit() { return UNIT; }
    public static Object boolVal(int b) { return Boolean.valueOf(b != 0); }
    public static Object intVal(long n) { return Long.valueOf(n); }
    public static Object floatVal(long bits) { return new KFloat(bits); }
    public static Object runeVal(int cp) { return (cp >= 0 && cp < 128) ? ASCII_RUNES[cp] : new KRune(cp); }
    public static Object bytesFromHex(String hex) {
        int n = hex.length() / 2;
        byte[] out = new byte[n];
        for (int i = 0; i < n; i++) {
            int hi = Character.digit(hex.charAt(i * 2), 16);
            int lo = Character.digit(hex.charAt(i * 2 + 1), 16);
            out[i] = (byte) ((hi << 4) | lo);
        }
        return new KBytes(out, 0, n);
    }
    static KBytes emptyBytes() { return EMPTY_KBYTES; }
    public static Object bytesConcat(Object aObj, Object bObj) {
        KBytes a = (KBytes) aObj;
        KBytes b = (KBytes) bObj;
        byte[] out = new byte[a.len + b.len];
        System.arraycopy(a.data, a.start, out, 0, a.len);
        System.arraycopy(b.data, b.start, out, a.len, b.len);
        return new KBytes(out, 0, out.length);
    }
    static Object none() { return OPT_NONE; }
    static Object some(Object x) { return KVariant.of1("Option", "Some", x); }
    static Object someI64(long x) { return KVariant.of1J("Option", "Some", x); }
    static Object someF64(double x) { return KVariant.of1D("Option", "Some", x); }
    static Object ok(Object x) { return KVariant.of1("Result", "Ok", x); }
    static Object err(Object x) { return KVariant.of1("Result", "Err", x); }
    static Object option(Object x) { return x == null ? OPT_NONE : some(x); }
    static KFailure failure(int spanId, String msg) { return new KFailure(msg, new String[0], new int[0], spanId); }
    private static void panicAt(int spanId, String msg) { throw new GuestPanic(failure(spanId, msg)); }
    static void panicOob(int spanId) { panicAt(spanId, "index out of bounds"); }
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
    private static void panicFrozen() { throw new IllegalStateException("frozen builder"); }

    public static int asBool(Object v) { return ((Boolean) v).booleanValue() ? 1 : 0; }
    public static void moveEdge(Object[] slots, int[] dsts, int[] srcs) {
        Object[] tmp = new Object[srcs.length];
        for (int i = 0; i < srcs.length; i++) tmp[i] = slots[srcs[i]];
        for (int i = 0; i < dsts.length; i++) slots[dsts[i]] = tmp[i];
    }
    public static void resetTail(Object[] slots, int[] dsts, int[] srcs) {
        Object[] tmp = new Object[srcs.length];
        for (int i = 0; i < srcs.length; i++) tmp[i] = slots[srcs[i]];
        Arrays.fill(slots, null);
        for (int i = 0; i < dsts.length; i++) slots[dsts[i]] = tmp[i];
    }
    public static int tagIndex(Object v, String[] tags) {
        String tag = ((KVariant) v).tag;
        for (int i = 0; i < tags.length; i++) {
            if (tags[i].equals(tag)) return i;
        }
        return tags.length;
    }

    public static Object tupleMake(Object[] args) { return new KTuple(args); }
    public static Object tupleGet(Object t, int idx) { return ((KTuple) t).getObj(idx); }
    public static Object construct(KeelRt rt, String name, Object[] args) {
        SchemaInfo sc = rt.schemas.get(name);
        if (sc.kind == 1) return new KClass(name, sc.fields, args);
        return new KRecord(name, sc.fields, args);
    }
    public static Object fieldGet(int spanId, String name, Object recv) {
        Object c = unwrapContents(recv);
        if (c instanceof KRecord) {
            KRecord r = (KRecord) c;
            for (int i = 0; i < r.fieldNames.length; i++) if (r.fieldNames[i].equals(name)) return r.fields[i];
        } else if (c instanceof KClass) {
            KClass cl = (KClass) c;
            for (int i = 0; i < cl.fieldNames.length; i++) if (cl.fieldNames[i].equals(name)) return cl.getField(i);
        } else if (c instanceof KFailure) {
            KFailure f = (KFailure) c;
            if ("primary".equals(name)) return f.primary;
            if ("suppressed".equals(name)) {
                ArrayList<Object> list = new ArrayList<Object>(f.supMsgs.length);
                for (int i = 0; i < f.supMsgs.length; i++) list.add(f.supMsgs[i]);
                return new KList(list);
            }
        } else if (c instanceof KRange) {
            KRange r = (KRange) c;
            if ("start".equals(name)) return Long.valueOf(r.start);
            if ("stop".equals(name)) return Long.valueOf(r.stop);
            if ("inclusive".equals(name)) return Boolean.valueOf(r.inclusive);
            if ("len".equals(name)) {
                if (r.stop < r.start) panicAt(spanId, "range length overflow");
                long diff = checkedSub(spanId, "range length overflow", r.stop, r.start);
                return Long.valueOf(r.inclusive ? checkedAdd(spanId, "range length overflow", diff, 1L) : diff);
            }
        } else if ("len".equals(name)) {
            return Long.valueOf((long) colLen(c));
        }
        throw new IllegalStateException("fieldGet failed: " + name);
    }
    public static Object fieldSet(String name, Object recv, Object val) {
        Object target = recv;
        if (recv instanceof KBuilder) {
            KBuilder b = (KBuilder) recv;
            if (b.frozen) throw new IllegalStateException("frozen builder");
            KRecord old = (KRecord) b.inner;
            Object[] nf = Arrays.copyOf(old.fields, old.fields.length);
            for (int i = 0; i < old.fieldNames.length; i++) if (old.fieldNames[i].equals(name)) nf[i] = val;
            b.inner = new KRecord(old.owner, old.fieldNames, nf);
            return UNIT;
        }
        KClass cl = (KClass) target;
        for (int i = 0; i < cl.fieldNames.length; i++) if (cl.fieldNames[i].equals(name)) cl.setFieldObj(i, val);
        return UNIT;
    }
    public static Object copyRecord(String[] names, Object[] args) {
        KRecord old = (KRecord) args[0];
        Object[] nf = Arrays.copyOf(old.fields, old.fields.length);
        for (int j = 0; j < names.length; j++) {
            String key = names[j];
            for (int i = 0; i < old.fieldNames.length; i++) if (old.fieldNames[i].equals(key)) nf[i] = args[j + 1];
        }
        return new KRecord(old.owner, old.fieldNames, nf);
    }
    public static Object variant(String owner, String tag, Object[] args) {
        return new KVariant(owner, tag, args);
    }
    public static Object tagIs(Object v, String tag) {
        String vt = ((KVariant) v).tag;
        return Boolean.valueOf(vt == tag || vt.equals(tag));
    }
    public static Object payload(Object v, int idx) { return ((KVariant) v).getObj(idx); }
    public static Object listMake(Object[] args) {
        int n = args.length;
        if (n > 0 && args[0] instanceof Long) {
            boolean allLong = true;
            for (int i = 1; i < n; i++) {
                if (!(args[i] instanceof Long)) { allLong = false; break; }
            }
            if (allLong) {
                KList l = KList.newI64(n);
                for (int i = 0; i < n; i++) l.i64[i] = ((Long) args[i]).longValue();
                l.len = n;
                return l;
            }
        } else if (n > 0 && args[0] instanceof KFloat) {
            boolean allFloat = true;
            for (int i = 1; i < n; i++) {
                if (!(args[i] instanceof KFloat)) { allFloat = false; break; }
            }
            if (allFloat) {
                KList l = KList.newF64(n);
                for (int i = 0; i < n; i++) l.f64[i] = Double.longBitsToDouble(((KFloat) args[i]).bits);
                l.len = n;
                return l;
            }
        }
        ArrayList<Object> items = new ArrayList<Object>(n);
        for (int i = 0; i < n; i++) items.add(args[i]);
        return new KList(items);
    }
    public static Object collectionNew(int kind) {
        switch (kind) {
            case 0: return EMPTY_KBYTES;
            case 1: return new KList(new ArrayList<Object>());
            case 2: return new KSet(new KTable());
            case 3: return new KMap(new KTable());
            case 4: return new KMutable(new KList(new ArrayList<Object>()));
            case 5: return new KMutable(new KSet(new KTable()));
            case 6: return new KMutable(new KMap(new KTable()));
            case 7: return KList.newI64(8);
            case 8: return KList.newF64(8);
            case 9: return new KMutable(KList.newI64(8));
            case 10: return new KMutable(KList.newF64(8));
            default: throw new IllegalStateException("collectionNew kind: " + kind);
        }
    }
    public static Object builderNew(int kind, Object[] args) {
        Object inner;
        switch (kind) {
            case 0: inner = new KByteBuilder(); break;
            case 1: inner = new KList(new ArrayList<Object>()); break;
            case 2: inner = new KSet(new KTable()); break;
            case 3: inner = new KMap(new KTable()); break;
            case 4: inner = args[0]; break;
            case 5: inner = KList.newI64(8); break;
            case 6: inner = KList.newF64(8); break;
            default: throw new IllegalStateException("builderNew kind: " + kind);
        }
        return new KBuilder(inner);
    }
    public static Object builderFreeze(Object bObj) {
        KBuilder b = (KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        Object x = b.inner;
        b.frozen = true;
        b.inner = null;
        return x instanceof KByteBuilder ? ((KByteBuilder) x).freezeBytes() : x;
    }
    public static Object sliceBorrow(int spanId, Object recv, Object rangeObj) {
        KBytes view = asView(recv);
        KRange r = (KRange) rangeObj;
        int end = checkSlice(spanId, view.len, r.start, r.stop, r.inclusive);
        return new KSlice(view.data, view.start + (int) r.start, end - (int) r.start);
    }
    public static Object sliceOp(int spanId, String op, Object[] args) {
        if ("write_int".equals(op)) {
            KHashState hs = (KHashState) args[0];
            hs.hash = fnvWriteInt(hs.hash, ((Long) args[1]).longValue());
            return UNIT;
        }
        if ("write_bytes".equals(op)) {
            KHashState hs = (KHashState) args[0];
            KBytes b = asView(args[1]);
            hs.hash = fnvWriteBytes(hs.hash, 0x42, b.data, b.start, b.len);
            return UNIT;
        }
        return stringOp(spanId, op, args);
    }
    public static Object cellNew(Object v) { return new KCell(v); }
    public static Object cellGet(Object c) { return ((KCell) c).value; }
    public static Object cellSet(Object c, Object v) { ((KCell) c).value = v; return UNIT; }
    public static Object closureMake(int fnId, Object[] caps) { return new KClosure(fnId, caps); }
    public static Object evidenceMake(String name, Object[] deps) { return new KEvidence(name, deps); }
    public static Object deferPush(Frame f, Object cb) { f.guards.push(new GuardEntry((KClosure) cb, -1, -1)); return UNIT; }
    public static Object recoverEnter(Frame f, int handlerPc, int handlerParamSlot) { f.guards.push(new GuardEntry(null, handlerPc, handlerParamSlot)); return UNIT; }
    public static Object recoverExit(Frame f) { f.guards.pop(); return UNIT; }
    public static Object trace(KeelRt rt, Object msg) { rt.traceLog.add((String) msg); return UNIT; }
    public static Object refEq(Object a, Object b) { return Boolean.valueOf(a == b); }
    public static Object asyncSpawn(KeelRt rt, int spanId, Object cbObj) {
        KClosure cb = (KClosure) cbObj;
        int id = rt.nextFiber++;
        int gid = rt.fibers.get(Integer.valueOf(rt.currentFiber)).group;
        KTask handle = new KTask(id);
        Fiber f = new Fiber(handle, Fiber.FRESH, gid);
        f.freshCb = cb;
        f.freshSpan = spanId;
        rt.fibers.put(Integer.valueOf(id), f);
        rt.groups.get(Integer.valueOf(gid)).children.add(Integer.valueOf(id));
        rt.enqueue(id);
        return handle;
    }
    public static Object atomicOp(int spanId, String op, Object[] args) {
        if ("new".equals(op)) return new KAtomic(args[0]);
        KAtomic a = (KAtomic) args[0];
        Object old = a.value;
        if ("load".equals(op)) return old;
        if ("store".equals(op)) { a.value = args[1]; return UNIT; }
        if ("compare_exchange".equals(op)) {
            boolean same = old instanceof Long
                ? ((Long) old).longValue() == ((Long) args[1]).longValue()
                : ((Boolean) old).booleanValue() == ((Boolean) args[1]).booleanValue();
            if (!same) return err(old);
            a.value = args[2];
            return ok(old);
        }
        if ("fetch_add".equals(op)) {
            long x = ((Long) old).longValue();
            long y = ((Long) args[1]).longValue();
            long sum = checkedAdd(spanId, "integer overflow", x, y);
            a.value = Long.valueOf(sum);
            return old;
        }
        throw new IllegalStateException("atomicOp: " + op);
    }

    // ---- Scalar / IEEE-754 operations ----
    private static long checkedAdd(int spanId, String msg, long a, long b) {
        long r = a + b;
        if (((a ^ r) & (b ^ r)) < 0L) panicAt(spanId, msg);
        return r;
    }
    private static long checkedSub(int spanId, String msg, long a, long b) {
        long r = a - b;
        if (((a ^ b) & (a ^ r)) < 0L) panicAt(spanId, msg);
        return r;
    }
    private static long checkedMul(int spanId, String msg, long a, long b) {
        long r = a * b;
        long ax = Math.abs(a);
        long ay = Math.abs(b);
        if (((ax | ay) >>> 31) != 0L) {
            if ((b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L)) panicAt(spanId, msg);
        }
        return r;
    }
    private static boolean mulOverflows(long a, long b) {
        long r = a * b;
        long ax = Math.abs(a);
        long ay = Math.abs(b);
        if (((ax | ay) >>> 31) != 0L) {
            return (b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L);
        }
        return false;
    }
    private static boolean isNanBits(long b) {
        return (b & EXP_MASK) == EXP_MASK && (b & FRAC_MASK) != 0L;
    }
    private static KFloat f64Op(String op, long ab, long bb) {
        boolean an = isNanBits(ab);
        boolean bn = isNanBits(bb);
        if (an) return new KFloat(ab | QUIET_BIT);
        if (bn) return new KFloat(bb | QUIET_BIT);
        double a = Double.longBitsToDouble(ab);
        double b = Double.longBitsToDouble(bb);
        double r;
        if ("+".equals(op)) r = a + b;
        else if ("-".equals(op)) r = a - b;
        else if ("*".equals(op)) r = a * b;
        else r = a / b;
        return new KFloat(Double.doubleToRawLongBits(r));
    }
    private static boolean f64Cmp(String op, long ab, long bb) {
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
                if (n == Long.MIN_VALUE) panicAt(spanId, "integer overflow");
                return Long.valueOf(-n);
            }
            return new KFloat(((KFloat) a).bits ^ NEG_ZERO_BITS);
        }
        throw new IllegalStateException("unary: " + op);
    }
    public static Object binary(int spanId, String op, Object a, Object b) {
        if (a instanceof Boolean) {
            boolean x = ((Boolean) a).booleanValue();
            boolean y = ((Boolean) b).booleanValue();
            return Boolean.valueOf("&&".equals(op) ? (x && y) : (x || y));
        }
        if (a instanceof Long) {
            long x = ((Long) a).longValue();
            long y = ((Long) b).longValue();
            if ("+".equals(op)) return Long.valueOf(checkedAdd(spanId, "integer overflow", x, y));
            if ("-".equals(op)) return Long.valueOf(checkedSub(spanId, "integer overflow", x, y));
            if ("*".equals(op)) return Long.valueOf(checkedMul(spanId, "integer overflow", x, y));
            if ("/".equals(op)) {
                if (y == 0L) panicAt(spanId, "division by zero");
                if (x == Long.MIN_VALUE && y == -1L) panicAt(spanId, "integer overflow");
                return Long.valueOf(x / y);
            }
            if ("%".equals(op)) {
                if (y == 0L) panicAt(spanId, "division by zero");
                return Long.valueOf(x % y);
            }
            if ("|".equals(op)) return Long.valueOf(x | y);
            if ("&".equals(op)) return Long.valueOf(x & y);
            if ("^".equals(op)) return Long.valueOf(x ^ y);
            if ("<<".equals(op)) {
                if (y < 0L || y >= 64L) panicAt(spanId, "shift count out of range");
                return Long.valueOf(x << y);
            }
            if (">>".equals(op)) {
                if (y < 0L || y >= 64L) panicAt(spanId, "shift count out of range");
                return Long.valueOf(x >> y);
            }
            if (">>>".equals(op)) {
                if (y < 0L || y >= 64L) panicAt(spanId, "shift count out of range");
                return Long.valueOf(x >>> y);
            }
            if ("..".equals(op)) return new KRange(x, y, true);
            if ("..<".equals(op)) return new KRange(x, y, false);
            if ("<".equals(op)) return Boolean.valueOf(x < y);
            if ("<=".equals(op)) return Boolean.valueOf(x <= y);
            if (">".equals(op)) return Boolean.valueOf(x > y);
            if (">=".equals(op)) return Boolean.valueOf(x >= y);
            throw new IllegalStateException("int binary: " + op);
        }
        if (a instanceof KFloat) {
            long ab = ((KFloat) a).bits;
            long bb = ((KFloat) b).bits;
            if ("+".equals(op) || "-".equals(op) || "*".equals(op) || "/".equals(op)) {
                return f64Op(op, ab, bb);
            }
            return Boolean.valueOf(f64Cmp(op, ab, bb));
        }
        int cmp;
        if (a instanceof KRune) cmp = Integer.compare(((KRune) a).code, ((KRune) b).code);
        else cmp = compareStrings((String) a, (String) b);
        if ("<".equals(op)) return Boolean.valueOf(cmp < 0);
        if ("<=".equals(op)) return Boolean.valueOf(cmp <= 0);
        if (">".equals(op)) return Boolean.valueOf(cmp > 0);
        return Boolean.valueOf(cmp >= 0);
    }
    public static Object intOp(int spanId, String op, Object[] args) {
        if (args.length == 1) {
            Object a = args[0];
            if ("to_string".equals(op)) return scalarString(a);
            if ("to_bits".equals(op)) return Long.valueOf(((KFloat) a).bits);
            if ("to_int".equals(op)) {
                long bits = ((KFloat) a).bits;
                if (isNanBits(bits)) panicAt(spanId, "float to int out of range");
                double f = Double.longBitsToDouble(bits);
                double limit = 9223372036854775808.0;
                if (f != f || f < -limit || f >= limit) panicAt(spanId, "float to int out of range");
                return Long.valueOf((long) f);
            }
            long x = ((Long) a).longValue();
            if ("to_float".equals(op)) return new KFloat(Double.doubleToRawLongBits((double) x));
            if ("checked_neg".equals(op)) return x == Long.MIN_VALUE ? none() : some(Long.valueOf(-x));
            if ("wrapping_neg".equals(op)) return Long.valueOf(-x);
            if ("saturating_neg".equals(op)) return Long.valueOf(x == Long.MIN_VALUE ? Long.MAX_VALUE : -x);
            throw new IllegalStateException("intOp1: " + op);
        }
        long x = ((Long) args[0]).longValue();
        long y = ((Long) args[1]).longValue();
        if ("checked_add".equals(op)) {
            long r = x + y;
            return ((x ^ r) & (y ^ r)) < 0L ? none() : some(Long.valueOf(r));
        }
        if ("checked_sub".equals(op)) {
            long r = x - y;
            return ((x ^ y) & (x ^ r)) < 0L ? none() : some(Long.valueOf(r));
        }
        if ("checked_mul".equals(op)) {
            return mulOverflows(x, y) ? none() : some(Long.valueOf(x * y));
        }
        if ("checked_div".equals(op)) {
            return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? none() : some(Long.valueOf(x / y));
        }
        if ("checked_rem".equals(op)) {
            return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? none() : some(Long.valueOf(x % y));
        }
        if ("checked_shl".equals(op)) return (y < 0L || y >= 64L) ? none() : some(Long.valueOf(x << y));
        if ("checked_shr".equals(op)) return (y < 0L || y >= 64L) ? none() : some(Long.valueOf(x >> y));
        if ("checked_ushr".equals(op)) return (y < 0L || y >= 64L) ? none() : some(Long.valueOf(x >>> y));
        if ("wrapping_add".equals(op)) return Long.valueOf(x + y);
        if ("wrapping_sub".equals(op)) return Long.valueOf(x - y);
        if ("wrapping_mul".equals(op)) return Long.valueOf(x * y);
        if ("wrapping_div".equals(op)) {
            if (y == 0L) panicAt(spanId, "division by zero");
            return Long.valueOf(x / y);
        }
        if ("wrapping_rem".equals(op)) {
            if (y == 0L) panicAt(spanId, "division by zero");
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
            if (y == 0L) panicAt(spanId, "division by zero");
            if (x == Long.MIN_VALUE && y == -1L) return Long.valueOf(Long.MAX_VALUE);
            return Long.valueOf(x / y);
        }
        throw new IllegalStateException("intOp2: " + op);
    }

    // ---- Strings, Bytes, Collections ----
    private static int utf8ByteLen(String s) {
        int n = s.length();
        int bytes = 0;
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 0x80) {
                bytes += 1;
            } else if (c < 0x800) {
                bytes += 2;
            } else if (c >= 0xd800 && c <= 0xdbff) {
                if (i + 1 >= n) return -1;
                char lo = s.charAt(i + 1);
                if (lo < 0xdc00 || lo > 0xdfff) return -1;
                bytes += 4;
                i++;
            } else if (c >= 0xdc00 && c <= 0xdfff) {
                return -1;
            } else {
                bytes += 3;
            }
        }
        return bytes;
    }
    private static long fnvHashString(long h, String s) {
        int ulen = utf8ByteLen(s);
        if (ulen < 0) {
            byte[] bs = KeelIo.encodeUtf8(s);
            return fnvWriteBytes(h, 0x53, bs, 0, bs.length);
        }
        long acc = fnvWord(fnvByte(h, 0x53), (long) ulen);
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 0x80) {
                acc = fnvByte(acc, c);
            } else if (c < 0x800) {
                acc = fnvByte(acc, 0xc0 | (c >>> 6));
                acc = fnvByte(acc, 0x80 | (c & 0x3f));
            } else if (c >= 0xd800 && c <= 0xdbff) {
                char lo = s.charAt(++i);
                int cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
                acc = fnvByte(acc, 0xf0 | (cp >>> 18));
                acc = fnvByte(acc, 0x80 | ((cp >>> 12) & 0x3f));
                acc = fnvByte(acc, 0x80 | ((cp >>> 6) & 0x3f));
                acc = fnvByte(acc, 0x80 | (cp & 0x3f));
            } else {
                acc = fnvByte(acc, 0xe0 | (c >>> 12));
                acc = fnvByte(acc, 0x80 | ((c >>> 6) & 0x3f));
                acc = fnvByte(acc, 0x80 | (c & 0x3f));
            }
        }
        return acc;
    }
    static int compareStrings(String a, String b) {
        if (a == b) return 0;
        int na = a.length();
        int nb = b.length();
        int min = Math.min(na, nb);
        for (int i = 0; i < min; i++) {
            char ca = a.charAt(i);
            char cb = b.charAt(i);
            if (ca >= 0x80 || cb >= 0x80) {
                byte[] ba = KeelIo.encodeUtf8(a);
                byte[] bb = KeelIo.encodeUtf8(b);
                int bmin = Math.min(ba.length, bb.length);
                for (int j = 0; j < bmin; j++) {
                    int x = ba[j] & 0xff;
                    int y = bb[j] & 0xff;
                    if (x != y) return x - y;
                }
                return ba.length - bb.length;
            }
            if (ca != cb) return ca - cb;
        }
        if (na == nb) return 0;
        char extra = na > nb ? a.charAt(min) : b.charAt(min);
        if (extra >= 0x80) {
            byte[] ba = KeelIo.encodeUtf8(a);
            byte[] bb = KeelIo.encodeUtf8(b);
            int bmin = Math.min(ba.length, bb.length);
            for (int j = 0; j < bmin; j++) {
                int x = ba[j] & 0xff;
                int y = bb[j] & 0xff;
                if (x != y) return x - y;
            }
            return ba.length - bb.length;
        }
        return na - nb;
    }
    private static Object unwrapContents(Object v) {
        if (v instanceof KBuilder) {
            KBuilder b = (KBuilder) v;
            if (b.frozen) throw new IllegalStateException("frozen builder");
            return b.inner;
        }
        if (v instanceof KMutable) return ((KMutable) v).content;
        return v;
    }
    private static int colVersion(Object v) {
        return v instanceof KMutable ? ((KMutable) v).version : 0;
    }
    private static void bumpVersion(Object v) {
        if (v instanceof KMutable) ((KMutable) v).version++;
    }
    private static KBytes asView(Object v) {
        Object c = unwrapContents(v);
        if (c instanceof KBytes) return (KBytes) c;
        if (c instanceof KSlice) {
            KSlice s = (KSlice) c;
            return new KBytes(s.data, s.start, s.len);
        }
        if (c instanceof KByteBuilder) return ((KByteBuilder) c).freezeBytes();
        throw new IllegalStateException("expected byte view");
    }
    private static int colLen(Object c) {
        if (c instanceof KList) return ((KList) c).size();
        if (c instanceof KSet) return ((KSet) c).table.ordered.size();
        if (c instanceof KMap) return ((KMap) c).table.ordered.size();
        if (c instanceof KBytes) return ((KBytes) c).len;
        if (c instanceof KSlice) return ((KSlice) c).len;
        if (c instanceof KByteBuilder) return ((KByteBuilder) c).len;
        throw new IllegalStateException("len unsupported");
    }
    private static int checkIndex(int spanId, int len, long idx) {
        if (idx < 0L || idx >= (long) len) panicAt(spanId, "index out of bounds");
        return (int) idx;
    }
    private static int checkSlice(int spanId, int len, long a, long b, boolean incl) {
        if (a < 0L || a > b || b > (long) len || (incl && b == (long) len)) {
            panicAt(spanId, "slice range out of bounds");
        }
        return (int) (incl ? b + 1L : b);
    }
    private static int checkByte(int spanId, long n) {
        if (n < 0L || n > 255L) panicAt(spanId, "byte out of range");
        return (int) n;
    }
    private static KList runesOf(String s, boolean withSpans) {
        if (!withSpans && utf8ByteLen(s) >= 0) {
            int n = s.length();
            ArrayList<Object> out = new ArrayList<Object>(n);
            for (int i = 0; i < n; i++) {
                char c = s.charAt(i);
                if (c < 0x80) {
                    out.add(ASCII_RUNES[c]);
                } else if (c >= 0xd800 && c <= 0xdbff) {
                    char lo = s.charAt(++i);
                    int cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
                    out.add(new KRune(cp));
                } else {
                    out.add(new KRune(c));
                }
            }
            return new KList(out);
        }
        byte[] data = KeelIo.encodeUtf8(s);
        ArrayList<Object> out = new ArrayList<Object>();
        int i = 0;
        while (i < data.length) {
            int b = data[i] & 0xff;
            int w = b < 0x80 ? 1 : (b < 0xe0 ? 2 : (b < 0xf0 ? 3 : 4));
            int end = i + w;
            int cp = w == 1 ? b : (b & (0x7f >> w));
            for (int j = i + 1; j < end; j++) cp = (cp << 6) | (data[j] & 63);
            KRune r = cp < 128 ? ASCII_RUNES[cp] : new KRune(cp);
            if (withSpans) {
                out.add(new KTuple(new Object[] { r, Long.valueOf(i), Long.valueOf(end) }));
            } else {
                out.add(r);
            }
            i = end;
        }
        return new KList(out);
    }
    public static Object stringOp(int spanId, String op, Object[] args) {
        if ("empty".equals(op)) return EMPTY_KBYTES;
        if ("show".equals(op)) return scalarString(args[0]);
        Object recv = unwrapContents(args[0]);
        if ("from_string".equals(op) || "bytes".equals(op)) {
            byte[] bs = KeelIo.encodeUtf8((String) recv);
            return new KBytes(bs, 0, bs.length);
        }
        if ("byte_len".equals(op)) return Long.valueOf((long) KeelIo.encodeUtf8((String) recv).length);
        if ("concat".equals(op)) return ((String) recv) + ((String) args[1]);
        if ("runes".equals(op)) return runesOf((String) recv, false);
        if ("rune_spans".equals(op)) return runesOf((String) recv, true);
        if ("to_string".equals(op)) {
            KBytes b = (KBytes) recv;
            try {
                return ok(KeelIo.decodeUtf8Strict(b.data, b.start, b.len));
            } catch (CharacterCodingException e) {
                return err("invalid UTF-8");
            }
        }
        if ("len".equals(op)) return Long.valueOf((long) colLen(recv));
        if ("byte_at".equals(op)) {
            KBytes view = asView(recv);
            int idx = checkIndex(spanId, view.len, ((Long) args[1]).longValue());
            return Long.valueOf((long) (view.data[view.start + idx] & 0xff));
        }
        if ("push_byte".equals(op)) {
            ((KByteBuilder) recv).pushByte(checkByte(spanId, ((Long) args[1]).longValue()));
            return UNIT;
        }
        if ("set_byte".equals(op)) {
            KByteBuilder bb = (KByteBuilder) recv;
            int idx = checkIndex(spanId, bb.len, ((Long) args[1]).longValue());
            bb.buf[idx] = (byte) checkByte(spanId, ((Long) args[2]).longValue());
            return UNIT;
        }
        if ("push_string".equals(op)) {
            byte[] bs = KeelIo.encodeUtf8((String) args[1]);
            ((KByteBuilder) recv).pushBytes(bs, 0, bs.length);
            return UNIT;
        }
        if ("push_slice".equals(op)) {
            KBytes view = asView(args[1]);
            ((KByteBuilder) recv).pushBytes(view.data, view.start, view.len);
            return UNIT;
        }
        throw new IllegalStateException("stringOp: " + op);
    }
    public static Object index(int spanId, Object recvObj, Object sub) {
        Object recv = unwrapContents(recvObj);
        if (recv instanceof KList) {
            KList l = (KList) recv;
            int sz = l.size();
            if (sub instanceof Long) {
                return l.getObj(checkIndex(spanId, sz, ((Long) sub).longValue()));
            }
            KRange r = (KRange) sub;
            int end = checkSlice(spanId, sz, r.start, r.stop, r.inclusive);
            ArrayList<Object> out = new ArrayList<Object>(end - (int) r.start);
            for (int i = (int) r.start; i < end; i++) out.add(l.getObj(i));
            return new KList(out);
        }
        KBytes b = (KBytes) recv;
        if (sub instanceof Long) {
            int idx = checkIndex(spanId, b.len, ((Long) sub).longValue());
            return Long.valueOf((long) (b.data[b.start + idx] & 0xff));
        }
        KRange r = (KRange) sub;
        int end = checkSlice(spanId, b.len, r.start, r.stop, r.inclusive);
        return new KBytes(b.data, b.start + (int) r.start, end - (int) r.start);
    }
    private Object collectionMember(int spanId, int depth, String op, Object[] args) {
        if (args.length == 0) return stringOp(spanId, op, args);
        Object rawRecv = args[0];
        Object recv = unwrapContents(rawRecv);
        if ("len".equals(op)) return Long.valueOf((long) colLen(recv));
        if (recv instanceof KList) {
            KList l = (KList) recv;
            if ("get".equals(op)) {
                long idx = ((Long) args[1]).longValue();
                if (idx < 0L || idx >= (long) l.size()) return none();
                return some(l.getObj((int) idx));
            }
            if ("join".equals(op)) {
                String sep = (String) args[1];
                StringBuilder sb = new StringBuilder();
                int sz = l.size();
                for (int i = 0; i < sz; i++) {
                    if (i > 0) sb.append(sep);
                    sb.append((String) l.getObj(i));
                }
                return sb.toString();
            }
            if ("push".equals(op)) { l.pushObj(args[1]); bumpVersion(rawRecv); return UNIT; }
            if ("pop".equals(op)) {
                Object last = l.popObj();
                if (last == null) return none();
                bumpVersion(rawRecv);
                return some(last);
            }
            if ("set".equals(op)) {
                int idx = checkIndex(spanId, l.size(), ((Long) args[1]).longValue());
                l.setObj(idx, args[2]);
                bumpVersion(rawRecv);
                return UNIT;
            }
            if ("snapshot".equals(op)) return l.copy();
        }
        if (recv instanceof KSet) {
            KTable t = ((KSet) recv).table;
            if ("snapshot".equals(op)) return new KSet(t.copy());
            return tableOp(spanId, depth, rawRecv, t, false, op, args);
        }
        if (recv instanceof KMap) {
            KTable t = ((KMap) recv).table;
            if ("entries".equals(op)) {
                ArrayList<Object> out = new ArrayList<Object>(t.ordered.size());
                for (int i = 0; i < t.ordered.size(); i++) {
                    KEntry e = t.ordered.get(i);
                    out.add(new KTuple(e.key, e.item));
                }
                return new KList(out);
            }
            if ("snapshot".equals(op)) return new KMap(t.copy());
            return tableOp(spanId, depth, rawRecv, t, true, op, args);
        }
        return stringOp(spanId, op, args);
    }

    // ---- FNV-1a 64-bit hashing & equality (exact eval_key.keel parity) ----
    private static long fnvByte(long h, int b) { return (h ^ (long) (b & 0xff)) * FNV_PRIME; }
    private static long fnvWord(long h, long n) {
        long s = h;
        for (int sh = 0; sh < 64; sh += 8) s = fnvByte(s, (int) (n >>> sh));
        return s;
    }
    private static long fnvWriteInt(long h, long n) { return fnvWord(fnvByte(h, 3), n); }
    private static long fnvWriteBytes(long h, int tag, byte[] data, int off, int len) {
        long s = fnvWord(fnvByte(h, tag), (long) len);
        for (int i = 0; i < len; i++) s = fnvByte(s, data[off + i] & 0xff);
        return s;
    }
    private long seqHash(int spanId, int depth, long h, int tag, ArrayList<Object> xs) {
        long s = fnvWord(fnvByte(h, tag), (long) xs.size());
        for (int i = 0; i < xs.size(); i++) s = hashValue(spanId, depth, s, xs.get(i));
        return s;
    }
    private long tupleHash(int spanId, int depth, long h, KTuple tup) {
        int n = tup.size();
        long s = fnvWord(fnvByte(h, 0x18), (long) n);
        if (tup.kind == 2) {
            s = fnvWriteInt(s, tup.p0);
            return fnvWriteInt(s, tup.p1);
        }
        for (int i = 0; i < n; i++) s = hashValue(spanId, depth, s, tup.getObj(i));
        return s;
    }
    private long tableHash(int spanId, int depth, long h, KTable t, boolean isMap) {
        long sum = 0L;
        for (int i = 0; i < t.ordered.size(); i++) {
            KEntry e = t.ordered.get(i);
            long ent = isMap ? hashValue(spanId, depth, fnvWord(FNV_OFFSET, e.hash), e.item) : e.hash;
            sum += ent;
        }
        return fnvWord(fnvWord(fnvByte(h, isMap ? 0x16 : 0x15), (long) t.ordered.size()), sum);
    }
    private long nominalHash(int spanId, int depth, long h, String owner, Object key) {
        int fnId = funcByName.get(owner + ".hash").intValue();
        KHashState hs = new KHashState(h);
        applyPure(spanId, depth, new KClosure(fnId, EMPTY_OBJS), new Object[] { key, hs });
        return hs.hash;
    }
    private long hashValue(int spanId, int depth, long h, Object key) {
        if (key == UNIT) return fnvByte(h, 1);
        if (key instanceof Boolean) return fnvByte(fnvByte(h, 2), ((Boolean) key).booleanValue() ? 1 : 0);
        if (key instanceof Long) return fnvWriteInt(h, ((Long) key).longValue());
        if (key instanceof KRune) return fnvWord(fnvByte(h, 5), (long) ((KRune) key).code);
        if (key instanceof String) return fnvHashString(h, (String) key);
        if (key instanceof KBytes) {
            KBytes b = (KBytes) key;
            return fnvWriteBytes(h, 0x42, b.data, b.start, b.len);
        }
        if (key instanceof KSimd) {
            KSimd s = (KSimd) key;
            if (s.kind != 3) return fnvWord(fnvWord(fnvByte(h, 0x30 + s.kind), s.lo), s.hi);
        }
        if (key instanceof KTuple) return tupleHash(spanId, depth, h, (KTuple) key);
        if (key instanceof KList) return seqHash(spanId, depth, h, 0x14, ((KList) key).boxed());
        if (key instanceof KVariant) {
            KVariant v = (KVariant) key;
            if ("Option".equals(v.owner)) {
                return "None".equals(v.tag) ? fnvByte(h, 0x10) : hashValue(spanId, depth, fnvByte(h, 0x11), v.getObj(0));
            }
            if ("Result".equals(v.owner)) {
                return hashValue(spanId, depth, fnvByte(h, "Ok".equals(v.tag) ? 0x12 : 0x13), v.getObj(0));
            }
            return nominalHash(spanId, depth, h, v.owner, key);
        }
        if (key instanceof KRecord) return nominalHash(spanId, depth, h, ((KRecord) key).owner, key);
        if (key instanceof KMap) return tableHash(spanId, depth, h, ((KMap) key).table, true);
        if (key instanceof KSet) return tableHash(spanId, depth, h, ((KSet) key).table, false);
        throw new IllegalStateException("value has no inherent Hashable");
    }
    private KEntry tableLookup(int spanId, int depth, KTable t, long h, Object key) {
        KEntry[] tab = t.buckets;
        if (tab == null) return null;
        for (KEntry e = tab[KTable.bucketIdx(h, tab.length - 1)]; e != null; e = e.next) {
            if (e.hash == h && compareValue(spanId, depth, true, e.key, key)) return e;
        }
        return null;
    }
    private Object tableOp(int spanId, int depth, Object rawRecv, KTable t, boolean isMap, String op, Object[] args) {
        Object key = args[1];
        long h = hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = tableLookup(spanId, depth, t, h, key);
        boolean present = found != null;
        Object prev = present ? some(found.item) : none();
        if ("get".equals(op)) return prev;
        if ("contains".equals(op)) return Boolean.valueOf(present);
        if ("insert".equals(op)) {
            if (isMap) {
                if (!present) t.add(h, key, args[2]);
                else found.item = args[2];
                bumpVersion(rawRecv);
                return prev;
            }
            if (!present) {
                t.add(h, key, UNIT);
                bumpVersion(rawRecv);
            }
            return Boolean.valueOf(!present);
        }
        if ("remove".equals(op)) {
            if (present) {
                t.remove(found);
                bumpVersion(rawRecv);
            }
            return isMap ? prev : Boolean.valueOf(present);
        }
        throw new IllegalStateException("tableOp: " + op);
    }
    private static boolean f64EqBits(long a, long b) {
        if (isNanBits(a) || isNanBits(b)) return false;
        if ((a & SIGN_MASK) == 0L && (b & SIGN_MASK) == 0L) return true;
        return a == b;
    }
    private boolean compareValue(int spanId, int depth, boolean asKey, Object a, Object b) {
        if (a == UNIT && b == UNIT) return true;
        if (a instanceof Boolean && b instanceof Boolean) return ((Boolean) a).booleanValue() == ((Boolean) b).booleanValue();
        if (a instanceof Long && b instanceof Long) return ((Long) a).longValue() == ((Long) b).longValue();
        if (a instanceof KFloat && b instanceof KFloat) return f64EqBits(((KFloat) a).bits, ((KFloat) b).bits);
        if (a instanceof KRune && b instanceof KRune) return ((KRune) a).code == ((KRune) b).code;
        if (a instanceof String && b instanceof String) return ((String) a).equals(b);
        if (a instanceof KBytes && b instanceof KBytes) {
            KBytes x = (KBytes) a; KBytes y = (KBytes) b;
            if (x.len != y.len) return false;
            for (int i = 0; i < x.len; i++) if (x.data[x.start + i] != y.data[y.start + i]) return false;
            return true;
        }
        if (a instanceof KSimd && b instanceof KSimd) {
            KSimd x = (KSimd) a; KSimd y = (KSimd) b;
            if (x.kind != y.kind) return false;
            if (x.kind == 3) return f64EqBits(x.lo, y.lo) && f64EqBits(x.hi, y.hi);
            return x.lo == y.lo && x.hi == y.hi;
        }
        if (a instanceof KRange && b instanceof KRange) {
            KRange x = (KRange) a; KRange y = (KRange) b;
            return x.start == y.start && x.stop == y.stop && x.inclusive == y.inclusive;
        }
        if (a instanceof KFailure && b instanceof KFailure) {
            KFailure x = (KFailure) a; KFailure y = (KFailure) b;
            return x.primary.equals(y.primary) && Arrays.equals(x.supMsgs, y.supMsgs);
        }
        if (a instanceof KTuple && b instanceof KTuple) {
            KTuple x = (KTuple) a; KTuple y = (KTuple) b;
            int n = x.size();
            if (n != y.size()) return false;
            if (x.kind == 2 && y.kind == 2) return x.p0 == y.p0 && x.p1 == y.p1;
            for (int i = 0; i < n; i++) if (!compareValue(spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KList && b instanceof KList) {
            KList x = (KList) a; KList y = (KList) b;
            int sz = x.size();
            if (sz != y.size()) return false;
            if (x.kind == KList.KIND_I64 && y.kind == KList.KIND_I64) {
                for (int i = 0; i < sz; i++) if (x.i64[i] != y.i64[i]) return false;
                return true;
            }
            for (int i = 0; i < sz; i++) if (!compareValue(spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KSet && b instanceof KSet) return tablesEq(spanId, depth, asKey, false, ((KSet) a).table, ((KSet) b).table);
        if (a instanceof KMap && b instanceof KMap) return tablesEq(spanId, depth, asKey, true, ((KMap) a).table, ((KMap) b).table);
        if (a instanceof KVariant && b instanceof KVariant) {
            KVariant x = (KVariant) a; KVariant y = (KVariant) b;
            if (!x.owner.equals(y.owner)) return false;
            if (asKey && !"Option".equals(x.owner) && !"Result".equals(x.owner)) {
                int fnId = funcByName.get(x.owner + ".eq").intValue();
                return ((Boolean) applyPure(spanId, depth, new KClosure(fnId, EMPTY_OBJS), new Object[] { a, b })).booleanValue();
            }
            if (!x.tag.equals(y.tag) || x.arity != y.arity) return false;
            for (int i = 0; i < x.arity; i++) if (!compareValue(spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KRecord && b instanceof KRecord) {
            KRecord x = (KRecord) a; KRecord y = (KRecord) b;
            if (!x.owner.equals(y.owner)) return false;
            if (asKey) {
                int fnId = funcByName.get(x.owner + ".eq").intValue();
                return ((Boolean) applyPure(spanId, depth, new KClosure(fnId, EMPTY_OBJS), new Object[] { a, b })).booleanValue();
            }
            if (x.fields.length != y.fields.length) return false;
            for (int i = 0; i < x.fields.length; i++) {
                if (!x.fieldNames[i].equals(y.fieldNames[i]) || !compareValue(spanId, depth, asKey, x.fields[i], y.fields[i])) return false;
            }
            return true;
        }
        return false;
    }
    private boolean tablesEq(int spanId, int depth, boolean asKey, boolean values, KTable x, KTable y) {
        if (x.ordered.size() != y.ordered.size()) return false;
        for (int i = 0; i < x.ordered.size(); i++) {
            KEntry e = x.ordered.get(i);
            KEntry o = tableLookup(spanId, depth, y, e.hash, e.key);
            if (o == null) return false;
            if (values && !compareValue(spanId, depth, asKey, e.item, o.item)) return false;
        }
        return true;
    }

    // ---- Scalar SIMD (exact eval_simd.keel parity) ----
    private static int u8Get(long lo, long hi, int idx) {
        int i = idx & 15;
        long w = i < 8 ? lo : hi;
        return (int) ((w >>> ((i & 7) * 8)) & 0xffL);
    }
    private static long[] u8Set(long lo, long hi, int idx, long val) {
        int i = idx & 15;
        int sh = (i & 7) * 8;
        long mask = ~(0xffL << sh);
        long put = (val & 0xffL) << sh;
        return i < 8 ? new long[] { (lo & mask) | put, hi } : new long[] { lo, (hi & mask) | put };
    }
    private static int i32Get(long lo, long hi, int idx) {
        int i = idx & 3;
        long w = i < 2 ? lo : hi;
        return (int) ((w >>> ((i & 1) * 32)) & 0xffffffffL);
    }
    private static long[] i32Set(long lo, long hi, int idx, long val) {
        int i = idx & 3;
        int sh = (i & 1) * 32;
        long mask = ~(0xffffffffL << sh);
        long put = (val & 0xffffffffL) << sh;
        return i < 2 ? new long[] { (lo & mask) | put, hi } : new long[] { lo, (hi & mask) | put };
    }
    private static long i64Get(long lo, long hi, int idx) { return (idx & 1) == 0 ? lo : hi; }
    private static long[] i64Set(long lo, long hi, int idx, long val) {
        return (idx & 1) == 0 ? new long[] { val, hi } : new long[] { lo, val };
    }
    private static long satU8(long x) { return x < 0L ? 0L : (x > 255L ? 255L : x); }
    private static long satI32(long x) {
        return x < -2147483648L ? -2147483648L : (x > 2147483647L ? 2147483647L : x);
    }
    private static long f64MinBits(long a, long b) {
        if (isNanBits(a) || isNanBits(b)) return QNAN_BITS;
        if ((a & SIGN_MASK) == 0L && (b & SIGN_MASK) == 0L) return (a < 0L || b < 0L) ? NEG_ZERO_BITS : 0L;
        return f64Cmp("<", a, b) ? a : b;
    }
    private static long f64MaxBits(long a, long b) {
        if (isNanBits(a) || isNanBits(b)) return QNAN_BITS;
        if ((a & SIGN_MASK) == 0L && (b & SIGN_MASK) == 0L) return (a >= 0L || b >= 0L) ? 0L : NEG_ZERO_BITS;
        return f64Cmp(">", a, b) ? a : b;
    }
    private static long sqrtF64Bits(long bits) {
        if ((bits & EXP_MASK) == EXP_MASK) {
            if ((bits & FRAC_MASK) != 0L || bits < 0L) return QNAN_BITS;
            return bits;
        }
        if ((bits & SIGN_MASK) == 0L) return bits;
        if (bits < 0L) return QNAN_BITS;
        double d = Math.sqrt(Double.longBitsToDouble(bits));
        return Double.doubleToRawLongBits(d);
    }
    public static Object simdOp(int spanId, String op, Object[] args) {
        int dot = op.indexOf('.');
        String prefix = op.substring(0, dot);
        String method = op.substring(dot + 1);
        int kind = "u8x16".equals(prefix) ? 0 : ("i32x4".equals(prefix) ? 1 : ("i64x2".equals(prefix) ? 2 : 3));
        if ("load_bytes".equals(method) || "load_slice".equals(method)) {
            KBytes bs = asView(args[0]);
            long off = ((Long) args[1]).longValue();
            if (off < 0L || off > (long) bs.len || ((long) bs.len - off) < 16L) panicAt(spanId, "index out of bounds");
            int base = bs.start + (int) off;
            long lo = 0L, hi = 0L;
            for (int i = 0; i < 8; i++) {
                lo |= ((long) (bs.data[base + i] & 0xff)) << (i * 8);
                hi |= ((long) (bs.data[base + 8 + i] & 0xff)) << (i * 8);
            }
            return new KSimd(kind, lo, hi);
        }
        if ("from_bits".equals(method)) {
            KSimd s = (KSimd) args[0];
            return new KSimd(3, s.lo, s.hi);
        }
        if ("splat".equals(method)) {
            if (kind == 0) {
                long b = ((Long) args[0]).longValue() & 0xffL;
                long w = 0L;
                for (int i = 0; i < 8; i++) w |= b << (i * 8);
                return new KSimd(0, w, w);
            }
            if (kind == 1) {
                long x = ((Long) args[0]).longValue() & 0xffffffffL;
                long w = x | (x << 32);
                return new KSimd(1, w, w);
            }
            if (kind == 2) {
                long x = ((Long) args[0]).longValue();
                return new KSimd(2, x, x);
            }
            long b = ((KFloat) args[0]).bits;
            return new KSimd(3, b, b);
        }
        if ("from_lanes".equals(method)) {
            if (kind == 0) {
                long lo = 0L, hi = 0L;
                for (int i = 0; i < 8; i++) {
                    lo |= (((Long) args[i]).longValue() & 0xffL) << (i * 8);
                    hi |= (((Long) args[8 + i]).longValue() & 0xffL) << (i * 8);
                }
                return new KSimd(0, lo, hi);
            }
            if (kind == 1) {
                long lo = (((Long) args[0]).longValue() & 0xffffffffL) | ((((Long) args[1]).longValue() & 0xffffffffL) << 32);
                long hi = (((Long) args[2]).longValue() & 0xffffffffL) | ((((Long) args[3]).longValue() & 0xffffffffL) << 32);
                return new KSimd(1, lo, hi);
            }
            if (kind == 2) return new KSimd(2, ((Long) args[0]).longValue(), ((Long) args[1]).longValue());
            return new KSimd(3, ((KFloat) args[0]).bits, ((KFloat) args[1]).bits);
        }
        KSimd s = (KSimd) args[0];
        long lo = s.lo, hi = s.hi;
        if ("to_bytes".equals(method)) {
            byte[] out = new byte[16];
            for (int i = 0; i < 8; i++) {
                out[i] = (byte) ((lo >>> (i * 8)) & 0xffL);
                out[8 + i] = (byte) ((hi >>> (i * 8)) & 0xffL);
            }
            return new KBytes(out, 0, 16);
        }
        if ("to_u8x16".equals(method)) return new KSimd(0, lo, hi);
        if ("to_i32x4".equals(method)) return new KSimd(1, lo, hi);
        if ("to_i64x2".equals(method) || "to_bits".equals(method)) return new KSimd(2, lo, hi);
        if ("to_f64x2".equals(method)) return new KSimd(3, lo, hi);
        if ("not".equals(method)) return new KSimd(kind, ~lo, ~hi);
        if ("and".equals(method)) { KSimd r = (KSimd) args[1]; return new KSimd(kind, lo & r.lo, hi & r.hi); }
        if ("or".equals(method)) { KSimd r = (KSimd) args[1]; return new KSimd(kind, lo | r.lo, hi | r.hi); }
        if ("xor".equals(method)) { KSimd r = (KSimd) args[1]; return new KSimd(kind, lo ^ r.lo, hi ^ r.hi); }
        if ("bitselect".equals(method)) {
            KSimd a = (KSimd) args[1]; KSimd b = (KSimd) args[2];
            return new KSimd(kind, (lo & a.lo) | ((~lo) & b.lo), (hi & a.hi) | ((~hi) & b.hi));
        }
        if ("extract".equals(method)) {
            int idx = (int) ((Long) args[1]).longValue();
            if (kind == 0) return Long.valueOf((long) u8Get(lo, hi, idx));
            if (kind == 1) return Long.valueOf((long) i32Get(lo, hi, idx));
            if (kind == 2) return Long.valueOf(i64Get(lo, hi, idx));
            return new KFloat(i64Get(lo, hi, idx));
        }
        if ("replace".equals(method)) {
            int idx = (int) ((Long) args[1]).longValue();
            long[] p;
            if (kind == 0) p = u8Set(lo, hi, idx, ((Long) args[2]).longValue());
            else if (kind == 1) p = i32Set(lo, hi, idx, ((Long) args[2]).longValue());
            else if (kind == 2) p = i64Set(lo, hi, idx, ((Long) args[2]).longValue());
            else p = i64Set(lo, hi, idx, ((KFloat) args[2]).bits);
            return new KSimd(kind, p[0], p[1]);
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
                return new KSimd(0, nlo, nhi);
            }
            KSimd rhs = (KSimd) args[1];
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
            return new KSimd(0, nlo, nhi);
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
                return new KSimd(1, nlo, nhi);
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
                return new KSimd(1, nlo, nhi);
            }
            KSimd rhs = (KSimd) args[1];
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
            return new KSimd(1, nlo, nhi);
        }
        if (kind == 2) {
            if ("wrapping_sum".equals(method)) return Long.valueOf(lo + hi);
            if ("neg".equals(method)) return new KSimd(2, -lo, -hi);
            if ("shl".equals(method) || "shr".equals(method) || "ushr".equals(method)) {
                int sh = (int) (((Long) args[1]).longValue() & 63L);
                if ("shl".equals(method)) return new KSimd(2, lo << sh, hi << sh);
                if ("shr".equals(method)) return new KSimd(2, lo >> sh, hi >> sh);
                return new KSimd(2, lo >>> sh, hi >>> sh);
            }
            KSimd rhs = (KSimd) args[1];
            return new KSimd(2, i64LaneBin(method, lo, rhs.lo), i64LaneBin(method, hi, rhs.hi));
        }
        // F64x2
        if ("sum".equals(method)) return f64Op("+", lo, hi);
        if ("neg".equals(method)) return new KSimd(3, lo ^ NEG_ZERO_BITS, hi ^ NEG_ZERO_BITS);
        if ("abs".equals(method)) return new KSimd(3, lo & SIGN_MASK, hi & SIGN_MASK);
        if ("sqrt".equals(method)) return new KSimd(3, sqrtF64Bits(lo), sqrtF64Bits(hi));
        KSimd rhs = (KSimd) args[1];
        if (method.endsWith("_mask")) {
            return new KSimd(2, f64Mask(method, lo, rhs.lo), f64Mask(method, hi, rhs.hi));
        }
        return new KSimd(3, f64LaneBin(method, lo, rhs.lo), f64LaneBin(method, hi, rhs.hi));
    }
    private static long i64LaneBin(String m, long a, long b) {
        if ("add".equals(m)) return a + b;
        if ("sub".equals(m)) return a - b;
        if ("mul".equals(m)) return a * b;
        if ("eq_mask".equals(m)) return a == b ? -1L : 0L;
        if ("lt_mask".equals(m)) return a < b ? -1L : 0L;
        if ("le_mask".equals(m)) return a <= b ? -1L : 0L;
        if ("gt_mask".equals(m)) return a > b ? -1L : 0L;
        return a >= b ? -1L : 0L;
    }
    private static long f64Mask(String m, long a, long b) {
        if ("eq_mask".equals(m)) return f64EqBits(a, b) ? -1L : 0L;
        String cmp = "lt_mask".equals(m) ? "<" : ("le_mask".equals(m) ? "<=" : ("gt_mask".equals(m) ? ">" : ">="));
        return f64Cmp(cmp, a, b) ? -1L : 0L;
    }
    private static long f64LaneBin(String m, long a, long b) {
        if ("min".equals(m)) return f64MinBits(a, b);
        if ("max".equals(m)) return f64MaxBits(a, b);
        String op = "add".equals(m) ? "+" : ("sub".equals(m) ? "-" : ("mul".equals(m) ? "*" : "/"));
        return f64Op(op, a, b).bits;
    }

    // ---- Formatting (exact keel_float.c + eval_value.keel parity) ----
    private static BigInteger pow10(int n) { return BigInteger.TEN.pow(n); }
    static String formatFloatBits(long bits) {
        if (isNanBits(bits)) return "NaN";
        if ((bits & EXP_MASK) == EXP_MASK) return bits < 0L ? "-inf" : "+inf";
        if ((bits & SIGN_MASK) == 0L) return bits < 0L ? "-0." : "0.";
        String sign = bits < 0L ? "-" : "";
        long absBits = bits & SIGN_MASK;
        double absF = Double.longBitsToDouble(absBits);
        int rawExp = (int) ((absBits >>> 52) & 0x7ffL);
        long frac = absBits & FRAC_MASK;
        long mant = rawExp == 0 ? frac : ((1L << 52) | frac);
        int e2 = rawExp == 0 ? -1074 : (rawExp - 1075);
        int exp10 = (int) Math.floor(Math.log10(absF));
        int p10 = 11 - exp10;
        BigInteger num = BigInteger.valueOf(mant);
        BigInteger den = BigInteger.ONE;
        if (e2 >= 0) num = num.shiftLeft(e2);
        else den = den.shiftLeft(-e2);
        if (p10 >= 0) num = num.multiply(pow10(p10));
        else den = den.multiply(pow10(-p10));
        BigInteger ten12 = pow10(12);
        BigInteger ten11 = pow10(11);
        while (num.compareTo(den.multiply(ten12)) >= 0) {
            exp10++;
            den = den.multiply(BigInteger.TEN);
        }
        while (num.compareTo(den.multiply(ten11)) < 0) {
            exp10--;
            num = num.multiply(BigInteger.TEN);
        }
        BigInteger[] qr = num.divideAndRemainder(den);
        long q = qr[0].longValue();
        int cmpHalf = qr[1].shiftLeft(1).compareTo(den);
        if (cmpHalf > 0 || (cmpHalf == 0 && (q & 1L) == 1L)) q++;
        if (q == 1000000000000L) {
            q = 100000000000L;
            exp10++;
        }
        String raw = Long.toString(q);
        int mlen = raw.length();
        while (mlen > 1 && raw.charAt(mlen - 1) == '0') mlen--;
        raw = raw.substring(0, mlen);
        if (exp10 < -4 || exp10 >= 12) {
            char es = exp10 >= 0 ? '+' : '-';
            int ea = exp10 >= 0 ? exp10 : -exp10;
            String ePart = (ea < 10 ? "0" : "") + ea;
            if (mlen == 1) return sign + raw.charAt(0) + "e" + es + ePart;
            return sign + raw.charAt(0) + "." + raw.substring(1) + "e" + es + ePart;
        }
        if (exp10 < 0) {
            StringBuilder sb = new StringBuilder();
            sb.append(sign).append("0.");
            for (int i = 0; i < -exp10 - 1; i++) sb.append('0');
            return sb.append(raw).toString();
        }
        if (exp10 + 1 >= mlen) {
            StringBuilder sb = new StringBuilder();
            sb.append(sign).append(raw);
            for (int i = 0; i < exp10 + 1 - mlen; i++) sb.append('0');
            return sb.append('.').toString();
        }
        int split = exp10 + 1;
        return sign + raw.substring(0, split) + "." + raw.substring(split);
    }
    private static String runeString(int cp) {
        return new String(Character.toChars(cp));
    }
    private static void appendQuoted(StringBuilder sb, byte[] raw) {
        appendQuotedSlice(sb, raw, 0, raw.length);
    }
    private static void appendQuotedSlice(StringBuilder sb, byte[] raw, int off, int len) {
        sb.append('"');
        for (int i = 0; i < len; i++) {
            int b = raw[off + i] & 0xff;
            if (b == '"') sb.append("\\\"");
            else if (b == '\\') sb.append("\\\\");
            else if (b == '\b') sb.append("\\b");
            else if (b == '\t') sb.append("\\t");
            else if (b == '\n') sb.append("\\n");
            else if (b == '\r') sb.append("\\r");
            else if (b >= 32 && b <= 126) sb.append((char) b);
            else {
                sb.append('\\');
                sb.append((char) ('0' + (b / 100)));
                sb.append((char) ('0' + ((b / 10) % 10)));
                sb.append((char) ('0' + (b % 10)));
            }
        }
        sb.append('"');
    }
    private static String showSimd(KSimd s) {
        StringBuilder sb = new StringBuilder();
        if (s.kind == 0) {
            sb.append("U8x16(");
            for (int i = 0; i < 16; i++) { if (i > 0) sb.append(", "); sb.append(u8Get(s.lo, s.hi, i)); }
            return sb.append(')').toString();
        }
        if (s.kind == 1) {
            sb.append("I32x4(");
            for (int i = 0; i < 4; i++) { if (i > 0) sb.append(", "); sb.append(i32Get(s.lo, s.hi, i)); }
            return sb.append(')').toString();
        }
        if (s.kind == 2) return "I64x2(" + s.lo + ", " + s.hi + ")";
        return "F64x2(" + formatFloatBits(s.lo) + ", " + formatFloatBits(s.hi) + ")";
    }
    private static String scalarString(Object v) {
        if (v == UNIT) return "unit";
        if (v instanceof Boolean) return ((Boolean) v).booleanValue() ? "true" : "false";
        if (v instanceof Long) return Long.toString(((Long) v).longValue());
        if (v instanceof KFloat) return formatFloatBits(((KFloat) v).bits);
        if (v instanceof KRune) return runeString(((KRune) v).code);
        if (v instanceof String) return (String) v;
        if (v instanceof KSimd) return showSimd((KSimd) v);
        throw new IllegalStateException("Show unsupported");
    }
    String showValue(Object v) {
        if (v == UNIT) return "unit";
        if (v instanceof Boolean) return ((Boolean) v).booleanValue() ? "true" : "false";
        if (v instanceof Long) return Long.toString(((Long) v).longValue());
        if (v instanceof KFloat) return formatFloatBits(((KFloat) v).bits);
        if (v instanceof KRune) return "'" + runeString(((KRune) v).code) + "'";
        if (v instanceof String) {
            StringBuilder sb = new StringBuilder();
            appendQuoted(sb, KeelIo.encodeUtf8((String) v));
            return sb.toString();
        }
        if (v instanceof KBytes) {
            KBytes b = (KBytes) v;
            StringBuilder sb = new StringBuilder("Bytes(");
            appendQuotedSlice(sb, b.data, b.start, b.len);
            return sb.append(')').toString();
        }
        if (v instanceof KSimd) return showSimd((KSimd) v);
        if (v instanceof KRange) {
            KRange r = (KRange) v;
            return r.start + (r.inclusive ? ".." : "..<") + r.stop;
        }
        if (v instanceof KFailure) {
            KFailure f = (KFailure) v;
            StringBuilder sb = new StringBuilder("Failure(");
            appendQuoted(sb, KeelIo.encodeUtf8(f.primary));
            sb.append(", [");
            for (int i = 0; i < f.supMsgs.length; i++) {
                if (i > 0) sb.append(", ");
                appendQuoted(sb, KeelIo.encodeUtf8(f.supMsgs[i]));
            }
            return sb.append("])").toString();
        }
        if (v instanceof KTuple) {
            KTuple tup = (KTuple) v;
            int n = tup.size();
            StringBuilder sb = new StringBuilder("(");
            for (int i = 0; i < n; i++) { if (i > 0) sb.append(", "); sb.append(showValue(tup.getObj(i))); }
            return sb.append(')').toString();
        }
        if (v instanceof KVariant) {
            KVariant va = (KVariant) v;
            if (va.arity == 0) return "." + va.tag;
            StringBuilder sb = new StringBuilder("." + va.tag + "(");
            for (int i = 0; i < va.arity; i++) { if (i > 0) sb.append(", "); sb.append(showValue(va.getObj(i))); }
            return sb.append(')').toString();
        }
        if (v instanceof KRecord) {
            KRecord r = (KRecord) v;
            StringBuilder sb = new StringBuilder("{");
            for (int i = 0; i < r.fields.length; i++) {
                if (i > 0) sb.append(", ");
                sb.append(r.fieldNames[i]).append(" = ").append(showValue(r.fields[i]));
            }
            return sb.append('}').toString();
        }
        if (v instanceof KList) {
            KList kl = (KList) v;
            int sz = kl.size();
            StringBuilder sb = new StringBuilder("[");
            for (int i = 0; i < sz; i++) { if (i > 0) sb.append(", "); sb.append(showValue(kl.getObj(i))); }
            return sb.append(']').toString();
        }
        if (v instanceof KSet) {
            ArrayList<KEntry> es = ((KSet) v).table.ordered;
            StringBuilder sb = new StringBuilder("Set[");
            for (int i = 0; i < es.size(); i++) { if (i > 0) sb.append(", "); sb.append(showValue(es.get(i).key)); }
            return sb.append(']').toString();
        }
        if (v instanceof KMap) {
            ArrayList<KEntry> es = ((KMap) v).table.ordered;
            StringBuilder sb = new StringBuilder("Map[");
            for (int i = 0; i < es.size(); i++) {
                if (i > 0) sb.append(", ");
                KEntry e = es.get(i);
                sb.append('(').append(showValue(e.key)).append(", ").append(showValue(e.item)).append(')');
            }
            return sb.append(']').toString();
        }
        if (v instanceof KClass) return "<" + ((KClass) v).owner + ">";
        if (v instanceof KMutable) return "<mutable collection>";
        if (v instanceof KBuilder) return "<builder>";
        if (v instanceof KSlice) return "<ByteSlice>";
        if (v instanceof KClosure) {
            FuncInfo fi = funcs.get(Integer.valueOf(((KClosure) v).fnId));
            return "<fn " + (fi != null ? fi.name : Integer.toString(((KClosure) v).fnId)) + ">";
        }
        if (v instanceof KEvidence) return "<witness " + ((KEvidence) v).name + ">";
        if (v instanceof KCell) return "<cell>";
        if (v instanceof KAtomic) return "<Atomic>";
        if (v instanceof KMutex) return "<Mutex>";
        if (v instanceof KGuard) return "<MutexGuard>";
        if (v instanceof KChannel) return "<Channel>";
        if (v instanceof KTask) return "<Task>";
        if (v instanceof KScope) return "<scope>";
        if (v instanceof KHashState) return "<HashState>";
        return String.valueOf(v);
    }

    // ---- Wave 2 & Wave 3 unboxed JVM fast-path helpers ----
    public static int canRunFast(KeelRt rt, Frame f) {
        return (!rt.bounded && rt.maxDepth > 260 && f.guards.isEmpty() && f.depth < 256) ? 1 : 0;
    }
    public static int frameDepth(Frame f) { return f.depth; }
    public static void checkDepth(KeelRt rt, int depth, int spanId) {
        if (depth > rt.maxDepth) panicAt(spanId, "stack overflow");
    }
    public static Object callSyncBridge(KeelRt rt, int fnId, Object[] args, int spanId, int depth) {
        ArrayList<Frame> stack = new ArrayList<Frame>();
        Ctrl res = rt.drive(stack, Ctrl.invoke(fnId, args, spanId, depth, new Cont(Cont.STORE)));
        if (res.kind == Ctrl.EXIT_OK) return res.val;
        if (res.kind == Ctrl.EXIT_ERR) throw new GuestPanic(res.err);
        throw new IllegalStateException("suspended sync call");
    }
    public static Object callIndirectSync(KeelRt rt, Object cloObj, Object[] extraArgs, int spanId, int depth) {
        KClosure cb = (KClosure) cloObj;
        Object[] callArgs = extraArgs.length == 0 ? cb.caps : concatArrays(cb.caps, extraArgs);
        return callSyncBridge(rt, cb.fnId, callArgs, spanId, depth);
    }
    public static Object callWitnessSync(KeelRt rt, int depth, int spanId, String method, Object[] args) {
        KEvidence ev = (KEvidence) args[0];
        String target = ev.name + "." + method;
        Integer tid = rt.funcByName.get(target);
        if (tid != null) {
            Object[] callArgs = concatArrays(ev.deps, Arrays.copyOfRange(args, 1, args.length));
            return callSyncBridge(rt, tid.intValue(), callArgs, spanId, depth + 1);
        }
        if ("show".equals(method)) return scalarString(args[1]);
        if ("eq".equals(method)) return Boolean.valueOf(rt.compareValue(spanId, depth, true, args[1], args[2]));
        if ("hash".equals(method)) {
            KHashState hs = (KHashState) args[2];
            hs.hash = rt.hashValue(spanId, depth, hs.hash, args[1]);
            return UNIT;
        }
        throw new IllegalStateException("unknown witness method: " + target);
    }
    public static Object constGetSync(KeelRt rt, String name, int spanId) {
        Object cached = rt.constCache.get(name);
        if (cached != null) return cached;
        panicAt(spanId, "missing constant " + name);
        return UNIT;
    }
    public static Object constGetIdx(KeelRt rt, int idx) {
        return rt.constSlots[idx];
    }
    public static long unboxI64(Object v) { return ((Long) v).longValue(); }
    public static double unboxF64(Object v) { return Double.longBitsToDouble(((KFloat) v).bits); }
    public static int unboxBool(Object v) { return ((Boolean) v).booleanValue() ? 1 : 0; }
    public static int unboxRune(Object v) { return ((KRune) v).code; }
    public static Object boxI64(long v) { return Long.valueOf(v); }
    public static Object boxF64(double v) { return new KFloat(Double.doubleToRawLongBits(v)); }
    public static Object boxBool(int v) { return Boolean.valueOf(v != 0); }
    public static Object boxRune(int v) { return (v >= 0 && v < 128) ? ASCII_RUNES[v] : new KRune(v); }

    public static long addI64(long a, long b, int spanId) {
        long r = a + b;
        if (((a ^ r) & (b ^ r)) < 0L) panicOverflow(spanId);
        return r;
    }
    public static long addPosI64(long a, int k, int spanId) {
        long r = a + (long) k;
        if (((a ^ r) & r) < 0L) panicOverflow(spanId);
        return r;
    }
    public static long subI64(long a, long b, int spanId) {
        long r = a - b;
        if (((a ^ b) & (a ^ r)) < 0L) panicOverflow(spanId);
        return r;
    }
    private static void checkMulSlow(long a, long b, long r, int spanId) {
        if ((b != 0L && r / b != a) || (a == Long.MIN_VALUE && b == -1L)) panicOverflow(spanId);
    }
    public static long mulI64(long a, long b, int spanId) {
        long r = a * b;
        if (((a | b) >>> 31) != 0L) checkMulSlow(a, b, r, spanId);
        return r;
    }
    private static long divSlow(long a, long b, int spanId) {
        if (b == 0L) panicDivZero(spanId);
        if (a == Long.MIN_VALUE && b == -1L) panicOverflow(spanId);
        return a / b;
    }
    public static long divI64(long a, long b, int spanId) {
        return (b > 0L || b < -1L) ? (a / b) : divSlow(a, b, spanId);
    }
    public static long remI64(long a, long b, int spanId) {
        if (b == 0L) panicDivZero(spanId);
        return a % b;
    }
    public static long negI64(long a, int spanId) {
        if (a == Long.MIN_VALUE) panicOverflow(spanId);
        return -a;
    }
    public static long shlI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) panicShiftRange(spanId);
        return a << (int) b;
    }
    public static long shrI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) panicShiftRange(spanId);
        return a >> (int) b;
    }
    public static long ushrI64(long a, long b, int spanId) {
        if ((b & ~63L) != 0L) panicShiftRange(spanId);
        return a >>> (int) b;
    }
    public static long f64ToInt(double f, int spanId) {
        double limit = 9223372036854775808.0;
        if (f != f || f < -limit || f >= limit) panicFloatToInt(spanId);
        return (long) f;
    }
    public static long f64ToBits(double f) { return Double.doubleToRawLongBits(f); }
    public static double f64FromBits(long bits) { return Double.longBitsToDouble(bits); }

    public static long kbytesLenI64(Object recv) { return (long) ((KBytes) recv).len; }
    public static long klistLenI64(Object recv) { return (long) ((KList) recv).size(); }
    public static long mutListLenI64(Object recv) { return (long) ((KList) ((KMutable) recv).content).size(); }
    public static long colLenI64(Object recv) {
        Object c = unwrapContents(recv);
        if (c instanceof KList) return (long) ((KList) c).size();
        if (c instanceof KBytes) return (long) ((KBytes) c).len;
        if (c instanceof KSlice) return (long) ((KSlice) c).len;
        return (long) colLen(c);
    }
    public static long kbytesGetI64(Object recv, long idx, int spanId) {
        return ((KBytes) recv).getU8(idx, spanId);
    }
    public static long kbytesGetOffI64(Object recv, long base, int off, int spanId) {
        return ((KBytes) recv).getU8Off(base, off, spanId);
    }
    public static long kbytesGetU64LE(Object recv, long off, int spanId) {
        return ((KBytes) recv).getU64LE(off, spanId);
    }
    public static long bytesGetI64(Object recv, long idx, int spanId) {
        if (recv instanceof KBytes) return ((KBytes) recv).getU8(idx, spanId);
        return bytesGetSlow(recv, idx, spanId);
    }
    private static long bytesGetSlow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KBytes) return ((KBytes) c).getU8(idx, spanId);
        KSlice s = (KSlice) c;
        if (idx < 0L || idx >= (long) s.len) panicOob(spanId);
        return (long) (s.data[s.start + (int) idx] & 0xff);
    }
    public static long klistGetI64(Object recv, long idx, int spanId) {
        return ((KList) recv).fastGetI64(idx, spanId);
    }
    public static long klistGetAtI64(Object recv, int idx, int spanId) {
        return ((KList) recv).getAtI64(idx, spanId);
    }
    public static double klistGetF64(Object recv, long idx, int spanId) {
        return ((KList) recv).fastGetF64(idx, spanId);
    }
    public static Object klistGetObj(Object recv, long idx, int spanId) {
        return ((KList) recv).fastGetObj(idx, spanId);
    }
    public static Object klistGetAtObj(Object recv, int idx, int spanId) {
        return ((KList) recv).getAtObj(idx, spanId);
    }
    public static long mutListGetI64(Object recv, long idx, int spanId) {
        return ((KList) ((KMutable) recv).content).fastGetI64(idx, spanId);
    }
    public static double mutListGetF64(Object recv, long idx, int spanId) {
        return ((KList) ((KMutable) recv).content).fastGetF64(idx, spanId);
    }
    public static Object mutListGetObj(Object recv, long idx, int spanId) {
        return ((KList) ((KMutable) recv).content).fastGetObj(idx, spanId);
    }
    public static long listGetI64(Object recv, long idx, int spanId) {
        if (recv instanceof KList) return ((KList) recv).fastGetI64(idx, spanId);
        if (recv instanceof KMutable) return ((KList) ((KMutable) recv).content).fastGetI64(idx, spanId);
        return listGetI64Slow(recv, idx, spanId);
    }
    private static long listGetI64Slow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KList) return ((KList) c).fastGetI64(idx, spanId);
        return bytesGetSlow(c, idx, spanId);
    }
    public static double listGetF64(Object recv, long idx, int spanId) {
        return ((KList) unwrapContents(recv)).fastGetF64(idx, spanId);
    }
    public static Object listGetObj(Object recv, long idx, int spanId) {
        if (recv instanceof KList) return ((KList) recv).fastGetObj(idx, spanId);
        return listGetObjSlow(recv, idx, spanId);
    }
    private static Object listGetObjSlow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KList) return ((KList) c).fastGetObj(idx, spanId);
        return Long.valueOf(bytesGetSlow(c, idx, spanId));
    }
    public static void mutListWriteI64(Object recv, long idx, long val, int spanId) {
        KMutable m = (KMutable) recv;
        ((KList) m.content).fastSetI64(idx, val, spanId);
        m.version++;
    }
    public static void mutListWriteF64(Object recv, long idx, double val, int spanId) {
        KMutable m = (KMutable) recv;
        ((KList) m.content).fastSetF64(idx, val, spanId);
        m.version++;
    }
    public static void mutListSetI64(Object recv, long idx, long val, int spanId) {
        if (recv instanceof KMutable) { mutListWriteI64(recv, idx, val, spanId); return; }
        ((KList) unwrapContents(recv)).fastSetI64(idx, val, spanId);
    }
    public static void mutListSetF64(Object recv, long idx, double val, int spanId) {
        if (recv instanceof KMutable) { mutListWriteF64(recv, idx, val, spanId); return; }
        ((KList) unwrapContents(recv)).fastSetF64(idx, val, spanId);
    }
    public static void mutListSetObj(Object recv, long idx, Object val, int spanId) {
        KList l = (KList) unwrapContents(recv);
        int i = checkIndex(spanId, l.size(), idx);
        l.setObj(i, val);
        bumpVersion(recv);
    }
    private static KList unwrapListBuilder(Object recv) {
        KBuilder b = (KBuilder) recv;
        if (b.frozen) panicFrozen();
        return (KList) b.inner;
    }
    public static void mutListAddI64(Object recv, long val) {
        KMutable m = (KMutable) recv;
        ((KList) m.content).pushI64(val);
        m.version++;
    }
    public static void mutListAddF64(Object recv, double val) {
        KMutable m = (KMutable) recv;
        ((KList) m.content).pushF64(val);
        m.version++;
    }
    public static void mutListAddObj(Object recv, Object val) {
        KMutable m = (KMutable) recv;
        ((KList) m.content).pushObj(val);
        m.version++;
    }
    public static void listBuilderAddI64(Object recv, long val) { unwrapListBuilder(recv).pushI64(val); }
    public static void listBuilderAddF64(Object recv, double val) { unwrapListBuilder(recv).pushF64(val); }
    public static void listBuilderAddObj(Object recv, Object val) { unwrapListBuilder(recv).pushObj(val); }
    public static void mutListPushI64(Object recv, long val) {
        if (recv instanceof KMutable) { mutListAddI64(recv, val); return; }
        unwrapListBuilder(recv).pushI64(val);
    }
    public static void mutListPushF64(Object recv, double val) {
        if (recv instanceof KMutable) { mutListAddF64(recv, val); return; }
        unwrapListBuilder(recv).pushF64(val);
    }
    public static void mutListPushObj(Object recv, Object val) {
        if (recv instanceof KMutable) { mutListAddObj(recv, val); return; }
        unwrapListBuilder(recv).pushObj(val);
    }
    public static Object mutListPopObj(Object recv) {
        Object inner = unwrapContents(recv);
        KList l = (KList) inner;
        if (l.kind == KList.KIND_I64) {
            if (l.len == 0) return OPT_NONE;
            long v = l.i64[--l.len];
            bumpVersion(recv);
            return someI64(v);
        }
        if (l.kind == KList.KIND_F64) {
            if (l.len == 0) return OPT_NONE;
            double v = l.f64[--l.len];
            bumpVersion(recv);
            return someF64(v);
        }
        Object last = l.popObj();
        if (last == null) return OPT_NONE;
        bumpVersion(recv);
        return some(last);
    }
    public static Object listMakeI64(long[] vals) {
        KList l = KList.newI64(vals.length);
        System.arraycopy(vals, 0, l.i64, 0, vals.length);
        l.len = vals.length;
        return l;
    }
    public static Object listMakeF64(double[] vals) {
        KList l = KList.newF64(vals.length);
        System.arraycopy(vals, 0, l.f64, 0, vals.length);
        l.len = vals.length;
        return l;
    }
    public static Object recordGetObj(Object recv, int idx) { return ((KRecord) recv).fields[idx]; }
    public static long recordGetI64(Object recv, int idx) { return ((Long) ((KRecord) recv).fields[idx]).longValue(); }
    public static double recordGetF64(Object recv, int idx) { return Double.longBitsToDouble(((KFloat) ((KRecord) recv).fields[idx]).bits); }
    public static Object classGetObj(Object recv, int idx) { return ((KClass) recv).getField(idx); }
    public static long classGetI64(Object recv, int idx) { return ((KClass) recv).getFieldI64(idx); }
    public static double classGetF64(Object recv, int idx) { return ((KClass) recv).getFieldF64(idx); }
    public static void classSetObj(Object recv, int idx, Object val) { ((KClass) recv).setFieldObj(idx, val); }
    public static void classSetI64(Object recv, int idx, long val) { ((KClass) recv).setFieldI64(idx, val); }
    public static void classSetF64(Object recv, int idx, double val) { ((KClass) recv).setFieldF64(idx, val); }
    public static Object fieldGetIdx(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KRecord) return ((KRecord) c).fields[idx];
        return ((KClass) c).getField(idx);
    }
    public static long fieldGetIdxI64(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KRecord) return ((Long) ((KRecord) c).fields[idx]).longValue();
        return ((KClass) c).getFieldI64(idx);
    }
    public static double fieldGetIdxF64(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KRecord) return Double.longBitsToDouble(((KFloat) ((KRecord) c).fields[idx]).bits);
        return ((KClass) c).getFieldF64(idx);
    }
    public static void fieldSetIdx(Object recv, int idx, Object val) {
        ((KClass) unwrapContents(recv)).setFieldObj(idx, val);
    }
    public static void fieldSetIdxI64(Object recv, int idx, long val) {
        ((KClass) unwrapContents(recv)).setFieldI64(idx, val);
    }
    public static void fieldSetIdxF64(Object recv, int idx, double val) {
        ((KClass) unwrapContents(recv)).setFieldF64(idx, val);
    }
    public static int tagIsBool(Object v, String tag) {
        String vt = ((KVariant) v).tag;
        return (vt == tag || vt.equals(tag)) ? 1 : 0;
    }
    public static String variantTag(Object v) {
        return ((KVariant) v).tag;
    }
    public static int strTagEq(Object a, String b) {
        return (a == b || ((String) a).equals(b)) ? 1 : 0;
    }
    public static int muxIdx(long idx, int limit) {
        int m = (int) ((idx >> 63) | (((long) (limit - 1) - idx) >> 63));
        return ((int) idx & ~m) | (limit & m);
    }
    public static Object variant0(String owner, String tag) {
        if ("Option".equals(owner) && "None".equals(tag)) return OPT_NONE;
        return KVariant.of0(owner, tag);
    }
    public static Object variant1(String owner, String tag, Object a0) {
        return KVariant.of1(owner, tag, a0);
    }
    public static Object variant1I64(String owner, String tag, long a0) {
        return KVariant.of1J(owner, tag, a0);
    }
    public static Object variant1F64(String owner, String tag, double a0) {
        return KVariant.of1D(owner, tag, a0);
    }
    public static Object variant2(String owner, String tag, Object a0, Object a1) {
        return KVariant.of2(owner, tag, a0, a1);
    }
    public static Object variant3(String owner, String tag, Object a0, Object a1, Object a2) {
        return KVariant.of3(owner, tag, a0, a1, a2);
    }
    public static Object variantOOJ(String owner, String tag, Object a0, Object a1, long a2) {
        return KVariant.ofOOJ(owner, tag, a0, a1, a2);
    }
    public static long payloadI64(Object v, int idx) { return ((KVariant) v).getI64(idx); }
    public static double payloadF64(Object v, int idx) { return ((KVariant) v).getF64(idx); }
    public static int payloadBool(Object v, int idx) { return ((Boolean) ((KVariant) v).getObj(idx)).booleanValue() ? 1 : 0; }
    public static int payloadRune(Object v, int idx) { return ((KRune) ((KVariant) v).getObj(idx)).code; }

    public static Object tupleMake2(Object a0, Object a1) { return new KTuple(a0, a1); }
    public static Object tupleMakeJJ(long a0, long a1) { return KTuple.ofJJ(a0, a1); }
    public static long tupleGetI64(Object t, int idx) { return ((KTuple) t).getI64(idx); }
    public static double tupleGetF64(Object t, int idx) { return ((KTuple) t).getF64(idx); }

    public static Object constructIdx(KeelRt rt, int schemaId, Object[] args) {
        SchemaInfo sc = rt.schemaById.get(schemaId);
        return sc.kind == 1 ? new KClass(sc.name, sc.fields, args) : new KRecord(sc.name, sc.fields, args);
    }
    public static Object constructIdx1(KeelRt rt, int schemaId, Object a0) {
        return constructIdx(rt, schemaId, new Object[] { a0 });
    }
    public static Object constructIdx2(KeelRt rt, int schemaId, Object a0, Object a1) {
        return constructIdx(rt, schemaId, new Object[] { a0, a1 });
    }
    public static Object constructIdx3(KeelRt rt, int schemaId, Object a0, Object a1, Object a2) {
        return constructIdx(rt, schemaId, new Object[] { a0, a1, a2 });
    }

    public static Object builderNewSimple(int kind) {
        return builderNew(kind, EMPTY_OBJS);
    }
    private static KByteBuilder unwrapByteBuilder(Object bObj) {
        KBuilder b = (KBuilder) bObj;
        if (b.frozen) panicFrozen();
        return (KByteBuilder) b.inner;
    }
    public static void byteBuilderPushByte(Object bObj, long byteVal, int spanId) {
        if ((byteVal & ~255L) != 0L) panicByteRange(spanId);
        unwrapByteBuilder(bObj).fastPush((byte) byteVal);
    }
    public static void byteBuilderSetByte(Object bObj, long idx, long byteVal, int spanId) {
        KBuilder b = (KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KByteBuilder bb = (KByteBuilder) b.inner;
        int i = checkIndex(spanId, bb.len, idx);
        int bv = checkByte(spanId, byteVal);
        bb.buf[i] = (byte) bv;
    }
    public static void byteBuilderPushString(Object bObj, Object sObj) {
        KBuilder b = (KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KByteBuilder bb = (KByteBuilder) b.inner;
        String s = (String) sObj;
        int slen = s.length();
        if (slen == 0) return;
        bb.ensure(slen);
        byte[] buf = bb.buf;
        int pos = bb.len;
        for (int i = 0; i < slen; i++) {
            char c = s.charAt(i);
            if (c >= 0x80) {
                bb.len = pos;
                byte[] tail = KeelIo.encodeUtf8(s.substring(i));
                bb.pushBytes(tail, 0, tail.length);
                return;
            }
            buf[pos++] = (byte) c;
        }
        bb.len = pos;
    }
    public static void byteBuilderPushSlice(Object bObj, Object sliceObj) {
        KBuilder b = (KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KBytes view = asView(sliceObj);
        ((KByteBuilder) b.inner).pushBytes(view.data, view.start, view.len);
    }

    public static Object strEmptyBytes() { return EMPTY_KBYTES; }
    public static Object strToBytes(Object sObj) {
        String s = (String) unwrapContents(sObj);
        int n = s.length();
        if (n == 0) return EMPTY_KBYTES;
        byte[] out = new byte[n];
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c >= 0x80) {
                byte[] full = KeelIo.encodeUtf8(s);
                return new KBytes(full, 0, full.length);
            }
            out[i] = (byte) c;
        }
        return new KBytes(out, 0, n);
    }
    public static long strByteLen(Object sObj) {
        String s = (String) unwrapContents(sObj);
        int ulen = utf8ByteLen(s);
        return ulen >= 0 ? (long) ulen : (long) KeelIo.encodeUtf8(s).length;
    }
    public static Object strConcat(Object aObj, Object bObj) {
        return ((String) aObj).concat((String) bObj);
    }
    public static Object strRunes(Object sObj) {
        return runesOf((String) sObj, false);
    }
    public static long strRuneLen(Object sObj) {
        String s = (String) sObj;
        if (utf8ByteLen(s) < 0) return (long) runesOf(s, false).size();
        int n = s.length();
        long count = 0L;
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c >= 0xd800 && c <= 0xdbff) i++;
            count++;
        }
        return count;
    }
    public static Object strRuneSpans(Object sObj) {
        return runesOf((String) sObj, true);
    }
    public static Object bytesToStrResult(Object bObj) {
        KBytes b = (KBytes) unwrapContents(bObj);
        try {
            return ok(KeelIo.decodeUtf8Strict(b.data, b.start, b.len));
        } catch (CharacterCodingException e) {
            return err("invalid UTF-8");
        }
    }
    public static Object showI64(long v) { return Long.toString(v); }
    public static Object showF64(double v) { return formatFloatBits(Double.doubleToRawLongBits(v)); }
    public static Object showBool(int v) { return v != 0 ? "true" : "false"; }
    public static Object showRune(int cp) { return runeString(cp); }
    public static Object showObj(Object v) { return scalarString(v); }

    public static void hashWriteInt(Object hsObj, long v) {
        KHashState hs = (KHashState) unwrapContents(hsObj);
        hs.hash = fnvWriteInt(hs.hash, v);
    }
    public static void hashWriteBytes(Object hsObj, Object bObj) {
        KHashState hs = (KHashState) unwrapContents(hsObj);
        KBytes b = asView(bObj);
        hs.hash = fnvWriteBytes(hs.hash, 0x42, b.data, b.start, b.len);
    }

    public static Object listGetOptObj(Object recv, long idx) {
        KList l = (KList) unwrapContents(recv);
        if (idx < 0L || idx >= (long) l.size()) return OPT_NONE;
        if (l.kind == KList.KIND_I64) return someI64(l.i64[(int) idx]);
        if (l.kind == KList.KIND_F64) return someF64(l.f64[(int) idx]);
        return some(l.getObj((int) idx));
    }
    public static Object listJoin(Object recv, Object sepObj) {
        KList l = (KList) unwrapContents(recv);
        String sep = (String) sepObj;
        int sz = l.size();
        if (sz == 0) return "";
        if (sz == 1) return (String) l.getObj(0);
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < sz; i++) {
            if (i > 0) sb.append(sep);
            sb.append((String) l.getObj(i));
        }
        return sb.toString();
    }
    public static Object colSnapshot(Object recv) {
        Object c = unwrapContents(recv);
        if (c instanceof KList) return ((KList) c).copy();
        if (c instanceof KSet) return new KSet(((KSet) c).table.copy());
        return new KMap(((KMap) c).table.copy());
    }
    public static Object mapEntries(Object recv) {
        KTable t = ((KMap) unwrapContents(recv)).table;
        int n = t.ordered.size();
        ArrayList<Object> out = new ArrayList<Object>(n);
        for (int i = 0; i < n; i++) {
            KEntry e = t.ordered.get(i);
            out.add(new KTuple(e.key, e.item));
        }
        return new KList(out);
    }
    public static Object mapInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) {
        KTable t = ((KMap) unwrapContents(rawRecv)).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = rt.tableLookup(spanId, depth, t, h, key);
        Object prev = found != null ? some(found.item) : OPT_NONE;
        if (found == null) t.add(h, key, val);
        else found.item = val;
        bumpVersion(rawRecv);
        return prev;
    }
    public static int setInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KTable t = ((KSet) unwrapContents(rawRecv)).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = rt.tableLookup(spanId, depth, t, h, key);
        if (found != null) return 0;
        t.add(h, key, UNIT);
        bumpVersion(rawRecv);
        return 1;
    }
    public static Object mapGetSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KTable t = ((KMap) unwrapContents(rawRecv)).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = rt.tableLookup(spanId, depth, t, h, key);
        return found != null ? some(found.item) : OPT_NONE;
    }
    public static int colContainsSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        Object c = unwrapContents(rawRecv);
        KTable t = c instanceof KSet ? ((KSet) c).table : ((KMap) c).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        return rt.tableLookup(spanId, depth, t, h, key) != null ? 1 : 0;
    }
    public static Object mapRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KTable t = ((KMap) unwrapContents(rawRecv)).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = rt.tableLookup(spanId, depth, t, h, key);
        if (found == null) return OPT_NONE;
        t.remove(found);
        bumpVersion(rawRecv);
        return some(found.item);
    }
    public static int setRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KTable t = ((KSet) unwrapContents(rawRecv)).table;
        long h = rt.hashValue(spanId, depth, FNV_OFFSET, key);
        KEntry found = rt.tableLookup(spanId, depth, t, h, key);
        if (found == null) return 0;
        t.remove(found);
        bumpVersion(rawRecv);
        return 1;
    }

    public static long wrappingDivI64(long x, long y, int spanId) {
        if (y == 0L) panicAt(spanId, "division by zero");
        return x / y;
    }
    public static long wrappingRemI64(long x, long y, int spanId) {
        if (y == 0L) panicAt(spanId, "division by zero");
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
        if (y == 0L) panicAt(spanId, "division by zero");
        if (x == Long.MIN_VALUE && y == -1L) return Long.MAX_VALUE;
        return x / y;
    }
    public static Object checkedNegOpt(long x) {
        return x == Long.MIN_VALUE ? OPT_NONE : someI64(-x);
    }
    public static Object checkedAddOpt(long x, long y) {
        long r = x + y;
        return ((x ^ r) & (y ^ r)) < 0L ? OPT_NONE : someI64(r);
    }
    public static Object checkedSubOpt(long x, long y) {
        long r = x - y;
        return ((x ^ y) & (x ^ r)) < 0L ? OPT_NONE : someI64(r);
    }
    public static Object checkedMulOpt(long x, long y) {
        return mulOverflows(x, y) ? OPT_NONE : someI64(x * y);
    }
    public static Object checkedDivOpt(long x, long y) {
        return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? OPT_NONE : someI64(x / y);
    }
    public static Object checkedRemOpt(long x, long y) {
        return (y == 0L || (x == Long.MIN_VALUE && y == -1L)) ? OPT_NONE : someI64(x % y);
    }
    public static Object checkedShlOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? OPT_NONE : someI64(x << (int) y);
    }
    public static Object checkedShrOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? OPT_NONE : someI64(x >> (int) y);
    }
    public static Object checkedUshrOpt(long x, long y) {
        return (y < 0L || y >= 64L) ? OPT_NONE : someI64(x >>> (int) y);
    }
    public static Object makeRange(long start, long stop, int incl) {
        return new KRange(start, stop, incl != 0);
    }
    public static int strCmp(Object a, Object b) {
        return compareStrings((String) a, (String) b);
    }
    public static int eqSync(KeelRt rt, int depth, int spanId, Object a, Object b) {
        return rt.compareValue(spanId, depth, false, a, b) ? 1 : 0;
    }
    public static void panicMsg(int spanId, Object msg) {
        panicAt(spanId, (String) msg);
    }
    public static Object collectionMemberSync(KeelRt rt, int depth, int spanId, String op, Object[] args) {
        return rt.collectionMember(spanId, depth, op, args);
    }

    private static Object[] concatArgs(Object[] a, Object b) {
        Object[] out = Arrays.copyOf(a, a.length + 1);
        out[a.length] = b;
        return out;
    }
    private static Object[] concatArgs2(Object[] a, Object b, Object c) {
        Object[] out = Arrays.copyOf(a, a.length + 2);
        out[a.length] = b;
        out[a.length + 1] = c;
        return out;
    }
    private static Object[] concatArrays(Object[] a, Object[] b) {
        if (a.length == 0) return b;
        if (b.length == 0) return a;
        Object[] out = Arrays.copyOf(a, a.length + b.length);
        System.arraycopy(b, 0, out, a.length, b.length);
        return out;
    }
}
