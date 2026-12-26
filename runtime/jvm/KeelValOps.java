import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.concurrent.ConcurrentHashMap;

/** Record/variant/tuple construction, field access, FNV-1a hashing, structural equality, and formatting. */
final class KeelValOps {
    private KeelValOps() {}

    static final int ZERO_VARIANT_CACHE_MAX = 1024;
    static final ConcurrentHashMap<String, KeelRt.KVariant> ZERO_VARIANTS =
        new ConcurrentHashMap<String, KeelRt.KVariant>();
    public static void moveEdge(Object[] slots, int[] dsts, int[] srcs) {
        int n = srcs.length;
        switch (n) {
            case 0: return;
            case 1: slots[dsts[0]] = slots[srcs[0]]; return;
            case 2: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]];
                slots[dsts[0]] = t0; slots[dsts[1]] = t1;
                return;
            }
            case 3: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]], t2 = slots[srcs[2]];
                slots[dsts[0]] = t0; slots[dsts[1]] = t1; slots[dsts[2]] = t2;
                return;
            }
            case 4: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]], t2 = slots[srcs[2]], t3 = slots[srcs[3]];
                slots[dsts[0]] = t0; slots[dsts[1]] = t1; slots[dsts[2]] = t2; slots[dsts[3]] = t3;
                return;
            }
            default: moveEdgeMany(slots, dsts, srcs, n);
        }
    }
    private static void moveEdgeMany(Object[] slots, int[] dsts, int[] srcs, int n) {
        Object[] tmp = new Object[n];
        for (int i = 0; i < n; i++) tmp[i] = slots[srcs[i]];
        for (int i = 0; i < dsts.length; i++) slots[dsts[i]] = tmp[i];
    }
    public static void resetTail(Object[] slots, int[] dsts, int[] srcs) {
        int n = srcs.length;
        switch (n) {
            case 0: Arrays.fill(slots, null); return;
            case 1: {
                Object t0 = slots[srcs[0]];
                Arrays.fill(slots, null);
                slots[dsts[0]] = t0;
                return;
            }
            case 2: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]];
                Arrays.fill(slots, null);
                slots[dsts[0]] = t0; slots[dsts[1]] = t1;
                return;
            }
            case 3: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]], t2 = slots[srcs[2]];
                Arrays.fill(slots, null);
                slots[dsts[0]] = t0; slots[dsts[1]] = t1; slots[dsts[2]] = t2;
                return;
            }
            case 4: {
                Object t0 = slots[srcs[0]], t1 = slots[srcs[1]], t2 = slots[srcs[2]], t3 = slots[srcs[3]];
                Arrays.fill(slots, null);
                slots[dsts[0]] = t0; slots[dsts[1]] = t1; slots[dsts[2]] = t2; slots[dsts[3]] = t3;
                return;
            }
            default: resetTailMany(slots, dsts, srcs, n);
        }
    }
    private static void resetTailMany(Object[] slots, int[] dsts, int[] srcs, int n) {
        Object[] tmp = new Object[n];
        for (int i = 0; i < n; i++) tmp[i] = slots[srcs[i]];
        Arrays.fill(slots, null);
        for (int i = 0; i < dsts.length; i++) slots[dsts[i]] = tmp[i];
    }
    public static int tagIndex(Object v, String[] tags) {
        String tag = ((KeelRt.KVariant) v).tag;
        for (int i = 0; i < tags.length; i++) {
            if (tags[i].equals(tag)) return i;
        }
        return tags.length;
    }
    public static Object tupleMake(Object[] args) { return new KeelRt.KTuple(args); }
    public static Object tupleGet(Object t, int idx) { return ((KeelRt.KTuple) t).getObj(idx); }
    public static Object construct(KeelRt rt, String name, Object[] args) {
        KeelRt.SchemaInfo sc = rt.schemas.get(name);
        if (sc.kind == 1) return new KeelRt.KClass(name, sc.fields, args);
        return new KeelRt.KRecord(name, sc.fields, args);
    }
    public static Object fieldGet(int spanId, String name, Object recv) {
        Object c = KeelColOps.unwrapContents(recv);
        if (c instanceof KeelRt.KRecord) {
            KeelRt.KRecord r = (KeelRt.KRecord) c;
            for (int i = 0; i < r.fieldNames.length; i++) if (r.fieldNames[i].equals(name)) return r.fields[i];
        } else if (c instanceof KeelRt.KClass) {
            KeelRt.KClass cl = (KeelRt.KClass) c;
            for (int i = 0; i < cl.fieldNames.length; i++) if (cl.fieldNames[i].equals(name)) return cl.getField(i);
        } else if (c instanceof KeelRt.KFailure) {
            KeelRt.KFailure f = (KeelRt.KFailure) c;
            if ("primary".equals(name)) return f.primary;
            if ("suppressed".equals(name)) {
                ArrayList<Object> list = new ArrayList<Object>(f.supMsgs.length);
                for (int i = 0; i < f.supMsgs.length; i++) list.add(f.supMsgs[i]);
                return new KeelRt.KList(list);
            }
        } else if (c instanceof KeelRt.KRange) {
            KeelRt.KRange r = (KeelRt.KRange) c;
            if ("start".equals(name)) return Long.valueOf(r.start);
            if ("stop".equals(name)) return Long.valueOf(r.stop);
            if ("inclusive".equals(name)) return Boolean.valueOf(r.inclusive);
            if ("len".equals(name)) {
                if (r.stop < r.start) KeelRt.panicAt(spanId, "range length overflow");
                long diff = KeelScalarSimdOps.checkedSub(spanId, "range length overflow", r.stop, r.start);
                return Long.valueOf(r.inclusive ? KeelScalarSimdOps.checkedAdd(spanId, "range length overflow", diff, 1L) : diff);
            }
        } else if ("len".equals(name)) {
            return Long.valueOf((long) KeelColOps.colLen(c));
        }
        throw new IllegalStateException("fieldGet failed: " + name);
    }
    public static Object fieldSet(String name, Object recv, Object val) {
        Object target = recv;
        if (recv instanceof KeelRt.KBuilder) {
            KeelRt.KBuilder b = (KeelRt.KBuilder) recv;
            if (b.frozen) throw new IllegalStateException("frozen builder");
            KeelRt.KRecord old = (KeelRt.KRecord) b.inner;
            Object[] nf = Arrays.copyOf(old.fields, old.fields.length);
            for (int i = 0; i < old.fieldNames.length; i++) if (old.fieldNames[i].equals(name)) nf[i] = val;
            b.inner = new KeelRt.KRecord(old.owner, old.fieldNames, nf);
            return KeelRt.UNIT;
        }
        KeelRt.KClass cl = (KeelRt.KClass) target;
        for (int i = 0; i < cl.fieldNames.length; i++) if (cl.fieldNames[i].equals(name)) cl.setFieldObj(i, val);
        return KeelRt.UNIT;
    }
    public static Object copyRecord(String[] names, Object[] args) {
        KeelRt.KRecord old = (KeelRt.KRecord) args[0];
        Object[] nf = Arrays.copyOf(old.fields, old.fields.length);
        for (int j = 0; j < names.length; j++) {
            String key = names[j];
            for (int i = 0; i < old.fieldNames.length; i++) if (old.fieldNames[i].equals(key)) nf[i] = args[j + 1];
        }
        return new KeelRt.KRecord(old.owner, old.fieldNames, nf);
    }
    public static Object variant(String owner, String tag, Object[] args) {
        return KeelRt.KVariant.ofArr(owner, tag, args);
    }
    public static Object tagIs(Object v, String tag) {
        String vt = ((KeelRt.KVariant) v).tag;
        return Boolean.valueOf(vt == tag || vt.equals(tag));
    }
    static final long FNV_P = KeelRt.FNV_PRIME;
    static final long FNV_P2 = FNV_P * FNV_P;
    static final long FNV_P4 = FNV_P2 * FNV_P2;
    static final long FNV_P6 = FNV_P4 * FNV_P2;
    static final long FNV_P7 = FNV_P6 * FNV_P;
    static final long FNV_P8 = FNV_P4 * FNV_P4;
    static final long FNV_INT_TAG = (KeelRt.FNV_OFFSET ^ 3L) * FNV_P;
    static long fnvByte(long h, int b) { return (h ^ (long) (b & 0xff)) * FNV_P; }
    static long fnvWord(long h, long n) {
        long hi = n >>> 8;
        if (hi == 0L) return (h ^ n) * FNV_P8;
        long s = (h ^ (n & 0xffL)) * FNV_P;
        long hi2 = hi >>> 8;
        if (hi2 == 0L) return (s ^ hi) * FNV_P7;
        return fnvWordWide(s, hi);
    }
    private static long fnvWordWide(long s, long hi) {
        s = (s ^ (hi & 0xffL)) * FNV_P;
        s = (s ^ ((hi >>> 8) & 0xffL)) * FNV_P;
        s = (s ^ ((hi >>> 16) & 0xffL)) * FNV_P;
        long top = hi >>> 24;
        if (top == 0L) return s * FNV_P4;
        s = (s ^ (top & 0xffL)) * FNV_P;
        s = (s ^ ((top >>> 8) & 0xffL)) * FNV_P;
        s = (s ^ ((top >>> 16) & 0xffL)) * FNV_P;
        return (s ^ (top >>> 24)) * FNV_P;
    }
    static long fnvWriteInt(long h, long n) { return fnvWord(fnvByte(h, 3), n); }
    static long fnvIntKey(long n) { return fnvWord(FNV_INT_TAG, n); }
    static long fnvWriteBytes(long h, int tag, byte[] data, int off, int len) {
        long s = fnvWord(fnvByte(h, tag), (long) len);
        for (int i = 0; i < len; i++) s = fnvByte(s, data[off + i] & 0xff);
        return s;
    }
    static long seqHash(KeelRt rt, int spanId, int depth, long h, int tag, ArrayList<Object> xs) {
        long s = fnvWord(fnvByte(h, tag), (long) xs.size());
        for (int i = 0; i < xs.size(); i++) s = hashValue(rt, spanId, depth, s, xs.get(i));
        return s;
    }
    static long tupleHash(KeelRt rt, int spanId, int depth, long h, KeelRt.KTuple tup) {
        int n = tup.size();
        long s = fnvWord(fnvByte(h, 0x18), (long) n);
        if (tup.kind == 2) {
            s = fnvWriteInt(s, tup.p0);
            return fnvWriteInt(s, tup.p1);
        }
        for (int i = 0; i < n; i++) s = hashValue(rt, spanId, depth, s, tup.getObj(i));
        return s;
    }
    static long tableHash(KeelRt rt, int spanId, int depth, long h, KeelRt.KTable t, boolean isMap) {
        long sum = 0L;
        int n = t.count;
        if (n > 0) {
            long[] th = t.hashes;
            long[] tvi = t.itemI64;
            if (t.buckets == null) {
                Object[] tk = t.keys;
                for (int cur = 0; cur < n; cur++) {
                    long eh = th[cur];
                    long ent;
                    if (isMap) {
                        Object ev = tk[cur + KeelRt.KTable.SMALL_CAP];
                        long vh = fnvWord(KeelRt.FNV_OFFSET, eh);
                        ent = ev == KeelRt.UNBOXED_I64 ? fnvWriteInt(vh, tvi[cur]) : hashValue(rt, spanId, depth, vh, ev);
                    } else {
                        ent = eh;
                    }
                    sum += ent;
                }
            } else {
                int[] on = t.orderNext;
                Object[] tv = t.items;
                for (int cur = t.orderHead; cur >= 0; cur = on[cur]) {
                    long eh = th[cur];
                    long ent;
                    if (isMap) {
                        Object ev = tv[cur];
                        long vh = fnvWord(KeelRt.FNV_OFFSET, eh);
                        ent = ev == KeelRt.UNBOXED_I64 ? fnvWriteInt(vh, tvi[cur]) : hashValue(rt, spanId, depth, vh, ev);
                    } else {
                        ent = eh;
                    }
                    sum += ent;
                }
            }
        }
        return fnvWord(fnvWord(fnvByte(h, isMap ? 0x16 : 0x15), (long) n), sum);
    }
    static int resolveNominalHashFn(KeelRt rt, String owner) {
        if (owner == rt.lastHashOwner) return rt.lastHashFnId;
        int fnId = rt.funcByName.get(owner + ".hash").intValue();
        rt.lastHashOwner = owner;
        rt.lastHashFnId = fnId;
        return fnId;
    }
    static int resolveNominalEqFn(KeelRt rt, String owner) {
        if (owner == rt.lastEqOwner) return rt.lastEqFnId;
        int fnId = rt.funcByName.get(owner + ".eq").intValue();
        rt.lastEqOwner = owner;
        rt.lastEqFnId = fnId;
        return fnId;
    }
    static long nominalHash(KeelRt rt, int spanId, int depth, long h, String owner, Object key) {
        int fnId = resolveNominalHashFn(rt, owner);
        KeelRt.KHashState hs = new KeelRt.KHashState(h);
        KeelSchedOps.callSyncBridge(rt, fnId, new Object[] { key, hs }, spanId, depth + 1);
        return hs.hash;
    }
    static long hashValue(KeelRt rt, int spanId, int depth, long h, Object key) {
        if (key instanceof String) return KeelColOps.fnvHashString(h, (String) key);
        if (key instanceof Long) return fnvWriteInt(h, ((Long) key).longValue());
        return hashValueSlow(rt, spanId, depth, h, key);
    }
    static long hashValueSlow(KeelRt rt, int spanId, int depth, long h, Object key) {
        if (key == KeelRt.UNIT) return fnvByte(h, 1);
        if (key instanceof Boolean) return fnvByte(fnvByte(h, 2), ((Boolean) key).booleanValue() ? 1 : 0);
        if (key instanceof KeelRt.KRune) return fnvWord(fnvByte(h, 5), (long) ((KeelRt.KRune) key).code);
        if (key instanceof KeelRt.KBytes) {
            KeelRt.KBytes b = (KeelRt.KBytes) key;
            return fnvWriteBytes(h, 0x42, b.data, b.start, b.len);
        }
        if (key instanceof KeelRt.KSimd) {
            KeelRt.KSimd s = (KeelRt.KSimd) key;
            if (s.kind != 3) return fnvWord(fnvWord(fnvByte(h, 0x30 + s.kind), s.lo), s.hi);
        }
        if (key instanceof KeelRt.KTuple) return tupleHash(rt, spanId, depth, h, (KeelRt.KTuple) key);
        if (key instanceof KeelRt.KList) return seqHash(rt, spanId, depth, h, 0x14, ((KeelRt.KList) key).boxed());
        if (key instanceof KeelRt.KVariant) {
            KeelRt.KVariant v = (KeelRt.KVariant) key;
            if ("Option".equals(v.owner)) {
                return "None".equals(v.tag) ? fnvByte(h, 0x10) : hashValue(rt, spanId, depth, fnvByte(h, 0x11), v.getObj(0));
            }
            if ("Result".equals(v.owner)) {
                return hashValue(rt, spanId, depth, fnvByte(h, "Ok".equals(v.tag) ? 0x12 : 0x13), v.getObj(0));
            }
            return nominalHash(rt, spanId, depth, h, v.owner, key);
        }
        if (key instanceof KeelRt.KRecord) return nominalHash(rt, spanId, depth, h, ((KeelRt.KRecord) key).owner, key);
        if (key instanceof KeelRt.KMap) return tableHash(rt, spanId, depth, h, ((KeelRt.KMap) key).table, true);
        if (key instanceof KeelRt.KSet) return tableHash(rt, spanId, depth, h, ((KeelRt.KSet) key).table, false);
        throw new IllegalStateException("value has no inherent Hashable");
    }
    private static int tableLookupI64Small(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, long kv) {
        int n = t.count;
        if (n == 0) return -1;
        long[] hashes = t.hashes;
        long[] keyI64 = t.keyI64;
        Object[] keys = t.keys;
        for (int cur = 0; cur < n; cur++) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                if (ek == KeelRt.UNBOXED_I64) {
                    if (keyI64[cur] == kv) return cur;
                } else if (compareValue(rt, spanId, depth, true, ek, Long.valueOf(kv))) {
                    return cur;
                }
            }
        }
        return -1;
    }
    private static int tableLookupI64Slow(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, long kv, int cur) {
        long[] hashes = t.hashes;
        long[] keyI64 = t.keyI64;
        Object[] keys = t.keys;
        int[] nexts = t.bucketNext;
        Long boxed = null;
        for (; cur >= 0; cur = nexts[cur]) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                if (ek == KeelRt.UNBOXED_I64) {
                    if (keyI64[cur] == kv) return cur;
                } else {
                    if (boxed == null) boxed = Long.valueOf(kv);
                    if (compareValue(rt, spanId, depth, true, ek, boxed)) return cur;
                }
            }
        }
        return -1;
    }
    static int tableLookupI64(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, long kv) {
        int[] tab = t.buckets;
        if (tab == null) return tableLookupI64Small(rt, spanId, depth, t, h, kv);
        long[] hashes = t.hashes;
        long[] keyI64 = t.keyI64;
        Object[] keys = t.keys;
        int[] nexts = t.bucketNext;
        for (int cur = tab[KeelRt.KTable.bucketIdx(h, tab.length - 1)]; cur >= 0; cur = nexts[cur]) {
            if (hashes[cur] == h) {
                if (keys[cur] == KeelRt.UNBOXED_I64) {
                    if (keyI64[cur] == kv) return cur;
                } else {
                    return tableLookupI64Slow(rt, spanId, depth, t, h, kv, cur);
                }
            }
        }
        return -1;
    }
    private static int tableLookupStrSmall(KeelRt.KTable t, long h, String sk) {
        int n = t.count;
        if (n == 0) return -1;
        long[] hashes = t.hashes;
        Object[] keys = t.keys;
        for (int cur = 0; cur < n; cur++) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                if (ek == sk || sk.equals(ek)) return cur;
            }
        }
        return -1;
    }
    static int tableLookupStr(KeelRt.KTable t, long h, String sk) {
        int[] tab = t.buckets;
        if (tab == null) return tableLookupStrSmall(t, h, sk);
        long[] hashes = t.hashes;
        Object[] keys = t.keys;
        int[] nexts = t.bucketNext;
        for (int cur = tab[KeelRt.KTable.bucketIdx(h, tab.length - 1)]; cur >= 0; cur = nexts[cur]) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                if (ek == sk || sk.equals(ek)) return cur;
            }
        }
        return -1;
    }
    private static int tableLookupObjSmall(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, Object key) {
        int n = t.count;
        if (n == 0) return -1;
        long[] hashes = t.hashes;
        Object[] keys = t.keys;
        long[] keyI64 = t.keyI64;
        for (int cur = 0; cur < n; cur++) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                Object kObj = ek == KeelRt.UNBOXED_I64 ? Long.valueOf(keyI64[cur]) : ek;
                if (compareValue(rt, spanId, depth, true, kObj, key)) return cur;
            }
        }
        return -1;
    }
    static int tableLookupObj(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, Object key) {
        int[] tab = t.buckets;
        if (tab == null) return tableLookupObjSmall(rt, spanId, depth, t, h, key);
        long[] hashes = t.hashes;
        Object[] keys = t.keys;
        long[] keyI64 = t.keyI64;
        int[] nexts = t.bucketNext;
        for (int cur = tab[KeelRt.KTable.bucketIdx(h, tab.length - 1)]; cur >= 0; cur = nexts[cur]) {
            if (hashes[cur] == h) {
                Object ek = keys[cur];
                Object kObj = ek == KeelRt.UNBOXED_I64 ? Long.valueOf(keyI64[cur]) : ek;
                if (compareValue(rt, spanId, depth, true, kObj, key)) return cur;
            }
        }
        return -1;
    }
    static int tableLookup(KeelRt rt, int spanId, int depth, KeelRt.KTable t, long h, Object key) {
        if (key instanceof Long) return tableLookupI64(rt, spanId, depth, t, h, ((Long) key).longValue());
        if (key instanceof String) return tableLookupStr(t, h, (String) key);
        return tableLookupObj(rt, spanId, depth, t, h, key);
    }
    static Object tableOp(KeelRt rt, int spanId, int depth, Object rawRecv, KeelRt.KTable t, boolean isMap, String op, Object[] args) {
        Object key = args[1];
        long h = hashValue(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = tableLookup(rt, spanId, depth, t, h, key);
        boolean present = slot >= 0;
        Object prev = isMap && present ? t.someItemAt(slot) : KeelRt.none();
        if ("get".equals(op)) return prev;
        if ("contains".equals(op)) return Boolean.valueOf(present);
        if ("insert".equals(op)) {
            if (isMap) {
                if (!present) t.add(h, key, args[2]);
                else t.replaceAt(slot, args[2]);
                KeelColOps.bumpVersion(rawRecv);
                return prev;
            }
            if (!present) {
                t.add(h, key, KeelRt.UNIT);
                KeelColOps.bumpVersion(rawRecv);
            }
            return Boolean.valueOf(!present);
        }
        if ("remove".equals(op)) {
            if (present) {
                t.removeAt(slot);
                KeelColOps.bumpVersion(rawRecv);
            }
            return isMap ? prev : Boolean.valueOf(present);
        }
        throw new IllegalStateException("tableOp: " + op);
    }
    static boolean f64EqBits(long a, long b) {
        if (KeelScalarSimdOps.isNanBits(a) || KeelScalarSimdOps.isNanBits(b)) return false;
        if ((a & KeelRt.SIGN_MASK) == 0L && (b & KeelRt.SIGN_MASK) == 0L) return true;
        return a == b;
    }
    static boolean compareValue(KeelRt rt, int spanId, int depth, boolean asKey, Object a, Object b) {
        if (a == KeelRt.UNIT && b == KeelRt.UNIT) return true;
        if (a instanceof Boolean && b instanceof Boolean) return ((Boolean) a).booleanValue() == ((Boolean) b).booleanValue();
        if (a instanceof Long && b instanceof Long) return ((Long) a).longValue() == ((Long) b).longValue();
        if (a instanceof KeelRt.KFloat && b instanceof KeelRt.KFloat) return f64EqBits(((KeelRt.KFloat) a).bits, ((KeelRt.KFloat) b).bits);
        if (a instanceof KeelRt.KRune && b instanceof KeelRt.KRune) return ((KeelRt.KRune) a).code == ((KeelRt.KRune) b).code;
        if (a instanceof String && b instanceof String) return ((String) a).equals(b);
        if (a instanceof KeelRt.KBytes && b instanceof KeelRt.KBytes) {
            KeelRt.KBytes x = (KeelRt.KBytes) a; KeelRt.KBytes y = (KeelRt.KBytes) b;
            return Arrays.equals(x.data, x.start, x.start + x.len, y.data, y.start, y.start + y.len);
        }
        if (a instanceof KeelRt.KSimd && b instanceof KeelRt.KSimd) {
            KeelRt.KSimd x = (KeelRt.KSimd) a; KeelRt.KSimd y = (KeelRt.KSimd) b;
            if (x.kind != y.kind) return false;
            if (x.kind == 3) return f64EqBits(x.lo, y.lo) && f64EqBits(x.hi, y.hi);
            return x.lo == y.lo && x.hi == y.hi;
        }
        if (a instanceof KeelRt.KRange && b instanceof KeelRt.KRange) {
            KeelRt.KRange x = (KeelRt.KRange) a; KeelRt.KRange y = (KeelRt.KRange) b;
            return x.start == y.start && x.stop == y.stop && x.inclusive == y.inclusive;
        }
        if (a instanceof KeelRt.KFailure && b instanceof KeelRt.KFailure) {
            KeelRt.KFailure x = (KeelRt.KFailure) a; KeelRt.KFailure y = (KeelRt.KFailure) b;
            return x.primary.equals(y.primary) && Arrays.equals(x.supMsgs, y.supMsgs);
        }
        if (a instanceof KeelRt.KTuple && b instanceof KeelRt.KTuple) {
            KeelRt.KTuple x = (KeelRt.KTuple) a; KeelRt.KTuple y = (KeelRt.KTuple) b;
            int n = x.size();
            if (n != y.size()) return false;
            if (x.kind == 2 && y.kind == 2) return x.p0 == y.p0 && x.p1 == y.p1;
            for (int i = 0; i < n; i++) if (!compareValue(rt, spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KeelRt.KList && b instanceof KeelRt.KList) {
            KeelRt.KList x = (KeelRt.KList) a; KeelRt.KList y = (KeelRt.KList) b;
            int sz = x.size();
            if (sz != y.size()) return false;
            if (x.kind == KeelRt.KList.KIND_I64 && y.kind == KeelRt.KList.KIND_I64) {
                for (int i = 0; i < sz; i++) if (x.i64[i] != y.i64[i]) return false;
                return true;
            }
            for (int i = 0; i < sz; i++) if (!compareValue(rt, spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KeelRt.KSet && b instanceof KeelRt.KSet) return tablesEq(rt, spanId, depth, asKey, false, ((KeelRt.KSet) a).table, ((KeelRt.KSet) b).table);
        if (a instanceof KeelRt.KMap && b instanceof KeelRt.KMap) return tablesEq(rt, spanId, depth, asKey, true, ((KeelRt.KMap) a).table, ((KeelRt.KMap) b).table);
        if (a instanceof KeelRt.KVariant && b instanceof KeelRt.KVariant) {
            KeelRt.KVariant x = (KeelRt.KVariant) a; KeelRt.KVariant y = (KeelRt.KVariant) b;
            if (x == y && !asKey && x.arity == 0) return true;
            if (!x.owner.equals(y.owner)) return false;
            if (asKey && !"Option".equals(x.owner) && !"Result".equals(x.owner)) {
                int fnId = resolveNominalEqFn(rt, x.owner);
                return ((Boolean) KeelSchedOps.callSyncBridge(rt, fnId, new Object[] { a, b }, spanId, depth + 1)).booleanValue();
            }
            if (!x.tag.equals(y.tag) || x.arity != y.arity) return false;
            if (x instanceof KeelRt.KVar1J && y instanceof KeelRt.KVar1J) return ((KeelRt.KVar1J) x).p0 == ((KeelRt.KVar1J) y).p0;
            if (x instanceof KeelRt.KVarOOJ && y instanceof KeelRt.KVarOOJ) {
                KeelRt.KVarOOJ ox = (KeelRt.KVarOOJ) x; KeelRt.KVarOOJ oy = (KeelRt.KVarOOJ) y;
                return ox.p2 == oy.p2
                    && compareValue(rt, spanId, depth, asKey, ox.a0, oy.a0)
                    && compareValue(rt, spanId, depth, asKey, ox.a1, oy.a1);
            }
            for (int i = 0; i < x.arity; i++) if (!compareValue(rt, spanId, depth, asKey, x.getObj(i), y.getObj(i))) return false;
            return true;
        }
        if (a instanceof KeelRt.KRecord && b instanceof KeelRt.KRecord) {
            KeelRt.KRecord x = (KeelRt.KRecord) a; KeelRt.KRecord y = (KeelRt.KRecord) b;
            if (!x.owner.equals(y.owner)) return false;
            if (asKey) {
                int fnId = resolveNominalEqFn(rt, x.owner);
                return ((Boolean) KeelSchedOps.callSyncBridge(rt, fnId, new Object[] { a, b }, spanId, depth + 1)).booleanValue();
            }
            if (x.fields.length != y.fields.length) return false;
            for (int i = 0; i < x.fields.length; i++) {
                if (!x.fieldNames[i].equals(y.fieldNames[i]) || !compareValue(rt, spanId, depth, asKey, x.fields[i], y.fields[i])) return false;
            }
            return true;
        }
        return false;
    }
    static boolean tablesEq(KeelRt rt, int spanId, int depth, boolean asKey, boolean values, KeelRt.KTable x, KeelRt.KTable y) {
        if (x.count != y.count) return false;
        if (x.count == 0) return true;
        long[] xh = x.hashes;
        Object[] xk = x.keys;
        long[] xki = x.keyI64;
        long[] xvi = x.itemI64;
        for (int cur = x.firstSlot(); cur >= 0; cur = x.nextSlot(cur)) {
            Object ek = xk[cur];
            int o = ek == KeelRt.UNBOXED_I64
                ? tableLookupI64(rt, spanId, depth, y, xh[cur], xki[cur])
                : tableLookup(rt, spanId, depth, y, xh[cur], ek);
            if (o < 0) return false;
            if (values) {
                Object ev = x.rawItemAt(cur);
                Object ov = y.rawItemAt(o);
                if (ev == KeelRt.UNBOXED_I64 && ov == KeelRt.UNBOXED_I64) {
                    if (xvi[cur] != y.itemI64[o]) return false;
                } else {
                    Object evObj = ev == KeelRt.UNBOXED_I64 ? Long.valueOf(xvi[cur]) : ev;
                    Object ovObj = ov == KeelRt.UNBOXED_I64 ? Long.valueOf(y.itemI64[o]) : ov;
                    if (!compareValue(rt, spanId, depth, asKey, evObj, ovObj)) return false;
                }
            }
        }
        return true;
    }
    static BigInteger pow10(int n) { return BigInteger.TEN.pow(n); }
    static String formatFloatBits(long bits) {
        if (KeelScalarSimdOps.isNanBits(bits)) return "NaN";
        if ((bits & KeelRt.EXP_MASK) == KeelRt.EXP_MASK) return bits < 0L ? "-inf" : "+inf";
        if ((bits & KeelRt.SIGN_MASK) == 0L) return bits < 0L ? "-0." : "0.";
        String sign = bits < 0L ? "-" : "";
        long absBits = bits & KeelRt.SIGN_MASK;
        double absF = Double.longBitsToDouble(absBits);
        int rawExp = (int) ((absBits >>> 52) & 0x7ffL);
        long frac = absBits & KeelRt.FRAC_MASK;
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
    static String runeString(int cp) {
        return new String(Character.toChars(cp));
    }
    static void appendQuoted(StringBuilder sb, byte[] raw) {
        appendQuotedSlice(sb, raw, 0, raw.length);
    }
    static void appendQuotedSlice(StringBuilder sb, byte[] raw, int off, int len) {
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
    static String showSimd(KeelRt.KSimd s) {
        StringBuilder sb = new StringBuilder();
        if (s.kind == 0) {
            sb.append("U8x16(");
            for (int i = 0; i < 16; i++) { if (i > 0) sb.append(", "); sb.append(KeelScalarSimdOps.u8Get(s.lo, s.hi, i)); }
            return sb.append(')').toString();
        }
        if (s.kind == 1) {
            sb.append("I32x4(");
            for (int i = 0; i < 4; i++) { if (i > 0) sb.append(", "); sb.append(KeelScalarSimdOps.i32Get(s.lo, s.hi, i)); }
            return sb.append(')').toString();
        }
        if (s.kind == 2) return "I64x2(" + s.lo + ", " + s.hi + ")";
        return "F64x2(" + formatFloatBits(s.lo) + ", " + formatFloatBits(s.hi) + ")";
    }
    static String scalarString(Object v) {
        if (v == KeelRt.UNIT) return "unit";
        if (v instanceof Boolean) return ((Boolean) v).booleanValue() ? "true" : "false";
        if (v instanceof Long) return Long.toString(((Long) v).longValue());
        if (v instanceof KeelRt.KFloat) return formatFloatBits(((KeelRt.KFloat) v).bits);
        if (v instanceof KeelRt.KRune) return runeString(((KeelRt.KRune) v).code);
        if (v instanceof String) return (String) v;
        if (v instanceof KeelRt.KSimd) return showSimd((KeelRt.KSimd) v);
        throw new IllegalStateException("Show unsupported");
    }
    static String showValue(KeelRt rt, Object v) {
        if (v == KeelRt.UNIT) return "unit";
        if (v instanceof Boolean) return ((Boolean) v).booleanValue() ? "true" : "false";
        if (v instanceof Long) return Long.toString(((Long) v).longValue());
        if (v instanceof KeelRt.KFloat) return formatFloatBits(((KeelRt.KFloat) v).bits);
        if (v instanceof KeelRt.KRune) return "'" + runeString(((KeelRt.KRune) v).code) + "'";
        if (v instanceof String) {
            StringBuilder sb = new StringBuilder();
            appendQuoted(sb, KeelIo.encodeUtf8((String) v));
            return sb.toString();
        }
        if (v instanceof KeelRt.KBytes) {
            KeelRt.KBytes b = (KeelRt.KBytes) v;
            StringBuilder sb = new StringBuilder("Bytes(");
            appendQuotedSlice(sb, b.data, b.start, b.len);
            return sb.append(')').toString();
        }
        if (v instanceof KeelRt.KSimd) return showSimd((KeelRt.KSimd) v);
        if (v instanceof KeelRt.KRange) {
            KeelRt.KRange r = (KeelRt.KRange) v;
            return r.start + (r.inclusive ? ".." : "..<") + r.stop;
        }
        if (v instanceof KeelRt.KFailure) {
            KeelRt.KFailure f = (KeelRt.KFailure) v;
            StringBuilder sb = new StringBuilder("Failure(");
            appendQuoted(sb, KeelIo.encodeUtf8(f.primary));
            sb.append(", [");
            for (int i = 0; i < f.supMsgs.length; i++) {
                if (i > 0) sb.append(", ");
                appendQuoted(sb, KeelIo.encodeUtf8(f.supMsgs[i]));
            }
            return sb.append("])").toString();
        }
        if (v instanceof KeelRt.KTuple) {
            KeelRt.KTuple tup = (KeelRt.KTuple) v;
            int n = tup.size();
            StringBuilder sb = new StringBuilder("(");
            for (int i = 0; i < n; i++) { if (i > 0) sb.append(", "); sb.append(showValue(rt, tup.getObj(i))); }
            return sb.append(')').toString();
        }
        if (v instanceof KeelRt.KVariant) {
            KeelRt.KVariant va = (KeelRt.KVariant) v;
            if (va.arity == 0) return "." + va.tag;
            StringBuilder sb = new StringBuilder("." + va.tag + "(");
            for (int i = 0; i < va.arity; i++) { if (i > 0) sb.append(", "); sb.append(showValue(rt, va.getObj(i))); }
            return sb.append(')').toString();
        }
        if (v instanceof KeelRt.KRecord) {
            KeelRt.KRecord r = (KeelRt.KRecord) v;
            StringBuilder sb = new StringBuilder("{");
            for (int i = 0; i < r.fields.length; i++) {
                if (i > 0) sb.append(", ");
                sb.append(r.fieldNames[i]).append(" = ").append(showValue(rt, r.fields[i]));
            }
            return sb.append('}').toString();
        }
        if (v instanceof KeelRt.KList) {
            KeelRt.KList kl = (KeelRt.KList) v;
            int sz = kl.size();
            StringBuilder sb = new StringBuilder("[");
            for (int i = 0; i < sz; i++) { if (i > 0) sb.append(", "); sb.append(showValue(rt, kl.getObj(i))); }
            return sb.append(']').toString();
        }
        if (v instanceof KeelRt.KSet) {
            KeelRt.KTable t = ((KeelRt.KSet) v).table;
            StringBuilder sb = new StringBuilder("Set[");
            boolean first = true;
            for (int cur = t.firstSlot(); cur >= 0; cur = t.nextSlot(cur)) {
                if (!first) sb.append(", ");
                first = false;
                sb.append(showValue(rt, t.keyAt(cur)));
            }
            return sb.append(']').toString();
        }
        if (v instanceof KeelRt.KMap) {
            KeelRt.KTable t = ((KeelRt.KMap) v).table;
            StringBuilder sb = new StringBuilder("Map[");
            boolean first = true;
            for (int cur = t.firstSlot(); cur >= 0; cur = t.nextSlot(cur)) {
                if (!first) sb.append(", ");
                first = false;
                sb.append('(').append(showValue(rt, t.keyAt(cur))).append(", ").append(showValue(rt, t.itemAt(cur))).append(')');
            }
            return sb.append(']').toString();
        }
        if (v instanceof KeelRt.KClass) return "<" + ((KeelRt.KClass) v).owner + ">";
        if (v instanceof KeelRt.KMutable) return "<mutable collection>";
        if (v instanceof KeelRt.KBuilder) return "<builder>";
        if (v instanceof KeelRt.KSlice) return "<ByteSlice>";
        if (v instanceof KeelRt.KClosure) {
            KeelRt.FuncInfo fi = rt.funcs.get(Integer.valueOf(((KeelRt.KClosure) v).fnId));
            return "<fn " + (fi != null ? fi.name : Integer.toString(((KeelRt.KClosure) v).fnId)) + ">";
        }
        if (v instanceof KeelRt.KEvidence) return "<witness " + ((KeelRt.KEvidence) v).name + ">";
        if (v instanceof KeelRt.KCell) return "<cell>";
        if (v instanceof KeelRt.KAtomic) return "<Atomic>";
        if (v instanceof KeelRt.KMutex) return "<Mutex>";
        if (v instanceof KeelRt.KGuard) return "<MutexGuard>";
        if (v instanceof KeelRt.KChannel) return "<Channel>";
        if (v instanceof KeelRt.KTask) return "<Task>";
        if (v instanceof KeelRt.KScope) return "<scope>";
        if (v instanceof KeelRt.KHashState) return "<HashState>";
        return String.valueOf(v);
    }
    public static Object variant1(String owner, String tag, Object a0) {
        return KeelRt.KVariant.of1(owner, tag, a0);
    }
    public static Object variant1I64(String owner, String tag, long a0) {
        return KeelRt.KVariant.of1J(owner, tag, a0);
    }
    public static Object variant1F64(String owner, String tag, double a0) {
        return KeelRt.KVariant.of1D(owner, tag, a0);
    }
    public static Object variant2(String owner, String tag, Object a0, Object a1) {
        return KeelRt.KVariant.of2(owner, tag, a0, a1);
    }
    public static Object variant3(String owner, String tag, Object a0, Object a1, Object a2) {
        return KeelRt.KVariant.of3(owner, tag, a0, a1, a2);
    }
    public static Object variantOOJ(String owner, String tag, Object a0, Object a1, long a2) {
        return KeelRt.KVariant.ofOOJ(owner, tag, a0, a1, a2);
    }
    public static Object constructIdx(KeelRt rt, int schemaId, Object[] args) {
        KeelRt.SchemaInfo sc = rt.schemaById.get(schemaId);
        return sc.kind == 1 ? new KeelRt.KClass(sc.name, sc.fields, args) : new KeelRt.KRecord(sc.name, sc.fields, args);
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
    public static Object showI64(long v) { return Long.toString(v); }
    public static Object showF64(double v) { return formatFloatBits(Double.doubleToRawLongBits(v)); }
    public static Object showBool(int v) { return v != 0 ? "true" : "false"; }
    public static Object showRune(int cp) { return runeString(cp); }
    public static Object showObj(Object v) { return scalarString(v); }
    public static void hashWriteInt(Object hsObj, long v) {
        KeelRt.KHashState hs = (KeelRt.KHashState) KeelColOps.unwrapContents(hsObj);
        hs.hash = fnvWriteInt(hs.hash, v);
    }
    public static void hashWriteBytes(Object hsObj, Object bObj) {
        KeelRt.KHashState hs = (KeelRt.KHashState) KeelColOps.unwrapContents(hsObj);
        KeelRt.KBytes b = KeelColOps.asView(bObj);
        hs.hash = fnvWriteBytes(hs.hash, 0x42, b.data, b.start, b.len);
    }
    public static int strCmp(Object a, Object b) {
        return KeelColOps.compareStrings((String) a, (String) b);
    }
    public static int eqSync(KeelRt rt, int depth, int spanId, Object a, Object b) {
        return compareValue(rt, spanId, depth, false, a, b) ? 1 : 0;
    }
    public static void panicMsg(int spanId, Object msg) {
        KeelRt.panicAt(spanId, (String) msg);
    }
}
