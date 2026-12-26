import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;

/** Strings, bytes, UTF-8 views, lists, maps, sets, builders, slices, and collection indexing/mutation. */
final class KeelColOps {
    private KeelColOps() {}

    public static Object bytesFromHex(String hex) {
        int n = hex.length() / 2;
        byte[] out = new byte[n];
        for (int i = 0; i < n; i++) {
            int hi = Character.digit(hex.charAt(i * 2), 16);
            int lo = Character.digit(hex.charAt(i * 2 + 1), 16);
            out[i] = (byte) ((hi << 4) | lo);
        }
        return new KeelRt.KBytes(out, 0, n);
    }
    public static Object bytesConcat(Object aObj, Object bObj) {
        KeelRt.KBytes a = (KeelRt.KBytes) aObj;
        KeelRt.KBytes b = (KeelRt.KBytes) bObj;
        byte[] out = new byte[a.len + b.len];
        System.arraycopy(a.data, a.start, out, 0, a.len);
        System.arraycopy(b.data, b.start, out, a.len, b.len);
        return new KeelRt.KBytes(out, 0, out.length);
    }
    public static Object listMake(Object[] args) {
        int n = args.length;
        if (n > 0 && args[0] instanceof Long) {
            boolean allLong = true;
            for (int i = 1; i < n; i++) {
                if (!(args[i] instanceof Long)) { allLong = false; break; }
            }
            if (allLong) {
                KeelRt.KList l = KeelRt.KList.newI64(n);
                for (int i = 0; i < n; i++) l.i64[i] = ((Long) args[i]).longValue();
                l.len = n;
                return l;
            }
        } else if (n > 0 && args[0] instanceof KeelRt.KFloat) {
            boolean allFloat = true;
            for (int i = 1; i < n; i++) {
                if (!(args[i] instanceof KeelRt.KFloat)) { allFloat = false; break; }
            }
            if (allFloat) {
                KeelRt.KList l = KeelRt.KList.newF64(n);
                for (int i = 0; i < n; i++) l.f64[i] = Double.longBitsToDouble(((KeelRt.KFloat) args[i]).bits);
                l.len = n;
                return l;
            }
        }
        ArrayList<Object> items = new ArrayList<Object>(n);
        for (int i = 0; i < n; i++) items.add(args[i]);
        return new KeelRt.KList(items);
    }
    public static Object collectionNew(int kind) {
        switch (kind) {
            case 0: return KeelRt.EMPTY_KBYTES;
            case 1: return new KeelRt.KList(new ArrayList<Object>());
            case 2: return new KeelRt.KSet(new KeelRt.KTable());
            case 3: return new KeelRt.KMap(new KeelRt.KTable());
            case 4: return new KeelRt.KMutable(new KeelRt.KList(new ArrayList<Object>()));
            case 5: return new KeelRt.KMutable(new KeelRt.KSet(new KeelRt.KTable()));
            case 6: return new KeelRt.KMutable(new KeelRt.KMap(new KeelRt.KTable()));
            case 7: return KeelRt.KList.newI64(8);
            case 8: return KeelRt.KList.newF64(8);
            case 9: return new KeelRt.KMutable(KeelRt.KList.newI64(8));
            case 10: return new KeelRt.KMutable(KeelRt.KList.newF64(8));
            default: throw new IllegalStateException("collectionNew kind: " + kind);
        }
    }
    public static Object builderNew(int kind, Object[] args) {
        Object inner;
        switch (kind) {
            case 0: inner = new KeelRt.KByteBuilder(); break;
            case 1: inner = new KeelRt.KList(new ArrayList<Object>()); break;
            case 2: inner = new KeelRt.KSet(new KeelRt.KTable()); break;
            case 3: inner = new KeelRt.KMap(new KeelRt.KTable()); break;
            case 4: inner = args[0]; break;
            case 5: inner = KeelRt.KList.newI64(8); break;
            case 6: inner = KeelRt.KList.newF64(8); break;
            default: throw new IllegalStateException("builderNew kind: " + kind);
        }
        return new KeelRt.KBuilder(inner);
    }
    public static Object builderFreeze(Object bObj) {
        KeelRt.KBuilder b = (KeelRt.KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        Object x = b.inner;
        b.frozen = true;
        b.inner = null;
        return x instanceof KeelRt.KByteBuilder ? ((KeelRt.KByteBuilder) x).takeBytes() : x;
    }
    public static Object sliceBorrow(int spanId, Object recv, Object rangeObj) {
        KeelRt.KBytes view = asView(recv);
        KeelRt.KRange r = (KeelRt.KRange) rangeObj;
        int end = checkSlice(spanId, view.len, r.start, r.stop, r.inclusive);
        return new KeelRt.KSlice(view.data, view.start + (int) r.start, end - (int) r.start);
    }
    public static Object sliceOp(int spanId, String op, Object[] args) {
        if ("write_int".equals(op)) {
            KeelRt.KHashState hs = (KeelRt.KHashState) args[0];
            hs.hash = KeelValOps.fnvWriteInt(hs.hash, ((Long) args[1]).longValue());
            return KeelRt.UNIT;
        }
        if ("write_bytes".equals(op)) {
            KeelRt.KHashState hs = (KeelRt.KHashState) args[0];
            KeelRt.KBytes b = asView(args[1]);
            hs.hash = KeelValOps.fnvWriteBytes(hs.hash, 0x42, b.data, b.start, b.len);
            return KeelRt.UNIT;
        }
        return stringOp(spanId, op, args);
    }
    static int utf8ByteLen(String s) {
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
    static long fnvHashString(long h, String s) {
        int n = s.length();
        long th = (h ^ 0x53L) * KeelValOps.FNV_P;
        long acc = (n < 256) ? (th ^ (long) n) * KeelValOps.FNV_P8 : KeelValOps.fnvWord(th, (long) n);
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c >= 0x80) return fnvHashStringUtf8(h, th, s);
            acc = (acc ^ (long) c) * KeelValOps.FNV_P;
        }
        return acc;
    }
    private static long fnvHashStringUtf8(long h, long th, String s) {
        int ulen = utf8ByteLen(s);
        if (ulen < 0) {
            byte[] bs = KeelIo.encodeUtf8(s);
            return KeelValOps.fnvWriteBytes(h, 0x53, bs, 0, bs.length);
        }
        long acc = KeelValOps.fnvWord(th, (long) ulen);
        int n = s.length();
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c < 0x80) {
                acc = KeelValOps.fnvByte(acc, c);
            } else if (c < 0x800) {
                acc = KeelValOps.fnvByte(acc, 0xc0 | (c >>> 6));
                acc = KeelValOps.fnvByte(acc, 0x80 | (c & 0x3f));
            } else if (c >= 0xd800 && c <= 0xdbff) {
                char lo = s.charAt(++i);
                int cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
                acc = KeelValOps.fnvByte(acc, 0xf0 | (cp >>> 18));
                acc = KeelValOps.fnvByte(acc, 0x80 | ((cp >>> 12) & 0x3f));
                acc = KeelValOps.fnvByte(acc, 0x80 | ((cp >>> 6) & 0x3f));
                acc = KeelValOps.fnvByte(acc, 0x80 | (cp & 0x3f));
            } else {
                acc = KeelValOps.fnvByte(acc, 0xe0 | (c >>> 12));
                acc = KeelValOps.fnvByte(acc, 0x80 | ((c >>> 6) & 0x3f));
                acc = KeelValOps.fnvByte(acc, 0x80 | (c & 0x3f));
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
    static Object unwrapContents(Object v) {
        if (v instanceof KeelRt.KBuilder) {
            KeelRt.KBuilder b = (KeelRt.KBuilder) v;
            if (b.frozen) throw new IllegalStateException("frozen builder");
            return b.inner;
        }
        if (v instanceof KeelRt.KMutable) return ((KeelRt.KMutable) v).content;
        return v;
    }
    static int colVersion(Object v) {
        return v instanceof KeelRt.KMutable ? ((KeelRt.KMutable) v).version : 0;
    }
    static void bumpVersion(Object v) {
        if (v instanceof KeelRt.KMutable) ((KeelRt.KMutable) v).version++;
    }
    static KeelRt.KBytes asView(Object v) {
        Object c = unwrapContents(v);
        if (c instanceof KeelRt.KBytes) return (KeelRt.KBytes) c;
        if (c instanceof KeelRt.KSlice) {
            KeelRt.KSlice s = (KeelRt.KSlice) c;
            return new KeelRt.KBytes(s.data, s.start, s.len);
        }
        if (c instanceof KeelRt.KByteBuilder) return ((KeelRt.KByteBuilder) c).freezeBytes();
        throw new IllegalStateException("expected byte view");
    }
    static int colLen(Object c) {
        if (c instanceof KeelRt.KList) return ((KeelRt.KList) c).size();
        if (c instanceof KeelRt.KSet) return ((KeelRt.KSet) c).table.count;
        if (c instanceof KeelRt.KMap) return ((KeelRt.KMap) c).table.count;
        if (c instanceof KeelRt.KBytes) return ((KeelRt.KBytes) c).len;
        if (c instanceof KeelRt.KSlice) return ((KeelRt.KSlice) c).len;
        if (c instanceof KeelRt.KByteBuilder) return ((KeelRt.KByteBuilder) c).len;
        throw new IllegalStateException("len unsupported");
    }
    static int checkIndex(int spanId, int len, long idx) {
        if (idx < 0L || idx >= (long) len) KeelRt.panicAt(spanId, "index out of bounds");
        return (int) idx;
    }
    static int checkSlice(int spanId, int len, long a, long b, boolean incl) {
        if (a < 0L || a > b || b > (long) len || (incl && b == (long) len)) {
            KeelRt.panicAt(spanId, "slice range out of bounds");
        }
        return (int) (incl ? b + 1L : b);
    }
    static int checkByte(int spanId, long n) {
        if (n < 0L || n > 255L) KeelRt.panicAt(spanId, "byte out of range");
        return (int) n;
    }
    static KeelRt.KList runesOf(String s, boolean withSpans) {
        if (!withSpans && utf8ByteLen(s) >= 0) {
            int n = s.length();
            ArrayList<Object> out = new ArrayList<Object>(n);
            for (int i = 0; i < n; i++) {
                char c = s.charAt(i);
                if (c < 0x80) {
                    out.add(KeelRt.ASCII_RUNES[c]);
                } else if (c >= 0xd800 && c <= 0xdbff) {
                    char lo = s.charAt(++i);
                    int cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
                    out.add(new KeelRt.KRune(cp));
                } else {
                    out.add(new KeelRt.KRune(c));
                }
            }
            return new KeelRt.KList(out);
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
            KeelRt.KRune r = cp < 128 ? KeelRt.ASCII_RUNES[cp] : new KeelRt.KRune(cp);
            if (withSpans) {
                out.add(new KeelRt.KTuple(new Object[] { r, Long.valueOf(i), Long.valueOf(end) }));
            } else {
                out.add(r);
            }
            i = end;
        }
        return new KeelRt.KList(out);
    }
    public static Object stringOp(int spanId, String op, Object[] args) {
        if ("empty".equals(op)) return KeelRt.EMPTY_KBYTES;
        if ("show".equals(op)) return KeelValOps.scalarString(args[0]);
        Object recv = unwrapContents(args[0]);
        if ("__utf8_view".equals(op)) return utf8View(recv);
        if ("__utf8_len".equals(op)) return Long.valueOf(utf8Len(recv));
        if ("__utf8_at".equals(op)) return Long.valueOf(utf8At(recv, (Long) args[1], spanId));
        if ("from_string".equals(op) || "bytes".equals(op)) {
            byte[] bs = KeelIo.encodeUtf8((String) recv);
            return new KeelRt.KBytes(bs, 0, bs.length);
        }
        if ("byte_len".equals(op)) return Long.valueOf((long) KeelIo.encodeUtf8((String) recv).length);
        if ("concat".equals(op)) return ((String) recv) + ((String) args[1]);
        if ("runes".equals(op)) return runesOf((String) recv, false);
        if ("rune_spans".equals(op)) return runesOf((String) recv, true);
        if ("to_string".equals(op)) {
            KeelRt.KBytes b = (KeelRt.KBytes) recv;
            try {
                return KeelRt.ok(KeelIo.decodeUtf8Strict(b.data, b.start, b.len));
            } catch (CharacterCodingException e) {
                return KeelRt.err("invalid UTF-8");
            }
        }
        if ("len".equals(op)) return Long.valueOf((long) colLen(recv));
        if ("byte_at".equals(op)) {
            KeelRt.KBytes view = asView(recv);
            int idx = checkIndex(spanId, view.len, ((Long) args[1]).longValue());
            return Long.valueOf((long) (view.data[view.start + idx] & 0xff));
        }
        if ("push_byte".equals(op)) {
            ((KeelRt.KByteBuilder) recv).pushByte(checkByte(spanId, ((Long) args[1]).longValue()));
            return KeelRt.UNIT;
        }
        if ("set_byte".equals(op)) {
            KeelRt.KByteBuilder bb = (KeelRt.KByteBuilder) recv;
            int idx = checkIndex(spanId, bb.len, ((Long) args[1]).longValue());
            bb.buf[idx] = (byte) checkByte(spanId, ((Long) args[2]).longValue());
            return KeelRt.UNIT;
        }
        if ("push_string".equals(op)) {
            byte[] bs = KeelIo.encodeUtf8((String) args[1]);
            ((KeelRt.KByteBuilder) recv).pushBytes(bs, 0, bs.length);
            return KeelRt.UNIT;
        }
        if ("push_slice".equals(op)) {
            KeelRt.KBytes view = asView(args[1]);
            ((KeelRt.KByteBuilder) recv).pushBytes(view.data, view.start, view.len);
            return KeelRt.UNIT;
        }
        throw new IllegalStateException("stringOp: " + op);
    }
    public static Object index(int spanId, Object recvObj, Object sub) {
        if (recvObj instanceof KeelRt.KList && sub instanceof Long) {
            KeelRt.KList l = (KeelRt.KList) recvObj;
            return l.getObj(checkIndex(spanId, l.size(), ((Long) sub).longValue()));
        }
        return indexSlow(spanId, recvObj, sub);
    }
    static Object indexSlow(int spanId, Object recvObj, Object sub) {
        Object recv = unwrapContents(recvObj);
        if (recv instanceof KeelRt.KList) {
            KeelRt.KList l = (KeelRt.KList) recv;
            int sz = l.size();
            if (sub instanceof Long) {
                return l.getObj(checkIndex(spanId, sz, ((Long) sub).longValue()));
            }
            KeelRt.KRange r = (KeelRt.KRange) sub;
            int end = checkSlice(spanId, sz, r.start, r.stop, r.inclusive);
            ArrayList<Object> out = new ArrayList<Object>(end - (int) r.start);
            for (int i = (int) r.start; i < end; i++) out.add(l.getObj(i));
            return new KeelRt.KList(out);
        }
        KeelRt.KBytes b = (KeelRt.KBytes) recv;
        if (sub instanceof Long) {
            int idx = checkIndex(spanId, b.len, ((Long) sub).longValue());
            return Long.valueOf((long) (b.data[b.start + idx] & 0xff));
        }
        KeelRt.KRange r = (KeelRt.KRange) sub;
        int end = checkSlice(spanId, b.len, r.start, r.stop, r.inclusive);
        return new KeelRt.KBytes(b.data, b.start + (int) r.start, end - (int) r.start);
    }
    static Object collectionMember(KeelRt rt, int spanId, int depth, String op, Object[] args) {
        if (args.length == 0) return stringOp(spanId, op, args);
        Object rawRecv = args[0];
        if ("__pop_discard".equals(op)) {
            mutListPopDiscard(rawRecv);
            return KeelRt.UNIT;
        }
        if ("__insert_discard".equals(op)) {
            mapInsertDiscard(rt, depth, spanId, rawRecv, args[1], args[2]);
            return KeelRt.UNIT;
        }
        Object recv = unwrapContents(rawRecv);
        if ("len".equals(op)) return Long.valueOf((long) colLen(recv));
        if (recv instanceof KeelRt.KList) {
            KeelRt.KList l = (KeelRt.KList) recv;
            if ("get".equals(op)) {
                long idx = ((Long) args[1]).longValue();
                if (idx < 0L || idx >= (long) l.size()) return KeelRt.none();
                return KeelRt.some(l.getObj((int) idx));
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
            if ("push".equals(op)) { l.pushObj(args[1]); bumpVersion(rawRecv); return KeelRt.UNIT; }
            if ("pop".equals(op)) {
                Object last = l.popObj();
                if (last == null) return KeelRt.none();
                bumpVersion(rawRecv);
                return KeelRt.some(last);
            }
            if ("set".equals(op)) {
                int idx = checkIndex(spanId, l.size(), ((Long) args[1]).longValue());
                l.setObj(idx, args[2]);
                bumpVersion(rawRecv);
                return KeelRt.UNIT;
            }
            if ("snapshot".equals(op)) return l.copy();
        }
        if (recv instanceof KeelRt.KSet) {
            KeelRt.KTable t = ((KeelRt.KSet) recv).table;
            if ("snapshot".equals(op)) return new KeelRt.KSet(t.snapshot());
            return KeelValOps.tableOp(rt, spanId, depth, rawRecv, t, false, op, args);
        }
        if (recv instanceof KeelRt.KMap) {
            KeelRt.KTable t = ((KeelRt.KMap) recv).table;
            if ("entries".equals(op)) return tableEntries(t);
            if ("snapshot".equals(op)) return new KeelRt.KMap(t.snapshot());
            return KeelValOps.tableOp(rt, spanId, depth, rawRecv, t, true, op, args);
        }
        return stringOp(spanId, op, args);
    }
    public static long kbytesLenI64(Object recv) { return (long) ((KeelRt.KBytes) recv).len; }
    public static long klistLenI64(Object recv) { return (long) ((KeelRt.KList) recv).size(); }
    public static long mutListLenI64(Object recv) { return (long) ((KeelRt.KList) ((KeelRt.KMutable) recv).content).size(); }
    public static long colLenI64(Object recv) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KList) return (long) ((KeelRt.KList) c).size();
        if (c instanceof KeelRt.KBytes) return (long) ((KeelRt.KBytes) c).len;
        if (c instanceof KeelRt.KSlice) return (long) ((KeelRt.KSlice) c).len;
        return (long) colLen(c);
    }
    public static long kbytesGetI64(Object recv, long idx, int spanId) {
        return ((KeelRt.KBytes) recv).getU8(idx, spanId);
    }
    public static long kbytesGetOffI64(Object recv, long base, int off, int spanId) {
        return ((KeelRt.KBytes) recv).getU8Off(base, off, spanId);
    }
    public static long kbytesGetU64LE(Object recv, long off, int spanId) {
        return ((KeelRt.KBytes) recv).getU64LE(off, spanId);
    }
    public static long bytesGetI64(Object recv, long idx, int spanId) {
        if (recv instanceof KeelRt.KBytes) return ((KeelRt.KBytes) recv).getU8(idx, spanId);
        return bytesGetSlow(recv, idx, spanId);
    }
    static long bytesGetSlow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KBytes) return ((KeelRt.KBytes) c).getU8(idx, spanId);
        KeelRt.KSlice s = (KeelRt.KSlice) c;
        if (idx < 0L || idx >= (long) s.len) KeelRt.panicOob(spanId);
        return (long) (s.data[s.start + (int) idx] & 0xff);
    }
    public static long klistGetI64(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) recv).fastGetI64(idx, spanId);
    }
    public static long klistGetAtI64(Object recv, int idx, int spanId) {
        return ((KeelRt.KList) recv).getAtI64(idx, spanId);
    }
    public static double klistGetF64(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) recv).fastGetF64(idx, spanId);
    }
    public static Object klistGetObj(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) recv).fastGetObj(idx, spanId);
    }
    public static Object klistGetAtObj(Object recv, int idx, int spanId) {
        return ((KeelRt.KList) recv).getAtObj(idx, spanId);
    }
    public static long mutListGetI64(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) ((KeelRt.KMutable) recv).content).fastGetI64(idx, spanId);
    }
    public static double mutListGetF64(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) ((KeelRt.KMutable) recv).content).fastGetF64(idx, spanId);
    }
    public static Object mutListGetObj(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) ((KeelRt.KMutable) recv).content).fastGetObj(idx, spanId);
    }
    public static long listGetI64(Object recv, long idx, int spanId) {
        if (recv instanceof KeelRt.KList) return ((KeelRt.KList) recv).fastGetI64(idx, spanId);
        if (recv instanceof KeelRt.KMutable) return ((KeelRt.KList) ((KeelRt.KMutable) recv).content).fastGetI64(idx, spanId);
        return listGetI64Slow(recv, idx, spanId);
    }
    static long listGetI64Slow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KList) return ((KeelRt.KList) c).fastGetI64(idx, spanId);
        return bytesGetSlow(c, idx, spanId);
    }
    public static double listGetF64(Object recv, long idx, int spanId) {
        return ((KeelRt.KList) unwrapContents(recv)).fastGetF64(idx, spanId);
    }
    public static Object listGetObj(Object recv, long idx, int spanId) {
        if (recv instanceof KeelRt.KList) return ((KeelRt.KList) recv).fastGetObj(idx, spanId);
        return listGetObjSlow(recv, idx, spanId);
    }
    static Object listGetObjSlow(Object recv, long idx, int spanId) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KList) return ((KeelRt.KList) c).fastGetObj(idx, spanId);
        return Long.valueOf(bytesGetSlow(c, idx, spanId));
    }
    public static void mutListWriteI64(Object recv, long idx, long val, int spanId) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        ((KeelRt.KList) m.content).fastSetI64(idx, val, spanId);
        m.version++;
    }
    public static void mutListWriteF64(Object recv, long idx, double val, int spanId) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        ((KeelRt.KList) m.content).fastSetF64(idx, val, spanId);
        m.version++;
    }
    public static void mutListSetI64(Object recv, long idx, long val, int spanId) {
        if (recv instanceof KeelRt.KMutable) { mutListWriteI64(recv, idx, val, spanId); return; }
        ((KeelRt.KList) unwrapContents(recv)).fastSetI64(idx, val, spanId);
    }
    public static void mutListSetF64(Object recv, long idx, double val, int spanId) {
        if (recv instanceof KeelRt.KMutable) { mutListWriteF64(recv, idx, val, spanId); return; }
        ((KeelRt.KList) unwrapContents(recv)).fastSetF64(idx, val, spanId);
    }
    public static void mutListSetObj(Object recv, long idx, Object val, int spanId) {
        KeelRt.KList l = (KeelRt.KList) unwrapContents(recv);
        int i = checkIndex(spanId, l.size(), idx);
        l.setObj(i, val);
        bumpVersion(recv);
    }
    static KeelRt.KList unwrapListBuilder(Object recv) {
        KeelRt.KBuilder b = (KeelRt.KBuilder) recv;
        if (b.frozen) KeelRt.panicFrozen();
        return (KeelRt.KList) b.inner;
    }
    public static void mutListAddI64(Object recv, long val) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        ((KeelRt.KList) m.content).pushI64(val);
        m.version++;
    }
    public static void mutListAddF64(Object recv, double val) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        ((KeelRt.KList) m.content).pushF64(val);
        m.version++;
    }
    public static void mutListAddObj(Object recv, Object val) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        ((KeelRt.KList) m.content).pushObj(val);
        m.version++;
    }
    public static void listBuilderAddI64(Object recv, long val) { unwrapListBuilder(recv).pushI64(val); }
    public static void listBuilderAddF64(Object recv, double val) { unwrapListBuilder(recv).pushF64(val); }
    public static void listBuilderAddObj(Object recv, Object val) { unwrapListBuilder(recv).pushObj(val); }
    public static void mutListPushI64(Object recv, long val) {
        if (recv instanceof KeelRt.KMutable) { mutListAddI64(recv, val); return; }
        unwrapListBuilder(recv).pushI64(val);
    }
    public static void mutListPushF64(Object recv, double val) {
        if (recv instanceof KeelRt.KMutable) { mutListAddF64(recv, val); return; }
        unwrapListBuilder(recv).pushF64(val);
    }
    public static void mutListPushObj(Object recv, Object val) {
        if (recv instanceof KeelRt.KMutable) { mutListAddObj(recv, val); return; }
        unwrapListBuilder(recv).pushObj(val);
    }
    public static void mutListPopDiscard(Object recv) {
        if (((KeelRt.KList) unwrapContents(recv)).popDiscard()) bumpVersion(recv);
    }
    public static Object mutListPopObj(Object recv) {
        Object inner = unwrapContents(recv);
        KeelRt.KList l = (KeelRt.KList) inner;
        if (l.kind == KeelRt.KList.KIND_I64) {
            if (l.len == 0) return KeelRt.OPT_NONE;
            long v = l.i64[--l.len];
            bumpVersion(recv);
            return KeelRt.someI64(v);
        }
        if (l.kind == KeelRt.KList.KIND_F64) {
            if (l.len == 0) return KeelRt.OPT_NONE;
            double v = l.f64[--l.len];
            bumpVersion(recv);
            return KeelRt.someF64(v);
        }
        Object last = l.popObj();
        if (last == null) return KeelRt.OPT_NONE;
        bumpVersion(recv);
        return KeelRt.some(last);
    }
    public static Object listMakeI64(long[] vals) {
        KeelRt.KList l = KeelRt.KList.newI64(vals.length);
        System.arraycopy(vals, 0, l.i64, 0, vals.length);
        l.len = vals.length;
        return l;
    }
    public static Object listMakeF64(double[] vals) {
        KeelRt.KList l = KeelRt.KList.newF64(vals.length);
        System.arraycopy(vals, 0, l.f64, 0, vals.length);
        l.len = vals.length;
        return l;
    }
    public static Object recordGetObj(Object recv, int idx) { return ((KeelRt.KRecord) recv).fields[idx]; }
    public static long recordGetI64(Object recv, int idx) { return ((Long) ((KeelRt.KRecord) recv).fields[idx]).longValue(); }
    public static double recordGetF64(Object recv, int idx) { return Double.longBitsToDouble(((KeelRt.KFloat) ((KeelRt.KRecord) recv).fields[idx]).bits); }
    public static Object classGetObj(Object recv, int idx) { return ((KeelRt.KClass) recv).getField(idx); }
    public static long classGetI64(Object recv, int idx) { return ((KeelRt.KClass) recv).getFieldI64(idx); }
    public static double classGetF64(Object recv, int idx) { return ((KeelRt.KClass) recv).getFieldF64(idx); }
    public static void classSetObj(Object recv, int idx, Object val) { ((KeelRt.KClass) recv).setFieldObj(idx, val); }
    public static void classSetI64(Object recv, int idx, long val) { ((KeelRt.KClass) recv).setFieldI64(idx, val); }
    public static void classSetF64(Object recv, int idx, double val) { ((KeelRt.KClass) recv).setFieldF64(idx, val); }
    public static Object fieldGetIdx(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KRecord) return ((KeelRt.KRecord) c).fields[idx];
        return ((KeelRt.KClass) c).getField(idx);
    }
    public static long fieldGetIdxI64(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KRecord) return ((Long) ((KeelRt.KRecord) c).fields[idx]).longValue();
        return ((KeelRt.KClass) c).getFieldI64(idx);
    }
    public static double fieldGetIdxF64(Object recv, int idx) {
        Object c = unwrapContents(recv);
        if (c instanceof KeelRt.KRecord) return Double.longBitsToDouble(((KeelRt.KFloat) ((KeelRt.KRecord) c).fields[idx]).bits);
        return ((KeelRt.KClass) c).getFieldF64(idx);
    }
    public static void fieldSetIdx(Object recv, int idx, Object val) {
        ((KeelRt.KClass) unwrapContents(recv)).setFieldObj(idx, val);
    }
    public static void fieldSetIdxI64(Object recv, int idx, long val) {
        ((KeelRt.KClass) unwrapContents(recv)).setFieldI64(idx, val);
    }
    public static void fieldSetIdxF64(Object recv, int idx, double val) {
        ((KeelRt.KClass) unwrapContents(recv)).setFieldF64(idx, val);
    }
    public static int tagIsBool(Object v, String tag) {
        String vt = ((KeelRt.KVariant) v).tag;
        return (vt == tag || vt.equals(tag)) ? 1 : 0;
    }
    public static String variantTag(Object v) {
        return ((KeelRt.KVariant) v).tag;
    }
    public static int strTagEq(Object a, String b) {
        return (a == b || ((String) a).equals(b)) ? 1 : 0;
    }
    public static int muxIdx(long idx, int limit) {
        int m = (int) ((idx >> 63) | (((long) (limit - 1) - idx) >> 63));
        return ((int) idx & ~m) | (limit & m);
    }
    public static Object variant0Key(String owner, String tag, String key) {
        KeelRt.KVariant v = KeelValOps.ZERO_VARIANTS.get(key);
        if (v != null) return v;
        KeelRt.KVariant nv = new KeelRt.KVar0(owner, tag);
        if (KeelValOps.ZERO_VARIANTS.size() < KeelValOps.ZERO_VARIANT_CACHE_MAX) {
            KeelRt.KVariant prev = KeelValOps.ZERO_VARIANTS.putIfAbsent(key, nv);
            if (prev != null) return prev;
        }
        return nv;
    }
    public static Object variant0(String owner, String tag) {
        if ("Option".equals(owner) && "None".equals(tag)) return KeelRt.OPT_NONE;
        return variant0Key(owner, tag, owner + "\0" + tag);
    }
    public static KeelRt.KList localListNewI64() { return KeelRt.KList.newI64(8); }
    public static KeelRt.KList localListNewF64() { return KeelRt.KList.newF64(8); }
    public static long klistI64Get(KeelRt.KList l, long idx, int spanId) {
        if (idx < 0L || idx >= (long) l.len) KeelRt.panicOob(spanId);
        return l.i64[(int) idx];
    }
    public static void klistI64Set(KeelRt.KList l, long idx, long val, int spanId) {
        if (idx < 0L || idx >= (long) l.len) KeelRt.panicOob(spanId);
        l.i64[(int) idx] = val;
    }
    public static void klistI64Add(KeelRt.KList l, long val) { l.pushI64(val); }
    public static long klistI64Len(KeelRt.KList l) { return (long) l.len; }
    public static long klistI64PopUnchecked(KeelRt.KList l) { return l.i64[--l.len]; }
    public static double klistF64Get(KeelRt.KList l, long idx, int spanId) {
        if (idx < 0L || idx >= (long) l.len) KeelRt.panicOob(spanId);
        return l.f64[(int) idx];
    }
    public static void klistF64Set(KeelRt.KList l, long idx, double val, int spanId) {
        if (idx < 0L || idx >= (long) l.len) KeelRt.panicOob(spanId);
        l.f64[(int) idx] = val;
    }
    public static void klistF64Add(KeelRt.KList l, double val) { l.pushF64(val); }
    public static long klistF64Len(KeelRt.KList l) { return (long) l.len; }
    public static double klistF64PopUnchecked(KeelRt.KList l) { return l.f64[--l.len]; }
    public static Object klistCopy(KeelRt.KList l) { return l.copy(); }
    public static Object klistPopObj(KeelRt.KList l) {
        if (l.kind == KeelRt.KList.KIND_I64) return l.len == 0 ? KeelRt.OPT_NONE : KeelRt.someI64(l.i64[--l.len]);
        if (l.kind == KeelRt.KList.KIND_F64) return l.len == 0 ? KeelRt.OPT_NONE : KeelRt.someF64(l.f64[--l.len]);
        Object last = l.popObj();
        return last == null ? KeelRt.OPT_NONE : KeelRt.some(last);
    }
    public static Object klistGetOptObj(KeelRt.KList l, long idx) {
        if (idx < 0L || idx >= (long) l.size()) return KeelRt.OPT_NONE;
        if (l.kind == KeelRt.KList.KIND_I64) return KeelRt.someI64(l.i64[(int) idx]);
        if (l.kind == KeelRt.KList.KIND_F64) return KeelRt.someF64(l.f64[(int) idx]);
        return KeelRt.some(l.getObj((int) idx));
    }
    public static int klistHasIdx(KeelRt.KList l, long idx) {
        return (idx >= 0L && idx < (long) l.len) ? 1 : 0;
    }
    public static int klistNonEmpty(KeelRt.KList l) {
        return l.len > 0 ? 1 : 0;
    }
    public static Object listGetOrNull(Object recv, long idx) {
        KeelRt.KList l = (recv instanceof KeelRt.KList) ? (KeelRt.KList) recv : (KeelRt.KList) unwrapContents(recv);
        if (l.kind == KeelRt.KList.KIND_OBJ) {
            ArrayList<Object> xs = l.items;
            if (idx < 0L || idx >= (long) xs.size()) return null;
            return xs.get((int) idx);
        }
        if (idx < 0L || idx >= (long) l.len) return null;
        return l.getObj((int) idx);
    }
    public static Object mutListPopOrNull(Object recv) {
        KeelRt.KList l = (KeelRt.KList) unwrapContents(recv);
        Object last = l.popObj();
        if (last != null) bumpVersion(recv);
        return last;
    }
    public static int listHasIdx(Object recv, long idx) {
        KeelRt.KList l = (recv instanceof KeelRt.KList) ? (KeelRt.KList) recv : (KeelRt.KList) unwrapContents(recv);
        return (idx >= 0L && idx < (long) l.size()) ? 1 : 0;
    }
    public static int mutListNonEmpty(Object recv) {
        KeelRt.KList l = (KeelRt.KList) unwrapContents(recv);
        return l.size() > 0 ? 1 : 0;
    }
    public static long mutListPopUncheckedI64(Object recv) {
        KeelRt.KMutable m = (KeelRt.KMutable) recv;
        KeelRt.KList l = (KeelRt.KList) m.content;
        m.version++;
        if (l.kind == KeelRt.KList.KIND_I64) return l.i64[--l.len];
        return ((Long) l.popObj()).longValue();
    }
    public static Object builderNewSimple(int kind) {
        return builderNew(kind, KeelRt.EMPTY_OBJS);
    }
    static KeelRt.KByteBuilder unwrapByteBuilder(Object bObj) {
        KeelRt.KBuilder b = (KeelRt.KBuilder) bObj;
        if (b.frozen) KeelRt.panicFrozen();
        return (KeelRt.KByteBuilder) b.inner;
    }
    public static void byteBuilderPushByte(Object bObj, long byteVal, int spanId) {
        if ((byteVal & ~255L) != 0L) KeelRt.panicByteRange(spanId);
        unwrapByteBuilder(bObj).fastPush((byte) byteVal);
    }
    public static void checkByteRange(long byteVal, int spanId) {
        if ((byteVal & ~255L) != 0L) KeelRt.panicByteRange(spanId);
    }
    public static void byteBuilderPushU64LE(Object bObj, long word) {
        KeelRt.KByteBuilder bb = unwrapByteBuilder(bObj);
        int i = bb.len;
        byte[] a = bb.buf;
        if (i > a.length - 8) {
            bb.ensure(8);
            a = bb.buf;
        }
        KeelRt.LE_LONG.set(a, i, word);
        bb.len = i + 8;
    }
    public static boolean byteBuilderTryPush8(
        Object bObj,
        long b0, long b1, long b2, long b3,
        long b4, long b5, long b6, long b7
    ) {
        if (((b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7) & ~255L) != 0L) return false;
        KeelRt.KByteBuilder bb = unwrapByteBuilder(bObj);
        int i = bb.len;
        byte[] a = bb.buf;
        if (i > a.length - 8) {
            bb.ensure(8);
            a = bb.buf;
        }
        a[i] = (byte) b0;
        a[i + 1] = (byte) b1;
        a[i + 2] = (byte) b2;
        a[i + 3] = (byte) b3;
        a[i + 4] = (byte) b4;
        a[i + 5] = (byte) b5;
        a[i + 6] = (byte) b6;
        a[i + 7] = (byte) b7;
        bb.len = i + 8;
        return true;
    }
    public static void byteBuilderSetByte(Object bObj, long idx, long byteVal, int spanId) {
        KeelRt.KBuilder b = (KeelRt.KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KeelRt.KByteBuilder bb = (KeelRt.KByteBuilder) b.inner;
        int i = checkIndex(spanId, bb.len, idx);
        int bv = checkByte(spanId, byteVal);
        bb.buf[i] = (byte) bv;
    }
    public static void byteBuilderPushString(Object bObj, Object sObj) {
        KeelRt.KBuilder b = (KeelRt.KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KeelRt.KByteBuilder bb = (KeelRt.KByteBuilder) b.inner;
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
        KeelRt.KBuilder b = (KeelRt.KBuilder) bObj;
        if (b.frozen) throw new IllegalStateException("frozen builder");
        KeelRt.KBytes view = asView(sliceObj);
        ((KeelRt.KByteBuilder) b.inner).pushBytes(view.data, view.start, view.len);
    }
    public static Object strEmptyBytes() { return KeelRt.EMPTY_KBYTES; }
    static final class Utf8View {
        final String text;
        final int length;
        byte[] cachedBytes;
        int bytePos;
        int charPos;

        Utf8View(String text, int length) {
            this.text = text;
            this.length = length;
        }
        long at(long index, int spanId) {
            if (index < 0 || index >= length) KeelRt.panicOob(spanId);
            if (cachedBytes != null) return cachedBytes[(int) index] & 255L;
            if (index < bytePos) {
                cachedBytes = KeelIo.encodeUtf8(text);
                return cachedBytes[(int) index] & 255L;
            }
            while (true) {
                int cp = text.codePointAt(charPos);
                int width = cp < 128 ? 1 : cp < 2048 ? 2 : cp < 65536 ? 3 : 4;
                int offset = (int) index - bytePos;
                if (offset < width) {
                    if (width == 1) return cp;
                    if (offset == 0) return (0xff << (8 - width) & 255) | (cp >>> (6 * (width - 1)));
                    return 0x80 | ((cp >>> (6 * (width - offset - 1))) & 63);
                }
                bytePos += width;
                charPos += Character.charCount(cp);
            }
        }
    }
    static Object utf8ViewLarge(String s) {
        int n = utf8ByteLen(s);
        if (n < 0) return KeelIo.encodeUtf8(s);
        return n == s.length() ? s : new Utf8View(s, n);
    }
    public static Object utf8View(Object source) {
        String s = (String) unwrapContents(source);
        return s.length() <= 256 ? KeelIo.encodeUtf8(s) : utf8ViewLarge(s);
    }
    static long utf8LenSlow(Object view) {
        if (view instanceof String) return ((String) view).length();
        if (view instanceof Utf8View) return ((Utf8View) view).length;
        return ((KeelRt.KBytes) view).len;
    }
    public static long utf8Len(Object view) {
        return view instanceof byte[] ? (long) ((byte[]) view).length : utf8LenSlow(view);
    }
    static long utf8AtSlow(Object view, long index, int spanId) {
        if (view instanceof String) {
            String s = (String) view;
            if (index < 0 || index >= s.length()) KeelRt.panicOob(spanId);
            return s.charAt((int) index);
        }
        if (view instanceof Utf8View) return ((Utf8View) view).at(index, spanId);
        return ((KeelRt.KBytes) view).getU8(index, spanId);
    }
    public static long utf8At(Object view, long index, int spanId) {
        if (view instanceof byte[]) {
            byte[] b = (byte[]) view;
            if (index < 0L || index >= (long) b.length) KeelRt.panicOob(spanId);
            return (long) (b[(int) index] & 0xff);
        }
        return utf8AtSlow(view, index, spanId);
    }
    public static Object strToBytes(Object sObj) {
        String s = (String) unwrapContents(sObj);
        int n = s.length();
        if (n == 0) return KeelRt.EMPTY_KBYTES;
        byte[] out = new byte[n];
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c >= 0x80) {
                byte[] full = KeelIo.encodeUtf8(s);
                return new KeelRt.KBytes(full, 0, full.length);
            }
            out[i] = (byte) c;
        }
        return new KeelRt.KBytes(out, 0, n);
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
        int n = s.length();
        long count = 0L;
        for (int i = 0; i < n; i++) {
            char c = s.charAt(i);
            if (c >= 0xd800) {
                if (c <= 0xdbff) {
                    if (i + 1 >= n) return (long) runesOf(s, false).size();
                    char lo = s.charAt(i + 1);
                    if (lo < 0xdc00 || lo > 0xdfff) return (long) runesOf(s, false).size();
                    i++;
                } else if (c <= 0xdfff) {
                    return (long) runesOf(s, false).size();
                }
            }
            count++;
        }
        return count;
    }
    public static Object strRuneSpans(Object sObj) {
        return runesOf((String) sObj, true);
    }
    public static Object bytesToStrResult(Object bObj) {
        KeelRt.KBytes b = (KeelRt.KBytes) unwrapContents(bObj);
        try {
            return KeelRt.ok(KeelIo.decodeUtf8Strict(b.data, b.start, b.len));
        } catch (CharacterCodingException e) {
            return KeelRt.err("invalid UTF-8");
        }
    }
    public static Object listGetOptObj(Object recv, long idx) {
        KeelRt.KList l = (KeelRt.KList) unwrapContents(recv);
        if (idx < 0L || idx >= (long) l.size()) return KeelRt.OPT_NONE;
        if (l.kind == KeelRt.KList.KIND_I64) return KeelRt.someI64(l.i64[(int) idx]);
        if (l.kind == KeelRt.KList.KIND_F64) return KeelRt.someF64(l.f64[(int) idx]);
        return KeelRt.some(l.getObj((int) idx));
    }
    public static Object listJoin(Object recv, Object sepObj) {
        KeelRt.KList l = (KeelRt.KList) unwrapContents(recv);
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
        if (c instanceof KeelRt.KList) return ((KeelRt.KList) c).copy();
        if (c instanceof KeelRt.KSet) return new KeelRt.KSet(((KeelRt.KSet) c).table.snapshot());
        return new KeelRt.KMap(((KeelRt.KMap) c).table.snapshot());
    }
    private static Object tableEntriesSmall(KeelRt.KTable t, int n) {
        ArrayList<Object> out = new ArrayList<Object>(n);
        Object[] tk = t.keys;
        long[] tki = t.keyI64;
        long[] tvi = t.itemI64;
        if (tki == null && tvi == null) {
            for (int i = 0; i < n; i++) {
                out.add(new KeelRt.KTuple(tk[i], tk[i + KeelRt.KTable.SMALL_CAP]));
            }
        } else {
            for (int i = 0; i < n; i++) {
                Object ek = tk[i];
                Object ev = tk[i + KeelRt.KTable.SMALL_CAP];
                if (ek == KeelRt.UNBOXED_I64 && ev == KeelRt.UNBOXED_I64) {
                    out.add(KeelRt.KTuple.ofJJ(tki[i], tvi[i]));
                } else {
                    Object kObj = ek == KeelRt.UNBOXED_I64 ? Long.valueOf(tki[i]) : ek;
                    Object vObj = ev == KeelRt.UNBOXED_I64 ? Long.valueOf(tvi[i]) : ev;
                    out.add(new KeelRt.KTuple(kObj, vObj));
                }
            }
        }
        return new KeelRt.KList(out);
    }
    static Object tableEntries(KeelRt.KTable t) {
        int n = t.count;
        if (n == 0) return new KeelRt.KList(new ArrayList<Object>(0));
        if (t.buckets == null) return tableEntriesSmall(t, n);
        ArrayList<Object> out = new ArrayList<Object>(n);
        Object[] tk = t.keys;
        long[] tki = t.keyI64;
        long[] tvi = t.itemI64;
        int[] on = t.orderNext;
        Object[] tv = t.items;
        for (int cur = t.orderHead; cur >= 0; cur = on[cur]) {
            Object ek = tk[cur];
            Object ev = tv[cur];
            if (ek == KeelRt.UNBOXED_I64 && ev == KeelRt.UNBOXED_I64) {
                out.add(KeelRt.KTuple.ofJJ(tki[cur], tvi[cur]));
            } else {
                Object kObj = ek == KeelRt.UNBOXED_I64 ? Long.valueOf(tki[cur]) : ek;
                Object vObj = ev == KeelRt.UNBOXED_I64 ? Long.valueOf(tvi[cur]) : ev;
                out.add(new KeelRt.KTuple(kObj, vObj));
            }
        }
        return new KeelRt.KList(out);
    }
    public static Object mapEntries(Object recv) {
        return tableEntries(((KeelRt.KMap) unwrapContents(recv)).table);
    }
    static KeelRt.KTable unwrapMap(Object rawRecv) {
        if (rawRecv instanceof KeelRt.KMutable) return ((KeelRt.KMap) ((KeelRt.KMutable) rawRecv).content).table;
        if (rawRecv instanceof KeelRt.KMap) return ((KeelRt.KMap) rawRecv).table;
        return ((KeelRt.KMap) unwrapContents(rawRecv)).table;
    }
    static void mapInsertDiscardI64(KeelRt rt, int depth, int spanId, Object rawRecv, long kv, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.fnvIntKey(kv);
        int slot = KeelValOps.tableLookupI64(rt, spanId, depth, t, h, kv);
        if (slot < 0) {
            if (val instanceof Long) t.addI64I64(h, kv, ((Long) val).longValue());
            else t.addRaw(h, kv, KeelRt.UNBOXED_I64, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
    }
    static void mapInsertDiscardStr(Object rawRecv, String sk, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = fnvHashString(KeelRt.FNV_OFFSET, sk);
        int slot = KeelValOps.tableLookupStr(t, h, sk);
        if (slot < 0) {
            if (val instanceof Long) t.addRaw(h, 0L, sk, ((Long) val).longValue(), KeelRt.UNBOXED_I64);
            else t.addRaw(h, 0L, sk, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
    }
    static void mapInsertDiscardObj(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.hashValueSlow(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookupObj(rt, spanId, depth, t, h, key);
        if (slot < 0) {
            if (val instanceof Long) t.addRaw(h, 0L, key, ((Long) val).longValue(), KeelRt.UNBOXED_I64);
            else t.addRaw(h, 0L, key, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
    }
    static Object mapGetI64(KeelRt rt, int depth, int spanId, Object rawRecv, long kv) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.fnvIntKey(kv);
        int slot = KeelValOps.tableLookupI64(rt, spanId, depth, t, h, kv);
        return slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
    }
    static Object mapGetStr(Object rawRecv, String sk) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = fnvHashString(KeelRt.FNV_OFFSET, sk);
        int slot = KeelValOps.tableLookupStr(t, h, sk);
        return slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
    }
    static Object mapGetObj(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.hashValueSlow(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookupObj(rt, spanId, depth, t, h, key);
        return slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
    }
    static Object mapRemoveI64(KeelRt rt, int depth, int spanId, Object rawRecv, long kv) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.fnvIntKey(kv);
        int slot = KeelValOps.tableLookupI64(rt, spanId, depth, t, h, kv);
        if (slot < 0) return KeelRt.OPT_NONE;
        Object prev = t.someItemAt(slot);
        t.removeAt(slot);
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    static Object mapRemoveStr(Object rawRecv, String sk) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = fnvHashString(KeelRt.FNV_OFFSET, sk);
        int slot = KeelValOps.tableLookupStr(t, h, sk);
        if (slot < 0) return KeelRt.OPT_NONE;
        Object prev = t.someItemAt(slot);
        t.removeAt(slot);
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    static Object mapRemoveObj(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.hashValueSlow(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookupObj(rt, spanId, depth, t, h, key);
        if (slot < 0) return KeelRt.OPT_NONE;
        Object prev = t.someItemAt(slot);
        t.removeAt(slot);
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    static Object mapInsertSyncI64(KeelRt rt, int depth, int spanId, Object rawRecv, long kv, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.fnvIntKey(kv);
        int slot = KeelValOps.tableLookupI64(rt, spanId, depth, t, h, kv);
        Object prev = slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
        if (slot < 0) {
            if (val instanceof Long) t.addI64I64(h, kv, ((Long) val).longValue());
            else t.addRaw(h, kv, KeelRt.UNBOXED_I64, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    static Object mapInsertSyncStr(Object rawRecv, String sk, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = fnvHashString(KeelRt.FNV_OFFSET, sk);
        int slot = KeelValOps.tableLookupStr(t, h, sk);
        Object prev = slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
        if (slot < 0) {
            if (val instanceof Long) t.addRaw(h, 0L, sk, ((Long) val).longValue(), KeelRt.UNBOXED_I64);
            else t.addRaw(h, 0L, sk, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    static Object mapInsertSyncObj(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) {
        KeelRt.KTable t = unwrapMap(rawRecv);
        long h = KeelValOps.hashValueSlow(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookupObj(rt, spanId, depth, t, h, key);
        Object prev = slot >= 0 ? t.someItemAt(slot) : KeelRt.OPT_NONE;
        if (slot < 0) {
            if (val instanceof Long) t.addRaw(h, 0L, key, ((Long) val).longValue(), KeelRt.UNBOXED_I64);
            else t.addRaw(h, 0L, key, 0L, val);
        } else {
            t.replaceAt(slot, val);
        }
        if (rawRecv instanceof KeelRt.KMutable) ((KeelRt.KMutable) rawRecv).version++;
        return prev;
    }
    public static Object mapInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) {
        return KeelRt.mapInsertSync(rt, depth, spanId, rawRecv, key, val);
    }
    public static void mapInsertDiscard(KeelRt rt, int depth, int spanId, Object rawRecv, Object key, Object val) {
        KeelRt.mapInsertDiscard(rt, depth, spanId, rawRecv, key, val);
    }
    public static int setInsertSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KeelRt.KTable t = ((KeelRt.KSet) unwrapContents(rawRecv)).table;
        long h = KeelValOps.hashValue(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookup(rt, spanId, depth, t, h, key);
        if (slot >= 0) return 0;
        t.add(h, key, KeelRt.UNIT);
        bumpVersion(rawRecv);
        return 1;
    }
    public static Object mapGetSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        return KeelRt.mapGetSync(rt, depth, spanId, rawRecv, key);
    }
    public static int colContainsSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        Object c = unwrapContents(rawRecv);
        KeelRt.KTable t = c instanceof KeelRt.KSet ? ((KeelRt.KSet) c).table : ((KeelRt.KMap) c).table;
        long h = KeelValOps.hashValue(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        return KeelValOps.tableLookup(rt, spanId, depth, t, h, key) >= 0 ? 1 : 0;
    }
    public static Object mapRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        return KeelRt.mapRemoveSync(rt, depth, spanId, rawRecv, key);
    }
    public static int setRemoveSync(KeelRt rt, int depth, int spanId, Object rawRecv, Object key) {
        KeelRt.KTable t = ((KeelRt.KSet) unwrapContents(rawRecv)).table;
        long h = KeelValOps.hashValue(rt, spanId, depth, KeelRt.FNV_OFFSET, key);
        int slot = KeelValOps.tableLookup(rt, spanId, depth, t, h, key);
        if (slot < 0) return 0;
        t.removeAt(slot);
        bumpVersion(rawRecv);
        return 1;
    }
    public static Object collectionMemberSync(KeelRt rt, int depth, int spanId, String op, Object[] args) {
        return collectionMember(rt, spanId, depth, op, args);
    }
    static Object[] concatArgs(Object[] a, Object b) {
        Object[] out = Arrays.copyOf(a, a.length + 1);
        out[a.length] = b;
        return out;
    }
    static Object[] concatArgs2(Object[] a, Object b, Object c) {
        Object[] out = Arrays.copyOf(a, a.length + 2);
        out[a.length] = b;
        out[a.length + 1] = c;
        return out;
    }
    static Object[] concatArrays(Object[] a, Object[] b) {
        if (a.length == 0) return b;
        if (b.length == 0) return a;
        Object[] out = Arrays.copyOf(a, a.length + b.length);
        System.arraycopy(b, 0, out, a.length, b.length);
        return out;
    }
}
