import java.io.ByteArrayOutputStream;
import java.io.Closeable;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.RandomAccessFile;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.StandardSocketOptions;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Host I/O helpers for the Keel JVM backend.
 * Targets JDK 21 LTS / Android API 34+ standard APIs (java.io, java.nio.file,
 * java.nio.channels, java.nio.charset, java.util).
 */
final class KeelIo {
    static final int MAX_CAPTURE_BYTES = 16 * 1024 * 1024;
    private static boolean stdinEof = false;
    private static byte[] stdinCache = new byte[0];
    private static int stdinPos = 0;

    static final class LockedFile {
        final RandomAccessFile raf;
        final FileChannel channel;
        final FileLock lock;
        LockedFile(RandomAccessFile raf, FileChannel channel, FileLock lock) {
            this.raf = raf;
            this.channel = channel;
            this.lock = lock;
        }
    }

    private final Map<Long, LockedFile> locks = new HashMap<Long, LockedFile>();
    private long nextLockToken = 1L;
    final ConcurrentHashMap<Long, Closeable> netHandles = new ConcurrentHashMap<Long, Closeable>();
    private final AtomicLong nextNetHandle = new AtomicLong(1L);
    private ByteBuffer netDirectBuf;

    private ByteBuffer directBuf() {
        if (netDirectBuf == null) netDirectBuf = ByteBuffer.allocateDirect(65536);
        return netDirectBuf;
    }

    long registerNet(Closeable c) {
        long id = nextNetHandle.getAndIncrement();
        netHandles.put(Long.valueOf(id), c);
        return id;
    }

    Closeable getNet(long id) {
        return netHandles.get(Long.valueOf(id));
    }

    static String mapNetError(IOException e) {
        String msg = e.getMessage();
        if (msg == null) return "io error";
        String lower = msg.toLowerCase();
        if (lower.contains("refused")) return "connection refused";
        if (lower.contains("reset") || lower.contains("aborted")) return "connection reset";
        if (lower.contains("broken pipe")) return "broken pipe";
        if (lower.contains("address already in use")) return "address in use";
        if (lower.contains("timed out")) return "timeout";
        if (lower.contains("closed")) return "closed";
        return "io error";
    }

    Object netListen(String host, int port) {
        ServerSocketChannel ssc = null;
        try {
            ssc = ServerSocketChannel.open();
            ssc.configureBlocking(false);
            ssc.setOption(StandardSocketOptions.SO_REUSEADDR, Boolean.TRUE);
            ssc.bind(new InetSocketAddress(InetAddress.getByName(host), port), 1024);
            return KeelRt.ok(Long.valueOf(registerNet(ssc)));
        } catch (IOException e) {
            if (ssc != null) { try { ssc.close(); } catch (IOException ignored) {} }
            return KeelRt.err(mapNetError(e));
        }
    }

    // Returns null if would-block (EAGAIN), otherwise Ok((handle, ip, port)) or Err(msg).
    Object netTryAccept(ServerSocketChannel ssc) {
        SocketChannel sc = null;
        try {
            sc = ssc.accept();
            if (sc == null) return null;
            sc.configureBlocking(false);
            InetSocketAddress ra = (InetSocketAddress) sc.getRemoteAddress();
            String ip = ra != null && ra.getAddress() != null ? ra.getAddress().getHostAddress() : "";
            long rport = ra != null ? (long) ra.getPort() : 0L;
            long sh = registerNet(sc);
            return KeelRt.ok(new KeelRt.KTuple(new Object[] { Long.valueOf(sh), ip, Long.valueOf(rport) }));
        } catch (IOException e) {
            if (sc != null) { try { sc.close(); } catch (IOException ignored) {} }
            return KeelRt.err(mapNetError(e));
        }
    }

    // Returns null if connect is in progress (sc stored in outPending[0]), else Ok(handle) or Err(msg).
    Object netTryConnect(String host, int port, SocketChannel[] outPending) {
        SocketChannel sc = null;
        try {
            sc = SocketChannel.open();
            sc.configureBlocking(false);
            if (sc.connect(new InetSocketAddress(InetAddress.getByName(host), port))) {
                return KeelRt.ok(Long.valueOf(registerNet(sc)));
            }
            outPending[0] = sc;
            return null;
        } catch (IOException e) {
            if (sc != null) { try { sc.close(); } catch (IOException ignored) {} }
            return KeelRt.err(mapNetError(e));
        }
    }

    Object netFinishConnect(SocketChannel sc) {
        try {
            if (!sc.finishConnect()) return null;
            return KeelRt.ok(Long.valueOf(registerNet(sc)));
        } catch (IOException e) {
            try { sc.close(); } catch (IOException ignored) {}
            return KeelRt.err(mapNetError(e));
        }
    }

    // Returns null if would-block (0 bytes ready), else Ok(KBytes) or Err(msg).
    Object netTryRead(SocketChannel sc, long maxBytes) {
        if (maxBytes <= 0L) return KeelRt.ok(KeelRt.emptyBytes());
        int want = maxBytes > 65536L ? 65536 : (int) maxBytes;
        try {
            ByteBuffer bb = directBuf();
            bb.clear();
            bb.limit(want);
            int n = sc.read(bb);
            if (n == 0) return null;
            if (n < 0) return KeelRt.ok(KeelRt.emptyBytes());
            bb.flip();
            byte[] out = new byte[n];
            bb.get(out, 0, n);
            return KeelRt.ok(new KeelRt.KBytes(out, 0, n));
        } catch (IOException e) {
            return KeelRt.err(mapNetError(e));
        }
    }

    // Returns null if would-block (0 bytes written), else Ok(n) or Err(msg).
    Object netTryWrite(SocketChannel sc, KeelRt.KBytes b) {
        if (b.len == 0) return KeelRt.ok(Long.valueOf(0L));
        try {
            int n;
            if (b.len <= 65536) {
                ByteBuffer bb = directBuf();
                bb.clear();
                bb.put(b.data, b.start, b.len);
                bb.flip();
                n = sc.write(bb);
            } else {
                n = sc.write(ByteBuffer.wrap(b.data, b.start, b.len));
            }
            if (n == 0) return null;
            return KeelRt.ok(Long.valueOf((long) n));
        } catch (IOException e) {
            return KeelRt.err(mapNetError(e));
        }
    }

    static String decodeUtf8Strict(byte[] data, int off, int len) throws CharacterCodingException {
        if (len == 0) return "";
        int end = off + len;
        int i = off;
        while (i < end && data[i] >= 0) i++;
        if (i == end) {
            return new String(data, off, len, StandardCharsets.ISO_8859_1);
        }
        char[] cs = new char[len];
        int out = i - off;
        for (int k = 0; k < out; k++) cs[k] = (char) data[off + k];
        while (i < end) {
            int b0 = data[i++] & 0xff;
            if (b0 < 0x80) {
                cs[out++] = (char) b0;
            } else if ((b0 & 0xe0) == 0xc0) {
                if (b0 < 0xc2 || i >= end) throw new CharacterCodingException();
                int b1 = data[i++] & 0xff;
                if ((b1 & 0xc0) != 0x80) throw new CharacterCodingException();
                cs[out++] = (char) (((b0 & 0x1f) << 6) | (b1 & 0x3f));
            } else if ((b0 & 0xf0) == 0xe0) {
                if (i + 1 >= end) throw new CharacterCodingException();
                int b1 = data[i++] & 0xff;
                int b2 = data[i++] & 0xff;
                if ((b1 & 0xc0) != 0x80 || (b2 & 0xc0) != 0x80) throw new CharacterCodingException();
                if ((b0 == 0xe0 && b1 < 0xa0) || (b0 == 0xed && b1 > 0x9f)) throw new CharacterCodingException();
                cs[out++] = (char) (((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f));
            } else if ((b0 & 0xf8) == 0xf0) {
                if (b0 > 0xf4 || i + 2 >= end) throw new CharacterCodingException();
                int b1 = data[i++] & 0xff;
                int b2 = data[i++] & 0xff;
                int b3 = data[i++] & 0xff;
                if ((b1 & 0xc0) != 0x80 || (b2 & 0xc0) != 0x80 || (b3 & 0xc0) != 0x80) throw new CharacterCodingException();
                if ((b0 == 0xf0 && b1 < 0x90) || (b0 == 0xf4 && b1 > 0x8f)) throw new CharacterCodingException();
                int cp = (((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f)) - 0x10000;
                cs[out++] = (char) (0xd800 | (cp >>> 10));
                cs[out++] = (char) (0xdc00 | (cp & 0x3ff));
            } else {
                throw new CharacterCodingException();
            }
        }
        return new String(cs, 0, out);
    }

    static byte[] encodeUtf8(String s) {
        return s.getBytes(StandardCharsets.UTF_8);
    }

    private static boolean isReservedEnv(String name) {
        return name != null && name.startsWith("KEEL_RT_");
    }

    private static String mapIoError(IOException e, File target) {
        String msg = e.getMessage();
        if (msg == null) msg = "";
        String lower = msg.toLowerCase();
        if (target != null && !target.exists()) return "missing";
        if (lower.contains("permission") || lower.contains("denied") || lower.contains("access is denied")) {
            return "denied";
        }
        if (lower.contains("exist")) return "exists";
        if (lower.contains("not a directory")) return "not a directory";
        if (lower.contains("not empty")) return "not empty";
        return "io error";
    }

    private static byte[] readAllStream(InputStream in, int cap) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        byte[] buf = new byte[8192];
        int n;
        while ((n = in.read(buf)) != -1) {
            if (cap > 0 && out.size() + n > cap) {
                int keep = cap - out.size();
                if (keep > 0) out.write(buf, 0, keep);
                break;
            }
            out.write(buf, 0, n);
        }
        return out.toByteArray();
    }

    private static void ensureStdinChunk(int need) throws IOException {
        while (!stdinEof && stdinCache.length - stdinPos < need) {
            byte[] buf = new byte[4096];
            int n = System.in.read(buf);
            if (n == -1) {
                stdinEof = true;
                break;
            }
            if (n > 0) {
                int rem = stdinCache.length - stdinPos;
                byte[] next = new byte[rem + n];
                System.arraycopy(stdinCache, stdinPos, next, 0, rem);
                System.arraycopy(buf, 0, next, rem, n);
                stdinCache = next;
                stdinPos = 0;
            }
        }
    }

    private static int findNewlineInStdin() {
        for (int i = stdinPos; i < stdinCache.length; i++) {
            if (stdinCache[i] == (byte) '\n') return i;
        }
        return -1;
    }

    Object ioOp(KeelRt rt, int spanId, String op, Object[] args) {
        if ("file_lock".equals(op)) {
            String path = (String) args[0];
            try {
                File f = new File(path);
                File parent = f.getParentFile();
                if (parent != null && !parent.exists()) parent.mkdirs();
                RandomAccessFile raf = new RandomAccessFile(f, "rw");
                FileChannel ch = raf.getChannel();
                FileLock fl = ch.lock();
                long token = nextLockToken++;
                locks.put(Long.valueOf(token), new LockedFile(raf, ch, fl));
                return KeelRt.ok(Long.valueOf(token));
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, new File(path)));
            }
        }
        if ("file_unlock".equals(op)) {
            long token = ((Long) args[0]).longValue();
            LockedFile lf = locks.remove(Long.valueOf(token));
            if (lf == null) return KeelRt.err("io error");
            try {
                if (lf.lock != null && lf.lock.isValid()) lf.lock.release();
                lf.channel.close();
                lf.raf.close();
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("println".equals(op) || "eprintln".equals(op)) {
            String s = (String) args[0];
            try {
                byte[] bytes = encodeUtf8(s + "\n");
                OutputStream out = "eprintln".equals(op) ? System.err : System.out;
                out.write(bytes);
                out.flush();
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("write_stdout_bytes".equals(op)) {
            KeelRt.KBytes b = (KeelRt.KBytes) args[0];
            System.out.write(b.data, b.start, b.len);
            System.out.flush();
            return System.out.checkError() ? KeelRt.err("io error") : KeelRt.ok(KeelRt.UNIT);
        }
        if ("read_stdin".equals(op)) {
            try {
                ensureStdinChunk(Integer.MAX_VALUE);
                int rem = stdinCache.length - stdinPos;
                String s = decodeUtf8Strict(stdinCache, stdinPos, rem);
                stdinPos = stdinCache.length;
                return KeelRt.ok(s);
            } catch (CharacterCodingException e) {
                stdinPos = stdinCache.length;
                return KeelRt.err("invalid UTF-8");
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("read_stdin_line".equals(op)) {
            try {
                while (true) {
                    int nl = findNewlineInStdin();
                    if (nl >= 0) {
                        int lineEnd = nl;
                        if (lineEnd > stdinPos && stdinCache[lineEnd - 1] == (byte) '\r') {
                            lineEnd--;
                        }
                        String line = decodeUtf8Strict(stdinCache, stdinPos, lineEnd - stdinPos);
                        stdinPos = nl + 1;
                        return KeelRt.ok(KeelRt.some(line));
                    }
                    if (stdinEof) {
                        int rem = stdinCache.length - stdinPos;
                        if (rem == 0) return KeelRt.ok(KeelRt.none());
                        String line = decodeUtf8Strict(stdinCache, stdinPos, rem);
                        stdinPos = stdinCache.length;
                        return KeelRt.ok(KeelRt.some(line));
                    }
                    if (stdinCache.length - stdinPos >= MAX_CAPTURE_BYTES) {
                        return KeelRt.err("io error");
                    }
                    byte[] buf = new byte[4096];
                    int n = System.in.read(buf);
                    if (n == -1) {
                        stdinEof = true;
                    } else if (n > 0) {
                        int rem = stdinCache.length - stdinPos;
                        byte[] next = new byte[rem + n];
                        System.arraycopy(stdinCache, stdinPos, next, 0, rem);
                        System.arraycopy(buf, 0, next, rem, n);
                        stdinCache = next;
                        stdinPos = 0;
                    }
                }
            } catch (CharacterCodingException e) {
                return KeelRt.err("invalid UTF-8");
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("read_stdin_bytes".equals(op)) {
            long max = ((Long) args[0]).longValue();
            if (max < 0L) return KeelRt.err("io error");
            if (max == 0L) return KeelRt.ok(KeelRt.emptyBytes());
            int want = max > (long) MAX_CAPTURE_BYTES ? MAX_CAPTURE_BYTES : (int) max;
            try {
                if (stdinCache.length == stdinPos && !stdinEof) {
                    ensureStdinChunk(1);
                }
                int avail = stdinCache.length - stdinPos;
                if (avail <= 0) return KeelRt.ok(KeelRt.emptyBytes());
                int take = avail < want ? avail : want;
                byte[] out = new byte[take];
                System.arraycopy(stdinCache, stdinPos, out, 0, take);
                stdinPos += take;
                return KeelRt.ok(new KeelRt.KBytes(out, 0, take));
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("read_file".equals(op)) {
            File f = new File((String) args[0]);
            try {
                byte[] raw = readFile(f);
                return KeelRt.ok(decodeUtf8Strict(raw, 0, raw.length));
            } catch (CharacterCodingException e) {
                return KeelRt.err("invalid UTF-8");
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("read_file_bytes".equals(op)) {
            File f = new File((String) args[0]);
            try {
                byte[] raw = readFile(f);
                return KeelRt.ok(new KeelRt.KBytes(raw, 0, raw.length));
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("write_file".equals(op)) {
            File f = new File((String) args[0]);
            try {
                writeFile(f, encodeUtf8((String) args[1]));
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("write_file_bytes".equals(op)) {
            File f = new File((String) args[0]);
            KeelRt.KBytes b = (KeelRt.KBytes) args[1];
            try {
                writeFileSlice(f, b.data, b.start, b.len);
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("create_file_excl".equals(op)) {
            File f = new File((String) args[0]);
            KeelRt.KBytes b = (KeelRt.KBytes) args[1];
            try {
                if (!f.createNewFile()) return KeelRt.err("exists");
                try {
                    writeFileSlice(f, b.data, b.start, b.len);
                } catch (IOException e) {
                    f.delete();
                    return KeelRt.err(mapIoError(e, f));
                }
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("realpath".equals(op)) {
            File f = new File((String) args[0]);
            if (!f.exists()) return KeelRt.err("missing");
            try {
                return KeelRt.ok(f.getCanonicalPath());
            } catch (IOException e) {
                return KeelRt.err(mapIoError(e, f));
            }
        }
        if ("get_env".equals(op)) {
            String k = (String) args[0];
            if (isReservedEnv(k)) return KeelRt.ok(KeelRt.none());
            String val = System.getenv(k);
            return KeelRt.ok(val == null ? KeelRt.none() : KeelRt.some(val));
        }
        if ("all_env".equals(op)) {
            Map<String, String> env = System.getenv();
            ArrayList<String> keys = new ArrayList<String>();
            for (String k : env.keySet()) {
                if (!isReservedEnv(k)) keys.add(k);
            }
            Collections.sort(keys, utf8StringComparator());
            ArrayList<Object> items = new ArrayList<Object>(keys.size());
            for (int i = 0; i < keys.size(); i++) {
                String k = keys.get(i);
                items.add(new KeelRt.KTuple(new Object[] { k, env.get(k) }));
            }
            return KeelRt.ok(new KeelRt.KList(items));
        }
        if ("platform".equals(op)) {
            String os = System.getProperty("os.name", "").toLowerCase();
            String osName = os.contains("win") ? "windows" : (os.contains("mac") || os.contains("darwin") ? "macos" : "linux");
            String archRaw = System.getProperty("os.arch", "").toLowerCase();
            String arch = (archRaw.equals("amd64") || archRaw.equals("x86_64")) ? "x86_64"
                : (archRaw.contains("aarch64") || archRaw.contains("arm64") ? "arm64" : archRaw);
            return new KeelRt.KTuple(new Object[] { osName, arch });
        }
        if ("pid".equals(op)) {
            return Long.valueOf(0L);
        }
        if ("monotonic_ns".equals(op)) {
            return Long.valueOf(System.nanoTime());
        }
        if ("executable_path".equals(op)) {
            try {
                File f = new File(KeelRt.class.getProtectionDomain().getCodeSource().getLocation().toURI());
                return KeelRt.ok(f.getCanonicalPath());
            } catch (Exception e) {
                return KeelRt.err("io error");
            }
        }
        if ("current_dir".equals(op)) {
            try {
                return KeelRt.ok(new File(".").getCanonicalPath());
            } catch (IOException e) {
                return KeelRt.err("io error");
            }
        }
        if ("read_dir".equals(op)) {
            File d = new File((String) args[0]);
            if (!d.exists()) return KeelRt.err("missing");
            if (!d.isDirectory()) return KeelRt.err("not a directory");
            String[] names = d.list();
            if (names == null) return KeelRt.err("denied");
            Arrays.sort(names, utf8StringComparator());
            ArrayList<Object> items = new ArrayList<Object>(names.length);
            for (int i = 0; i < names.length; i++) items.add(names[i]);
            return KeelRt.ok(new KeelRt.KList(items));
        }
        if ("create_dir".equals(op)) {
            File d = new File((String) args[0]);
            if (d.exists()) return KeelRt.err("exists");
            return d.mkdir() ? KeelRt.ok(KeelRt.UNIT) : KeelRt.err("io error");
        }
        if ("remove_dir".equals(op)) {
            File d = new File((String) args[0]);
            if (!d.exists()) return KeelRt.err("missing");
            if (!d.isDirectory()) return KeelRt.err("not a directory");
            String[] list = d.list();
            if (list != null && list.length > 0) return KeelRt.err("not empty");
            return d.delete() ? KeelRt.ok(KeelRt.UNIT) : KeelRt.err("io error");
        }
        if ("remove_file".equals(op)) {
            File f = new File((String) args[0]);
            if (!f.exists()) return KeelRt.err("missing");
            if (f.isDirectory()) return KeelRt.err("io error");
            return f.delete() ? KeelRt.ok(KeelRt.UNIT) : KeelRt.err("io error");
        }
        if ("rename".equals(op)) {
            File src = new File((String) args[0]);
            File dst = new File((String) args[1]);
            if (!src.exists()) return KeelRt.err("missing");
            return src.renameTo(dst) ? KeelRt.ok(KeelRt.UNIT) : KeelRt.err("io error");
        }
        if ("metadata".equals(op)) {
            File f = new File((String) args[0]);
            if (!f.exists()) return KeelRt.err("missing");
            String kind = f.isDirectory() ? "dir" : (f.isFile() ? "file" : "other");
            return KeelRt.ok(new KeelRt.KTuple(new Object[] { kind, Long.valueOf(f.length()) }));
        }
        if ("run".equals(op)) {
            return runProcess((String) args[0], (KeelRt.KList) args[1], KeelRt.emptyBytes(), null, null, 0L);
        }
        if ("run_with".equals(op)) {
            KeelRt.KList overrides = (KeelRt.KList) args[3];
            KeelRt.KVariant cwdOpt = (KeelRt.KVariant) args[4];
            String cwd = "Some".equals(cwdOpt.tag) ? (String) cwdOpt.getObj(0) : null;
            long timeoutMs = ((Long) args[5]).longValue();
            return runProcess((String) args[0], (KeelRt.KList) args[1], (KeelRt.KBytes) args[2], overrides, cwd, timeoutMs);
        }
        if ("net_close".equals(op)) {
            long h = ((Long) args[0]).longValue();
            Closeable c = netHandles.remove(Long.valueOf(h));
            if (c == null) return KeelRt.err("invalid handle");
            try {
                c.close();
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapNetError(e));
            }
        }
        if ("net_shutdown_write".equals(op)) {
            Closeable c = getNet(((Long) args[0]).longValue());
            if (!(c instanceof SocketChannel)) return KeelRt.err("invalid handle");
            try {
                ((SocketChannel) c).shutdownOutput();
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapNetError(e));
            }
        }
        if ("net_local_addr".equals(op)) {
            Closeable c = getNet(((Long) args[0]).longValue());
            try {
                InetSocketAddress la = null;
                if (c instanceof ServerSocketChannel) la = (InetSocketAddress) ((ServerSocketChannel) c).getLocalAddress();
                else if (c instanceof SocketChannel) la = (InetSocketAddress) ((SocketChannel) c).getLocalAddress();
                else return KeelRt.err("invalid handle");
                if (la == null) return KeelRt.err("not bound");
                String ip = la.getAddress() != null ? la.getAddress().getHostAddress() : "0.0.0.0";
                return KeelRt.ok(new KeelRt.KTuple(new Object[] { ip, Long.valueOf((long) la.getPort()) }));
            } catch (IOException e) {
                return KeelRt.err(mapNetError(e));
            }
        }
        if ("net_peer_addr".equals(op)) {
            Closeable c = getNet(((Long) args[0]).longValue());
            if (!(c instanceof SocketChannel)) return KeelRt.err("invalid handle");
            try {
                InetSocketAddress ra = (InetSocketAddress) ((SocketChannel) c).getRemoteAddress();
                if (ra == null) return KeelRt.err("not connected");
                String ip = ra.getAddress() != null ? ra.getAddress().getHostAddress() : "";
                return KeelRt.ok(new KeelRt.KTuple(new Object[] { ip, Long.valueOf((long) ra.getPort()) }));
            } catch (IOException e) {
                return KeelRt.err(mapNetError(e));
            }
        }
        if ("net_tcp_set_nodelay".equals(op)) {
            Closeable c = getNet(((Long) args[0]).longValue());
            if (!(c instanceof SocketChannel)) return KeelRt.err("invalid handle");
            try {
                ((SocketChannel) c).setOption(StandardSocketOptions.TCP_NODELAY, (Boolean) args[1]);
                return KeelRt.ok(KeelRt.UNIT);
            } catch (IOException e) {
                return KeelRt.err(mapNetError(e));
            }
        }
        if (op.startsWith("net_")) {
            return KeelRt.err("unsupported");
        }
        throw new IllegalStateException("unknown io op: " + op);
    }

    private static Object runProcess(String prog, KeelRt.KList argList, KeelRt.KBytes stdinBytes,
                                     KeelRt.KList envOverrides, String cwd, long timeoutMs) {
        int argc = argList.size();
        List<String> cmd = new ArrayList<String>(1 + argc);
        cmd.add(prog);
        for (int i = 0; i < argc; i++) {
            cmd.add((String) argList.getObj(i));
        }
        ProcessBuilder pb = new ProcessBuilder(cmd);
        Map<String, String> env = pb.environment();
        ArrayList<String> toRemove = new ArrayList<String>();
        for (String k : env.keySet()) {
            if (isReservedEnv(k)) toRemove.add(k);
        }
        for (int i = 0; i < toRemove.size(); i++) env.remove(toRemove.get(i));
        if (envOverrides != null) {
            int ovLen = envOverrides.size();
            for (int i = 0; i < ovLen; i++) {
                KeelRt.KTuple pair = (KeelRt.KTuple) envOverrides.getObj(i);
                String k = (String) pair.getObj(0);
                KeelRt.KVariant v = (KeelRt.KVariant) pair.getObj(1);
                if ("Some".equals(v.tag)) {
                    env.put(k, (String) v.getObj(0));
                } else {
                    env.remove(k);
                }
            }
        }
        if (cwd != null) pb.directory(new File(cwd));
        try {
            final Process proc = pb.start();
            OutputStream pIn = proc.getOutputStream();
            if (stdinBytes.len > 0) {
                try {
                    pIn.write(stdinBytes.data, stdinBytes.start, stdinBytes.len);
                    pIn.flush();
                } catch (IOException ignored) {
                }
            }
            try {
                pIn.close();
            } catch (IOException ignored) {
            }
            final byte[][] outHolder = new byte[2][];
            final IOException[] errHolder = new IOException[2];
            Thread tOut = new Thread(new Runnable() {
                public void run() {
                    try {
                        outHolder[0] = readAllStream(proc.getInputStream(), MAX_CAPTURE_BYTES);
                    } catch (IOException e) {
                        errHolder[0] = e;
                        outHolder[0] = new byte[0];
                    }
                }
            });
            Thread tErr = new Thread(new Runnable() {
                public void run() {
                    try {
                        outHolder[1] = readAllStream(proc.getErrorStream(), MAX_CAPTURE_BYTES);
                    } catch (IOException e) {
                        errHolder[1] = e;
                        outHolder[1] = new byte[0];
                    }
                }
            });
            tOut.start();
            tErr.start();
            int exitCode = 0;
            if (timeoutMs > 0L) {
                long deadline = System.currentTimeMillis() + timeoutMs;
                boolean finished = false;
                while (true) {
                    try {
                        exitCode = proc.exitValue();
                        finished = true;
                        break;
                    } catch (IllegalThreadStateException notYet) {
                        if (System.currentTimeMillis() >= deadline) {
                            proc.destroy();
                            break;
                        }
                        try {
                            Thread.sleep(5L);
                        } catch (InterruptedException ie) {
                            Thread.currentThread().interrupt();
                            proc.destroy();
                            break;
                        }
                    }
                }
                if (!finished) {
                    tOut.join(1000L);
                    tErr.join(1000L);
                    return KeelRt.err("timeout");
                }
            } else {
                exitCode = proc.waitFor();
            }
            tOut.join();
            tErr.join();
            if (errHolder[0] != null || errHolder[1] != null) return KeelRt.err("io error");
            byte[] so = outHolder[0] != null ? outHolder[0] : new byte[0];
            byte[] se = outHolder[1] != null ? outHolder[1] : new byte[0];
            return KeelRt.ok(new KeelRt.KTuple(new Object[] {
                Long.valueOf((long) exitCode),
                new KeelRt.KBytes(so, 0, so.length),
                new KeelRt.KBytes(se, 0, se.length)
            }));
        } catch (IOException e) {
            return KeelRt.err(mapIoError(e, new File(prog)));
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return KeelRt.err("io error");
        }
    }

    private static byte[] readFile(File f) throws IOException {
        return Files.readAllBytes(f.toPath());
    }

    private static void writeFile(File f, byte[] data) throws IOException {
        writeFileSlice(f, data, 0, data.length);
    }

    private static void writeFileSlice(File f, byte[] data, int off, int len) throws IOException {
        try (FileChannel ch = FileChannel.open(
                f.toPath(),
                StandardOpenOption.CREATE,
                StandardOpenOption.WRITE,
                StandardOpenOption.TRUNCATE_EXISTING)) {
            ByteBuffer bb = ByteBuffer.wrap(data, off, len);
            while (bb.hasRemaining()) ch.write(bb);
        }
    }

    static Comparator<String> utf8StringComparator() {
        return new Comparator<String>() {
            public int compare(String a, String b) {
                return KeelRt.compareStrings(a, b);
            }
        };
    }
}
