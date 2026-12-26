// Keel CLR Managed Runtime Shim - HostOps, NetManager & Async Socket I/O (ABI v1)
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

        private static byte[] ReadAllBytesFast(string path)
        {
            using (SafeFileHandle h = File.OpenHandle(path, FileMode.Open, FileAccess.Read, FileShare.Read, FileOptions.SequentialScan))
            {
                long len64 = RandomAccess.GetLength(h);
                if (len64 == 0L) return Val.EmptyBytes;
                int len = checked((int)len64);
                byte[] buf = GC.AllocateUninitializedArray<byte>(len);
                int off = 0;
                while (off < len)
                {
                    int n = RandomAccess.Read(h, buf.AsSpan(off), off);
                    if (n == 0) break;
                    off += n;
                }
                if (off == len) return buf;
                byte[] exact = GC.AllocateUninitializedArray<byte>(off);
                Buffer.BlockCopy(buf, 0, exact, 0, off);
                return exact;
            }
        }

        private static void WriteAllBytesFast(string path, ReadOnlySpan<byte> data)
        {
            using (SafeFileHandle h = File.OpenHandle(path, FileMode.Create, FileAccess.Write, FileShare.None, FileOptions.None))
            {
                if (data.Length > 0) RandomAccess.Write(h, data, 0);
            }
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
                            byte[] raw = xs[0].RawBytes();
                            Stream stdout = Console.OpenStandardOutput();
                            stdout.Write(raw, 0, raw.Length);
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
                        return Val.Ok(Val.MakeString(ScalarOps.StrictUtf8.GetString(ReadAllBytesFast(xs[0].S))));
                    case "write_file":
                        WriteAllBytesFast(xs[0].S, ScalarOps.StrictUtf8.GetBytes(xs[1].S));
                        return Val.Ok(Val.Unit);
                    case "read_file_bytes":
                        return Val.Ok(Val.MakeBytes(ReadAllBytesFast(xs[0].S)));
                    case "write_file_bytes":
                        WriteAllBytesFast(xs[0].S, xs[1].RawBytes());
                        return Val.Ok(Val.Unit);
                    case "create_file_excl":
                        using (SafeFileHandle h = File.OpenHandle(xs[0].S, FileMode.CreateNew, FileAccess.Write, FileShare.None, FileOptions.None))
                        {
                            byte[] raw = xs[1].RawBytes();
                            if (raw.Length > 0) RandomAccess.Write(h, raw, 0);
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

    internal readonly struct NetCompletion
    {
        public readonly int FiberId;
        public readonly int Gen;
        public readonly Val Result;
        public NetCompletion(int fid, int gen, Val res) { FiberId = fid; Gen = gen; Result = res; }
    }

    internal sealed class NetManager : IDisposable
    {
        private readonly ConcurrentDictionary<long, Socket> _sockets = new ConcurrentDictionary<long, Socket>();
        private long _nextHandle = 0;
        public readonly ConcurrentQueue<NetCompletion> Completions = new ConcurrentQueue<NetCompletion>();
        public readonly ManualResetEventSlim Signal = new ManualResetEventSlim(false);
        public int Waiting;

        // Socket APIs require the token at submission. The scheduler submits
        // one operation at a time and transfers this source only on suspension.
        public CancellationTokenSource ReadyCts = new CancellationTokenSource();

        public long AddSocket(Socket s)
        {
            long h = Interlocked.Increment(ref _nextHandle);
            _sockets[h] = s;
            return h;
        }

        public bool TryGetSocket(long h, out Socket s) { return _sockets.TryGetValue(h, out s); }

        public bool RemoveSocket(long h, out Socket s) { return _sockets.TryRemove(h, out s); }

        public void Post(int fid, int gen, Val res)
        {
            Completions.Enqueue(new NetCompletion(fid, gen, res));
            Thread.MemoryBarrier();
            if (Volatile.Read(ref Waiting) != 0) Signal.Set();
        }

        public static IPAddress ResolveIp(string host)
        {
            if (string.IsNullOrEmpty(host) || host == "localhost") return IPAddress.Loopback;
            IPAddress ip;
            if (IPAddress.TryParse(host, out ip)) return ip;
            IPAddress[] addrs = Dns.GetHostAddresses(host);
            for (int i = 0; i < addrs.Length; i++)
                if (addrs[i].AddressFamily == AddressFamily.InterNetwork) return addrs[i];
            if (addrs.Length > 0) return addrs[0];
            throw new SocketException((int)SocketError.HostNotFound);
        }

        public Val ExecSync(string op, Val[] xs)
        {
            long h = xs[0].I;
            if (op == "net_close")
            {
                Socket s;
                if (!RemoveSocket(h, out s)) return Val.Err(Val.MakeString("invalid handle"));
                try { s.Dispose(); } catch { }
                return Val.Ok(Val.Unit);
            }
            Socket sock;
            if (!TryGetSocket(h, out sock)) return Val.Err(Val.MakeString("invalid handle"));
            try
            {
                if (op == "net_shutdown_write")
                {
                    sock.Shutdown(SocketShutdown.Send);
                    return Val.Ok(Val.Unit);
                }
                if (op == "net_local_addr")
                {
                    IPEndPoint ep = (IPEndPoint)sock.LocalEndPoint;
                    return Val.Ok(Val.MakeTuple2(Val.MakeString(ep.Address.ToString()), Val.MakeInt(ep.Port)));
                }
                if (op == "net_peer_addr")
                {
                    IPEndPoint ep = (IPEndPoint)sock.RemoteEndPoint;
                    return Val.Ok(Val.MakeTuple2(Val.MakeString(ep.Address.ToString()), Val.MakeInt(ep.Port)));
                }
                if (op == "net_tcp_set_nodelay")
                {
                    sock.NoDelay = xs[1].B;
                    return Val.Ok(Val.Unit);
                }
                return Val.Err(Val.MakeString("unsupported"));
            }
            catch (Exception ex)
            {
                return Val.Err(Val.MakeString(ex.Message));
            }
        }

        public void Dispose()
        {
            foreach (KeyValuePair<long, Socket> kv in _sockets)
            {
                try { kv.Value.Dispose(); } catch { }
            }
            _sockets.Clear();
            ReadyCts.Dispose();
            Signal.Dispose();
        }
    }


    public sealed partial class Rt
    {
        private void DrainNetCompletions()
        {
            if (_net == null) return;
            NetCompletion c;
            while (_net.Completions.TryDequeue(out c))
            {
                Fiber tf;
                if (_sched.TryGetFiber(c.FiberId, out tf) && tf.Status == FiberStatus.WaitingIo && tf.Generation == c.Gen)
                {
                    _sched.PendingIo--;
                    _sched.WakeReader(c.FiberId, c.Result);
                }
            }
        }

        private static Val ReadResult(byte[] buf, int n, bool pooled)
        {
            if (n == 0) return Val.Ok(Val.EmptyBytesVal);
            if (!pooled && n == buf.Length) return Val.Ok(Val.MakeBytes(buf));
            byte[] exact = GC.AllocateUninitializedArray<byte>(n);
            Buffer.BlockCopy(buf, 0, exact, 0, n);
            return Val.Ok(Val.MakeBytes(exact));
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void ParkForIoWithCts(CancellationTokenSource cts, out int fid, out int gen)
        {
            fid = _sched.Current;
            Fiber cur = _sched.Fibers[fid];
            cur.IoCts = cts;
            _sched.PendingIo++;
            cur.Generation++;
            gen = cur.Generation;
            _sched.Suspend(FiberStatus.WaitingIo);
            _ctrl = CtrlKind.Parked;
        }

        private static string UnwrapTaskErr(AggregateException ae)
        {
            if (ae == null) return "io error";
            Exception inner = ae.InnerException ?? ae;
            return inner.Message;
        }

        private int ExecAsyncIo(Frame f, string aux, Val[] xs)
        {
            Failure cancel = _sched.TakeCancel();
            if (cancel != null) return PauseErr(cancel);
            if (_net == null) _net = new NetManager();
            if (aux == "sleep_ms")
            {
                long ms = xs[0].I;
                if (ms < 0L) return SetVal(f, Val.Err(Val.MakeString("negative sleep duration")));
                if (ms == 0L)
                {
                    _sched.Fibers[_sched.Current].WokenVal = Val.Ok(Val.Unit);
                    _sched.Suspend(FiberStatus.Woken);
                    _ctrl = CtrlKind.Parked;
                    return 1;
                }
                CancellationTokenSource cts = _sched.Fibers[_sched.Current].RentCts();
                CancellationToken ct = cts.Token;
                int fid, gen;
                ParkForIoWithCts(cts, out fid, out gen);
                int delayMs = ms > (long)int.MaxValue ? int.MaxValue : (int)ms;
                NetManager nm = _net;
                TaskAwaiter daw = Task.Delay(delayMs, ct).GetAwaiter();
                daw.UnsafeOnCompleted(() =>
                {
                    try { daw.GetResult(); }
                    catch (OperationCanceledException) { return; }
                    catch { return; }
                    if (!ct.IsCancellationRequested) nm.Post(fid, gen, Val.Ok(Val.Unit));
                });
                return 1;
            }
            if (aux == "tcp_listen")
            {
                string host = xs[0].S;
                long port = xs[1].I;
                if (port < 0L || port > 65535L) return SetVal(f, Val.Err(Val.MakeString("invalid port")));
                try
                {
                    IPAddress ip = NetManager.ResolveIp(host);
                    Socket s = new Socket(ip.AddressFamily, SocketType.Stream, ProtocolType.Tcp);
                    if (port > 0L) s.SetSocketOption(SocketOptionLevel.Socket, SocketOptionName.ReuseAddress, true);
                    s.Bind(new IPEndPoint(ip, (int)port));
                    s.Listen(512);
                    long h = _net.AddSocket(s);
                    return SetVal(f, Val.Ok(Val.MakeInt(h)));
                }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
            }
            if (aux == "tcp_accept")
            {
                Socket ls;
                if (!_net.TryGetSocket(xs[0].I, out ls)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<Socket> vt;
                try { vt = ls.AcceptAsync(ct); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    Socket client = vt.Result;
                    long ch = _net.AddSocket(client);
                    IPEndPoint rep = (IPEndPoint)client.RemoteEndPoint;
                    return SetVal(f, Val.Ok(Val.MakeTuple3(Val.MakeInt(ch), Val.MakeString(rep.Address.ToString()), Val.MakeInt(rep.Port))));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<Socket> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    Socket client;
                    try { client = aw.GetResult(); }
                    catch (Exception ex)
                    {
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested)
                    {
                        if (client != null) { try { client.Dispose(); } catch { } }
                        return;
                    }
                    long ch = nm.AddSocket(client);
                    IPEndPoint rep = (IPEndPoint)client.RemoteEndPoint;
                    nm.Post(fid, gen, Val.Ok(Val.MakeTuple3(Val.MakeInt(ch), Val.MakeString(rep.Address.ToString()), Val.MakeInt(rep.Port))));
                });
                return 1;
            }
            if (aux == "tcp_connect")
            {
                string host = xs[0].S;
                long port = xs[1].I;
                if (port < 0L || port > 65535L) return SetVal(f, Val.Err(Val.MakeString("invalid port")));
                IPAddress ip;
                try { ip = NetManager.ResolveIp(host); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                Socket s = new Socket(ip.AddressFamily, SocketType.Stream, ProtocolType.Tcp);
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask vt;
                try { vt = s.ConnectAsync(new IPEndPoint(ip, (int)port), ct); }
                catch (Exception ex) { try { s.Dispose(); } catch { } return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    long ch = _net.AddSocket(s);
                    return SetVal(f, Val.Ok(Val.MakeInt(ch)));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { s.Dispose(); } catch { }
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    try { aw.GetResult(); }
                    catch (Exception ex)
                    {
                        try { s.Dispose(); } catch { }
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested) { try { s.Dispose(); } catch { } return; }
                    long ch = nm.AddSocket(s);
                    nm.Post(fid, gen, Val.Ok(Val.MakeInt(ch)));
                });
                return 1;
            }
            if (aux == "tcp_read")
            {
                Socket sock;
                if (!_net.TryGetSocket(xs[0].I, out sock)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                long maxB = xs[1].I;
                if (maxB < 0L) return SetVal(f, Val.Err(Val.MakeString("negative read length")));
                if (maxB == 0L) return SetVal(f, Val.Ok(Val.EmptyBytesVal));
                int cap = maxB > 1048576L ? 1048576 : (int)maxB;
                bool usePool = cap >= 256;
                byte[] buf = usePool ? ArrayPool<byte>.Shared.Rent(cap) : GC.AllocateUninitializedArray<byte>(cap);
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<int> vt;
                try { vt = sock.ReceiveAsync(new Memory<byte>(buf, 0, cap), SocketFlags.None, ct); }
                catch (Exception ex) { if (usePool) ArrayPool<byte>.Shared.Return(buf); return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompleted)
                {
                    try
                    {
                        int n;
                        try { n = vt.GetAwaiter().GetResult(); }
                        catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                        return SetVal(f, ReadResult(buf, n, usePool));
                    }
                    finally
                    {
                        if (usePool) ArrayPool<byte>.Shared.Return(buf);
                    }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<int> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    try
                    {
                        int n;
                        try { n = aw.GetResult(); }
                        catch (Exception ex)
                        {
                            if (ct.IsCancellationRequested) return;
                            nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                            return;
                        }
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, ReadResult(buf, n, usePool));
                    }
                    finally
                    {
                        if (usePool) ArrayPool<byte>.Shared.Return(buf);
                    }
                });
                return 1;
            }
            if (aux == "tcp_write")
            {
                Socket sock;
                if (!_net.TryGetSocket(xs[0].I, out sock)) return SetVal(f, Val.Err(Val.MakeString("invalid handle")));
                byte[] raw = xs[1].RawBytes();
                if (raw.Length == 0) return SetVal(f, Val.Ok(Val.MakeInt(0)));
                CancellationTokenSource cts = _net.ReadyCts;
                CancellationToken ct = cts.Token;
                ValueTask<int> vt;
                try { vt = sock.SendAsync(new ReadOnlyMemory<byte>(raw), SocketFlags.None, ct); }
                catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                if (vt.IsCompletedSuccessfully)
                {
                    return SetVal(f, Val.Ok(Val.MakeInt(vt.Result)));
                }
                if (vt.IsFaulted || vt.IsCanceled)
                {
                    try { vt.GetAwaiter().GetResult(); }
                    catch (Exception ex) { return SetVal(f, Val.Err(Val.MakeString(ex.Message))); }
                }
                int fid, gen;
                _net.ReadyCts = _sched.Fibers[_sched.Current].RentCts();
                ParkForIoWithCts(cts, out fid, out gen);
                NetManager nm = _net;
                ValueTaskAwaiter<int> aw = vt.GetAwaiter();
                aw.UnsafeOnCompleted(() =>
                {
                    int n;
                    try { n = aw.GetResult(); }
                    catch (Exception ex)
                    {
                        if (ct.IsCancellationRequested) return;
                        nm.Post(fid, gen, Val.Err(Val.MakeString(ex.Message)));
                        return;
                    }
                    if (ct.IsCancellationRequested) return;
                    nm.Post(fid, gen, Val.Ok(Val.MakeInt(n)));
                });
                return 1;
            }
            return SetVal(f, Val.Err(Val.MakeString("unsupported")));
        }
    }
}
