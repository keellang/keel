// Keel CLR Managed Runtime Shim - Core Rt Engine, ExecOp, Step & Entrypoint (ABI v1)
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
    public sealed partial class Rt
    {
        private readonly List<string> _sources = new List<string>();
        private string[] _sourcesArr = Array.Empty<string>();
        private readonly List<Span> _spans = new List<Span>();
        private readonly Dictionary<string, SchemaInfo> _schemas = new Dictionary<string, SchemaInfo>();
        private readonly List<SchemaInfo> _schemaList = new List<SchemaInfo>();
        private SchemaInfo[] _schemaArr;
        private readonly Dictionary<string, string> _consts = new Dictionary<string, string>();
        private readonly List<string> _constOrder = new List<string>();
        private readonly Dictionary<string, int> _constIdByName = new Dictionary<string, int>();
        private Val[] _constSlots;
        private readonly Dictionary<string, FuncInfo> _funcs = new Dictionary<string, FuncInfo>();
        private readonly List<FuncInfo> _funcList = new List<FuncInfo>();
        private FuncInfo[] _funcArr;
        private SchemaInfo _curSchema;
        private FuncInfo _curFunc;
        private string _entryName = "main";
        private bool _cliMode;
        private int _cliRetKind = -1;

        private int[] _argsBuf = new int[32];
        private int _argsLen;
        private readonly Val[] _arg1 = new Val[1];
        private readonly Val[] _arg2 = new Val[2];
        private readonly Val[] _arg3 = new Val[3];
        private readonly Val[] _arg4 = new Val[4];
        private readonly Val[] _lockArg1 = new Val[1];
        private readonly Val[] _lockArg2 = new Val[2];
        private readonly List<string> _strs = new List<string>();
        private int[] _edgeDstBuf = new int[32];
        private int[] _edgeSrcBuf = new int[32];
        private Val[] _edgeValsBuf = new Val[32];
        private int _edgeLen;

        private readonly Dictionary<string, Val> _constCache = new Dictionary<string, Val>();
        private readonly HashSet<string> _constActive = new HashSet<string>();
        private readonly List<string> _traceLog = new List<string>();
        private Scheduler _sched = new Scheduler(Span.None);
        private NetManager _net;
        private SafeWaitHandle _sleepTimer;
        private readonly Stack<Frame> _framePool = new Stack<Frame>(64);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private Frame RentFrame(FuncInfo code, int depth, Continuation after, Span at)
        {
            if (_framePool.Count > 0)
            {
                Frame rf = _framePool.Pop();
                rf.Reset(code, depth, after, at);
                return rf;
            }
            return new Frame(code, depth, after, at);
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private void ReturnFrame(Frame f)
        {
            if (_framePool.Count < 64)
            {
                int clearLen = Math.Min(f.Slots.Length, f.Code.MaxSlot + 1);
                Array.Clear(f.Slots, 0, clearLen);
                if (f.Guards != null && f.Guards.Count > 0) f.Guards.Clear();
                f.Code = null;
                _framePool.Push(f);
            }
        }

        public Rt() { }

        private Rt(Rt parent)
        {
            _sources = parent._sources;
            _sourcesArr = parent._sourcesArr;
            _spans = parent._spans;
            _schemas = parent._schemas;
            _schemaArr = parent._schemaArr;
            _consts = parent._consts;
            _constOrder = parent._constOrder;
            _constIdByName = parent._constIdByName;
            _constSlots = parent._constSlots;
            _constCache = parent._constCache;
            _funcs = parent._funcs;
            _funcArr = parent._funcArr;
            _handlerSlots = parent._handlerSlots;
            _entryName = parent._entryName;
            _bounded = false;
            _maxDepth = parent._maxDepth;
        }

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
            _schemaList.Add(_curSchema);
        }

        public void AddField(string name, int isMut)
        {
            _curSchema.Fields.Add(name);
            _curSchema.MutFlags.Add(isMut != 0);
        }

        public void AddEnumTag(string tag, int tid)
        {
            if (_curSchema.EnumTags == null)
                _curSchema.EnumTags = new Dictionary<string, int>(StringComparer.Ordinal);
            _curSchema.EnumTags[tag] = tid;
        }

        private int LookupTagId(string owner, string tag)
        {
            if (owner == "Option") return tag == "None" ? 1 : (tag == "Some" ? 2 : 0);
            if (owner == "Result") return tag == "Ok" ? 1 : (tag == "Err" ? 2 : 0);
            SchemaInfo sc;
            if (_schemas.TryGetValue(owner, out sc) && sc.EnumTags != null)
            {
                int tid;
                if (sc.EnumTags.TryGetValue(tag, out tid)) return tid;
            }
            return 0;
        }

        public void AddConst(string name, string initFn)
        {
            _consts[name] = initFn;
            _constIdByName[name] = _constOrder.Count;
            _constOrder.Add(name);
        }

        public void BeginFunc(string name, int paramCount, int entryBlock, int maxSlot, StepFn step)
        {
            _curFunc = new FuncInfo { Name = name, ParamCount = paramCount, EntryBlock = entryBlock, MaxSlot = maxSlot, Step = step };
            _funcs[name] = _curFunc;
            _funcList.Add(_curFunc);
        }

        public void BindFast(FastFn fast) { _curFunc.Fast = fast; }
        public void BindFast0_V(Fast0_VFn fn) { _curFunc.Fast0_V = fn; }
        public void BindFastV_V(FastV_VFn fn) { _curFunc.FastV_V = fn; }
        public void BindFastII_I(FastII_IFn fn) { _curFunc.FastII_I = fn; }
        public void BindMapI64(MapI64Fn map) { _curFunc.MapI64 = map; }
        public void BindMapF64(MapF64Fn map) { _curFunc.MapF64 = map; }
        public void AddFuncParamSlot(int slot) { _curFunc.EntryParamSlots.Add(slot); }
        public void AddFuncEffect(string eff) { _curFunc.Effects.Add(eff); }

        public void SetEntry(string name, int cliMode, int cliRetKind)
        {
            _entryName = name;
            _cliMode = cliMode != 0;
            _cliRetKind = cliRetKind;
            _sourcesArr = _sources.ToArray();
            for (int i = 0; i < _schemaList.Count; i++)
                _schemaList[i].FieldNames = _schemaList[i].Fields.ToArray();
            _schemaArr = _schemaList.ToArray();
            _funcArr = _funcList.ToArray();
            _constSlots = new Val[_constOrder.Count];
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

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void ClearArgs() { _argsLen = 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushArg(int slot)
        {
            int n = _argsLen;
            if (n == _argsBuf.Length) Array.Resize(ref _argsBuf, n * 2);
            _argsBuf[n] = slot;
            _argsLen = n + 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void ClearStrs() { _strs.Clear(); }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void PushStr(string s) { _strs.Add(s); }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void BeginEdge() { _edgeLen = 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void AddEdgePair(int dst, int src)
        {
            int n = _edgeLen;
            if (n == _edgeDstBuf.Length)
            {
                int next = n * 2;
                Array.Resize(ref _edgeDstBuf, next);
                Array.Resize(ref _edgeSrcBuf, next);
                Array.Resize(ref _edgeValsBuf, next);
            }
            _edgeDstBuf[n] = dst;
            _edgeSrcBuf[n] = src;
            _edgeLen = n + 1;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void CommitEdge(Frame f, int targetBlock)
        {
            int n = _edgeLen;
            Val[] vals = _edgeValsBuf;
            for (int i = 0; i < n; i++) vals[i] = f.GetSlot(_edgeSrcBuf[i]);
            for (int i = 0; i < n; i++) f.SetSlot(_edgeDstBuf[i], vals[i]);
            f.Block = targetBlock;
            f.Pc = 0;
        }

        public void CommitTailSelf(Frame f, int entryBlock)
        {
            int n = _edgeLen;
            Val[] vals = _edgeValsBuf;
            for (int i = 0; i < n; i++) vals[i] = f.GetSlot(_edgeSrcBuf[i]);
            Array.Clear(f.Slots, 0, f.Slots.Length);
            for (int i = 0; i < n; i++) f.SetSlot(_edgeDstBuf[i], vals[i]);
            f.Block = entryBlock;
            f.Pc = 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int Truth(Frame f, int slot) { return f.GetSlot(slot).B ? 1 : 0; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public string TagOf(Frame f, int slot) { return f.GetSlot(slot).S; }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int Tick(Frame f)
        {
            if (_bounded)
            {
                if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
                _fuel--;
            }
            return 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public int BeginInstr(Frame f, int nextPc, int dst, int srcId, int start, int stop, int line, int col)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            string[] srcs = _sourcesArr;
            string src = (uint)srcId < (uint)srcs.Length ? srcs[srcId] : "";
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
            Val[] caps = cb.ClosureCaps();
            Val[] all = new Val[caps.Length + xs.Length];
            Array.Copy(caps, 0, all, 0, caps.Length);
            Array.Copy(xs, 0, all, caps.Length, xs.Length);
            return PauseInvoke(cb.S, all, at, depth, after);
        }

        private int SetVal(Frame f, Val v) { f.SetSlot(f.Dst, v); return 0; }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private Val[] ReadArgsScratch(Frame f)
        {
            int n = _argsLen;
            if (n == 0) return Val.EmptyVals;
            Val[] xs = n == 1 ? _arg1 : (n == 2 ? _arg2 : (n == 3 ? _arg3 : (n == 4 ? _arg4 : new Val[n])));
            int[] buf = _argsBuf;
            for (int i = 0; i < n; i++) xs[i] = f.GetSlot(buf[i]);
            return xs;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static Val[] CloneIfScratch(Val[] xs)
        {
            if (xs.Length == 0) return Val.EmptyVals;
            Val[] cp = new Val[xs.Length];
            Array.Copy(xs, 0, cp, 0, xs.Length);
            return cp;
        }

        [MethodImpl(MethodImplOptions.AggressiveOptimization)]
        public int ExecOp(Frame f, string op, string aux, int auxInt)
        {
            Val[] xs = ReadArgsScratch(f);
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
                    {
                        Val a = xs[0], b = xs[1];
                        if (a.Kind == ValKind.Int && b.Kind == ValKind.Int)
                        {
                            long x = a.I, y = b.I;
                            if (aux.Length == 1)
                            {
                                char c = aux[0];
                                if (c == '+')
                                {
                                    long r = unchecked(x + y);
                                    if (((x ^ r) & (y ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                                if (c == '-')
                                {
                                    long r = unchecked(x - y);
                                    if (((x ^ y) & (x ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                                if (c == '^') return SetVal(f, Val.MakeInt(x ^ y));
                                if (c == '&') return SetVal(f, Val.MakeInt(x & y));
                                if (c == '|') return SetVal(f, Val.MakeInt(x | y));
                                if (c == '<') return SetVal(f, Val.MakeBool(x < y));
                                if (c == '>') return SetVal(f, Val.MakeBool(x > y));
                                if (c == '*')
                                {
                                    long r;
                                    if (!ScalarOps.CheckedMul(x, y, out r)) return PauseErr(Failure.Simple(at, "integer overflow"));
                                    return SetVal(f, Val.MakeInt(r));
                                }
                            }
                            else if (aux == "==") return SetVal(f, Val.MakeBool(x == y));
                            else if (aux == "!=") return SetVal(f, Val.MakeBool(x != y));
                            else if (aux == "<=") return SetVal(f, Val.MakeBool(x <= y));
                            else if (aux == ">=") return SetVal(f, Val.MakeBool(x >= y));
                        }
                        if (aux == "==" || aux == "!=")
                        {
                            bool eq = KeyOps.Compare(this, f.Depth, at, false, a, b, out err);
                            if (err != null) return PauseErr(err);
                            return SetVal(f, Val.MakeBool(aux == "==" ? eq : !eq));
                        }
                        Val rb = ScalarOps.Binary(at, aux, a, b, out err);
                        return err != null ? PauseErr(err) : SetVal(f, rb);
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
                    if (aux.StartsWith("net_", StringComparison.Ordinal))
                    {
                        if (_net == null) _net = new NetManager();
                        return SetVal(f, _net.ExecSync(aux, xs));
                    }
                    return SetVal(f, HostOps.Exec(aux, xs));
                case "async_io_op":
                    if (_bounded) return Reject(at, "async IO operation net." + aux + " is not allowed in constant evaluation");
                    return ExecAsyncIo(f, aux, xs);
                case "tuple_make": return SetVal(f, Val.MakeTuple(xs.Length >= 4 ? CloneIfScratch(xs) : xs));
                case "tuple_get": return SetVal(f, xs[0].PayloadVal(auxInt));
                case "construct":
                    {
                        SchemaInfo sc = _schemas[aux];
                        string[] names = sc.FieldNames ?? sc.Fields.ToArray();
                        Val[] owned = CloneIfScratch(xs);
                        return SetVal(f, sc.Kind == 1 ? Val.MakeClass(aux, names, owned) : Val.MakeRecord(aux, names, owned));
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
                        string[] snames = src.RecordNames();
                        Val[] next = (Val[])src.RecordVals().Clone();
                        for (int i = 0; i < _strs.Count; i++)
                        {
                            string fname = _strs[i];
                            for (int j = 0; j < snames.Length; j++)
                                if (snames[j] == fname) { next[j] = xs[i + 1]; break; }
                        }
                        return SetVal(f, Val.MakeRecord(src.S, snames, next));
                    }
                case "variant":
                    return SetVal(f, Val.MakeVariantTag(_strs[0], _strs[1], LookupTagId(_strs[0], _strs[1]), xs.Length >= 4 ? CloneIfScratch(xs) : xs));
                case "tag_is":
                    return SetVal(f, Val.MakeBool(object.ReferenceEquals(xs[0].S, aux) || string.Equals(xs[0].S, aux, StringComparison.Ordinal)));
                case "payload":
                    return SetVal(f, xs[0].PayloadVal(auxInt));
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
                        Val r = ColOps.Member(this, f.Depth, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_new":
                    return SetVal(f, ColOps.CreateBuilder(aux, xs));
                case "builder_op":
                    {
                        Val r = ColOps.Member(this, f.Depth, at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "builder_freeze":
                    return SetVal(f, ColOps.Freeze(xs[0]));
                case "slice_borrow":
                    {
                        byte[] view = ColOps.AsView(xs[0]);
                        byte[] sl = ColOps.SliceBytes(at, view, xs[1].I, xs[1].RangeHi(), xs[1].B, out err);
                        return err != null ? PauseErr(err) : SetVal(f, Val.MakeSlice(sl));
                    }
                case "slice_op":
                    if (aux == "write_int" || aux == "write_bytes")
                    {
                        Box<long> hs = (Box<long>)xs[0].Obj;
                        hs.Value = aux == "write_int" ? KeyOps.WriteInt(hs.Value, xs[1].I) : KeyOps.WriteView(hs.Value, xs[1].RawBytes());
                        return SetVal(f, Val.Unit);
                    }
                    {
                        Val r = ColOps.StringOp(at, aux, xs, out err);
                        return err != null ? PauseErr(err) : SetVal(f, r);
                    }
                case "cell_new": return SetVal(f, Val.MakeCell(xs[0]));
                case "cell_get": return SetVal(f, ((Box<Val>)xs[0].Obj).Value);
                case "cell_set": ((Box<Val>)xs[0].Obj).Value = xs[1]; return SetVal(f, Val.Unit);
                case "closure_make": return SetVal(f, Val.MakeClosure(aux, CloneIfScratch(xs)));
                case "call_direct":
                    if (!_bounded && _maxDepth > 260 && f.Depth + 1 < 256)
                    {
                        FuncInfo cfi;
                        if (_funcs.TryGetValue(aux, out cfi) && cfi.Fast != null)
                        {
                            try { return SetVal(f, cfi.Fast(this, f.Depth + 1, xs)); }
                            catch (GuestPanicException gp) { return PauseErr(gp.Failure); }
                        }
                    }
                    return PauseInvoke(aux, CloneIfScratch(xs), at, f.Depth + 1, Continuation.Store);
                case "call_indirect":
                    {
                        Val[] rest = new Val[xs.Length - 1];
                        Array.Copy(xs, 1, rest, 0, rest.Length);
                        return PauseClosure(xs[0], rest, at, f.Depth + 1, Continuation.Store);
                    }
                case "evidence_make": return SetVal(f, Val.MakeEvidence(aux, CloneIfScratch(xs)));
                case "call_witness":
                    {
                        Val ev = xs[0];
                        string target = ev.S + "." + aux;
                        if (_funcs.ContainsKey(target))
                        {
                            Val[] deps = ev.EvidenceDeps();
                            Val[] callArgs = new Val[deps.Length + xs.Length - 1];
                            Array.Copy(deps, 0, callArgs, 0, deps.Length);
                            Array.Copy(xs, 1, callArgs, deps.Length, xs.Length - 1);
                            return PauseInvoke(target, callArgs, at, f.Depth + 1, Continuation.Store);
                        }
                        if (aux == "show") return SetVal(f, Val.MakeString(ScalarOps.ShowScalar(xs[1])));
                        if (aux == "eq")
                        {
                            bool eq = KeyOps.Compare(this, f.Depth, at, true, xs[1], xs[2], out err);
                            return err != null ? PauseErr(err) : SetVal(f, Val.MakeBool(eq));
                        }
                        if (aux == "hash")
                        {
                            Box<long> hs = (Box<long>)xs[2].Obj;
                            long nh = KeyOps.Hash(this, f.Depth, at, hs.Value, xs[1], out err);
                            if (err != null) return PauseErr(err);
                            hs.Value = nh;
                            return SetVal(f, Val.Unit);
                        }
                        throw new InvalidOperationException("unknown witness method: " + target);
                    }
                case "defer_push":
                    if (f.Guards == null) f.Guards = new List<GuardEntry>(4);
                    f.Guards.Add(new GuardEntry(xs[0]));
                    return SetVal(f, Val.Unit);
                case "defer_run":
                    {
                        GuardEntry g = f.Guards[f.Guards.Count - 1];
                        f.Guards.RemoveAt(f.Guards.Count - 1);
                        return PauseClosure(g.Cleanup, Val.EmptyVals, at, f.Depth, Continuation.Discard);
                    }
                case "recover_enter":
                    if (f.Guards == null) f.Guards = new List<GuardEntry>(4);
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
                    return SetVal(f, Val.MakeBool(RefEqBool(xs[0], xs[1])));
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
                            long oa = old.I, ob = xs[1].I;
                            long r = unchecked(oa + ob);
                            if (((oa ^ r) & (ob ^ r)) < 0L) return PauseErr(Failure.Simple(at, "integer overflow"));
                            cell.Value = Val.MakeInt(r);
                            return SetVal(f, old);
                        }
                        throw new InvalidOperationException("invalid atomic op: " + aux);
                    }
                case "mutex_op":
                    if (aux == "new") return SetVal(f, Val.MakeMutex(xs[0]));
                    if (aux == "get") return SetVal(f, ((MutexObj)xs[0].Obj).Contents);
                    if (aux == "set") { ((MutexObj)xs[0].Obj).Contents = xs[1]; return SetVal(f, Val.Unit); }
                    if (aux == "with_lock") return ExecMutexWithLock(f, xs[0], xs[1], at);
                    throw new InvalidOperationException("invalid mutex op: " + aux);
                case "channel_op":
                    if (aux == "new") return SetVal(f, Val.MakeChannel(new ChannelObj()));
                    {
                        ChannelObj ch = (ChannelObj)xs[0].Obj;
                        if (aux == "send")
                        {
                            if (ch.Closed) return PauseErr(Failure.Simple(at, "send on closed channel"));
                            Val msg = xs[1];
                            IntRing readers = ch.Readers;
                            if (readers != null && readers.Count > 0)
                                _sched.WakeReader(readers.Dequeue(), msg.Kind == ValKind.Int ? Val.SomeI64(msg.I) : Val.Some(msg));
                            else
                                ch.SendBuffered(msg);
                            return SetVal(f, Val.Unit);
                        }
                        if (aux == "recv")
                        {
                            Val recv = ch.TryRecv();
                            if (recv != null) return SetVal(f, recv);
                            if (ch.Closed) return SetVal(f, Val.NoneVal);
                            ch.EnqueueReader(_sched.Current);
                            _sched.Fibers[_sched.Current].RecvCh = ch;
                            _sched.Suspend(FiberStatus.Receiving);
                            _ctrl = CtrlKind.Parked;
                            return 1;
                        }
                        if (aux == "close")
                        {
                            ch.Closed = true;
                            IntRing readers = ch.Readers;
                            if (readers != null)
                            {
                                while (readers.Count > 0) _sched.WakeReader(readers.Dequeue(), Val.NoneVal);
                            }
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
                            _sched.Fibers[t.Id].EnqueueWaiter(_sched.Current);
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
                        Val[] callArgs = fi.ParamCount == cb.ClosureCaps().Length ? Val.EmptyVals : new Val[] { scope };
                        return PauseClosure(cb, callArgs, at, f.Depth + 1, Continuation.ScopeExit);
                    }
                case "async_pool":
                    {
                        if (xs[0].I <= 0L) return PauseErr(Failure.Simple(at, "async.pool requires threads >= 1"));
                        Val scope = _sched.EnterScope(at);
                        Val cb = xs[1];
                        FuncInfo fi = _funcs[cb.S];
                        Val[] callArgs = fi.ParamCount == cb.ClosureCaps().Length ? Val.EmptyVals : new Val[] { scope };
                        return PauseClosure(cb, callArgs, at, f.Depth + 1, Continuation.ScopeExit);
                    }
                case "par_map":
                    return ExecParMap(f, xs[0], xs[1], at);
                case "par_reduce":
                    return ExecParReduce(f, xs[0], xs[1], at);
                default:
                    throw new InvalidOperationException("unknown op: " + op);
            }
        }

        // ---- Wave 2 & Wave 3 unboxed CIL fast-path helpers (strict C# 5) ----
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowOverflow(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "integer overflow"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowDivZero(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "division by zero"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowShift(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "shift count out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowFloatToInt(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "float to int out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        internal static void ThrowOobPub(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowOob(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "index out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowSliceOob(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "slice range out of bounds"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowByteRange(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "byte out of range"));
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static void ThrowStackOverflow(Rt rt, int spanId)
        {
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "stack overflow"));
        }

        public static int CanRunFast(Rt rt, Frame f, int entryBlock)
        {
            return (!rt._bounded && rt._maxDepth > 260 && f.Block == entryBlock && f.Pc == 0 && (f.Guards == null || f.Guards.Count == 0) && f.Depth < 256) ? 1 : 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int CanCallFast(Rt rt, Frame f)
        {
            return (!rt._bounded && rt._maxDepth > 260 && f.Depth + 1 < 256) ? 1 : 0;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static int FrameDepth(Frame f) { return f.Depth; }
        [MethodImpl((MethodImplOptions)256)]
        public static Val FrameSlot(Frame f, int slot) { return f.Slots[slot]; }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static void FrameSetSlot(Frame f, int slot, Val v) { f.Slots[slot] = v; }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepBoundedSlow(Frame f, int nextPc, int dst, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            if (_fuel == 0) return Reject(f.At, "constant evaluation step budget exceeded");
            _fuel--;
            return 0;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitUnit(Rt rt, Frame f, int dst, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitBool(Rt rt, Frame f, int dst, int b, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = b != 0 ? Val.True : Val.False;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitInt(Rt rt, Frame f, int dst, long n, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.MakeInt(n);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepLitStr(Rt rt, Frame f, int dst, string s, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = StringVal(s);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepCellGet(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = ((Box<Val>)f.Slots[a0].Obj).Value;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepCellSet(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ((Box<Val>)f.Slots[a0].Obj).Value = f.Slots[a1];
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTagIs(Rt rt, Frame f, int dst, int a0, string tag, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            string s = f.Slots[a0].S;
            f.Slots[dst] = (object.ReferenceEquals(s, tag) || string.Equals(s, tag, StringComparison.Ordinal)) ? Val.True : Val.False;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepPayload(Rt rt, Frame f, int dst, int a0, int idx, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = f.Slots[a0].PayloadVal(idx);
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTuple2(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            f.Slots[dst] = Val.MakeTuple2(f.Slots[a0], f.Slots[a1]);
            return 0;
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepErrAt(Frame f, int nextPc, int dst, int spanId, string msg)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            return PauseErr(Failure.Simple(f.At, msg));
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepBinI64(Rt rt, Frame f, int dst, int a0, int a1, int opCode, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            long x = f.Slots[a0].I;
            long y = f.Slots[a1].I;
            switch (opCode)
            {
                case 0:
                    {
                        long r = unchecked(x + y);
                        if (((x ^ r) & (y ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 1:
                    {
                        long r = unchecked(x - y);
                        if (((x ^ y) & (x ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 2:
                    {
                        long r;
                        if (!ScalarOps.CheckedMul(x, y, out r)) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
                        f.Slots[dst] = Val.MakeInt(r);
                        return 0;
                    }
                case 3: f.Slots[dst] = Val.MakeInt(x ^ y); return 0;
                case 4: f.Slots[dst] = Val.MakeInt(x & y); return 0;
                case 5: f.Slots[dst] = Val.MakeInt(x | y); return 0;
                case 6: f.Slots[dst] = x < y ? Val.True : Val.False; return 0;
                case 7: f.Slots[dst] = x <= y ? Val.True : Val.False; return 0;
                case 8: f.Slots[dst] = x > y ? Val.True : Val.False; return 0;
                case 9: f.Slots[dst] = x >= y ? Val.True : Val.False; return 0;
                case 10: f.Slots[dst] = x == y ? Val.True : Val.False; return 0;
                default: f.Slots[dst] = x != y ? Val.True : Val.False; return 0;
            }
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepAtomicFetchAdd(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            Box<Val> cell = (Box<Val>)f.Slots[a0].Obj;
            Val old = cell.Value;
            long oa = old.I, ob = f.Slots[a1].I;
            long r = unchecked(oa + ob);
            if (((oa ^ r) & (ob ^ r)) < 0L) return rt.StepErrAt(f, nextPc, dst, spanId, "integer overflow");
            cell.Value = Val.MakeInt(r);
            f.Slots[dst] = old;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepChanSend(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ChannelObj ch = (ChannelObj)f.Slots[a0].Obj;
            if (ch.Closed) return rt.StepErrAt(f, nextPc, dst, spanId, "send on closed channel");
            Val msg = f.Slots[a1];
            IntRing readers = ch.Readers;
            if (readers != null && readers.Count > 0)
                rt._sched.WakeReader(readers.Dequeue(), msg.Kind == ValKind.Int ? Val.SomeI64(msg.I) : Val.Some(msg));
            else if (ch.Messages == null && msg.Kind == ValKind.Int)
                ch.EnqueueLong(msg.I);
            else
                ch.SendBuffered(msg);
            f.Slots[dst] = Val.Unit;
            return 0;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepChanRecv(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            ChannelObj ch = (ChannelObj)f.Slots[a0].Obj;
            if (ch.LongCount > 0) { f.Slots[dst] = Val.SomeI64(ch.DequeueLong()); return 0; }
            if (ch.Messages != null && ch.Messages.Count > 0) { f.Slots[dst] = Val.Some(ch.Messages.Dequeue()); return 0; }
            if (ch.Closed) { f.Slots[dst] = Val.NoneVal; return 0; }
            return rt.StepChanRecvPark(f, dst, ch, nextPc, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepChanRecvPark(Frame f, int dst, ChannelObj ch, int nextPc, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            ch.EnqueueReader(_sched.Current);
            _sched.Fibers[_sched.Current].RecvCh = ch;
            _sched.Suspend(FiberStatus.Receiving);
            _ctrl = CtrlKind.Parked;
            return 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepTaskJoin(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            TaskObj t = (TaskObj)f.Slots[a0].Obj;
            if (t.Done)
            {
                t.Joined = true;
                f.Slots[dst] = t.Ok ? Val.Ok(t.Value) : Val.Err(Val.MakeFailure(t.Error));
                return 0;
            }
            return rt.StepTaskJoinPark(f, dst, t, nextPc, spanId);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private int StepTaskJoinPark(Frame f, int dst, TaskObj t, int nextPc, int spanId)
        {
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = SpanAt(spanId);
            _sched.Fibers[t.Id].EnqueueWaiter(_sched.Current);
            _sched.Fibers[_sched.Current].JoinTarget = t;
            _sched.Suspend(FiberStatus.Joining);
            _ctrl = CtrlKind.Parked;
            return 1;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepMutexWithLock(Rt rt, Frame f, int dst, int a0, int a1, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            MutexObj m = (MutexObj)f.Slots[a0].Obj;
            Val cb = f.Slots[a1];
            if (!m.Poisoned && !m.Locked && !rt._bounded && rt._maxDepth > 260 && f.Depth + 1 < 256)
            {
                FuncInfo mfi = ResolveClosureFunc(rt, cb);
                if (mfi.Fast != null)
                {
                    m.Locked = true;
                    Val guard = m.CachedGuard ?? (m.CachedGuard = Val.MakeGuard(m));
                    Val[] caps = cb.ClosureCaps();
                    Val[] callArgs;
                    if (caps.Length == 0) { callArgs = rt._lockArg1; callArgs[0] = guard; }
                    else if (caps.Length == 1) { callArgs = rt._lockArg2; callArgs[0] = caps[0]; callArgs[1] = guard; }
                    else
                    {
                        callArgs = new Val[caps.Length + 1];
                        Array.Copy(caps, 0, callArgs, 0, caps.Length);
                        callArgs[caps.Length] = guard;
                    }
                    try
                    {
                        Val res = mfi.Fast(rt, f.Depth + 1, callArgs);
                        m.Locked = false;
                        f.Slots[dst] = res;
                        return 0;
                    }
                    catch (GuestPanicException gp)
                    {
                        m.Locked = false;
                        m.Poisoned = true;
                        f.Pc = nextPc;
                        f.Dst = dst;
                        return rt.PauseErr(gp.Failure);
                    }
                }
            }
            f.Pc = nextPc;
            f.Dst = dst;
            f.At = rt.SpanAt(spanId);
            return rt.ExecMutexWithLock(f, f.Slots[a0], cb, f.At);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static int StepAsyncAwait(Rt rt, Frame f, int dst, int a0, int nextPc, int spanId)
        {
            if (rt._bounded && rt.StepBoundedSlow(f, nextPc, dst, spanId) != 0) return 1;
            Scheduler s = rt._sched;
            Fiber cur = s.Fibers[s.Current];
            if (cur.Pending == null && s.Ready.Count == 0 && s.PendingIo == 0)
            {
                f.Slots[dst] = f.Slots[a0];
                return 0;
            }
            f.Pc = nextPc;
            f.Dst = dst;
            cur.WokenVal = f.Slots[a0];
            s.Suspend(FiberStatus.Woken);
            rt._ctrl = CtrlKind.Parked;
            return 1;
        }
        public static int FinishVal(Rt rt, Val v)
        {
            rt._ctrl = CtrlKind.ExitOk;
            rt._ctrlVal = v;
            return 0;
        }
        [MethodImpl((MethodImplOptions)256)]
        public static void CheckDepth(Rt rt, int depth, int spanId)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
        }
        public static Val CallSyncBridge(Rt rt, string fnName, Val[] args, int spanId, int depth)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi;
            if (!rt._bounded && rt._maxDepth > 260 && depth < 256 && rt._funcs.TryGetValue(fnName, out fi) && fi.Fast != null)
                return fi.Fast(rt, depth, args);
            return CallSyncBridgeSlow(rt, fnName, args, spanId, depth);
        }
        public static Val CallSyncBridgeIdx(Rt rt, int fid, Val[] args, int spanId, int depth)
        {
            if (depth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = rt._funcArr[fid];
            if (!rt._bounded && rt._maxDepth > 260 && depth < 256 && fi.Fast != null)
                return fi.Fast(rt, depth, args);
            return CallSyncBridgeSlow(rt, fi.Name, args, spanId, depth);
        }
        [MethodImpl(MethodImplOptions.NoInlining)]
        private static Val CallSyncBridgeSlow(Rt rt, string fnName, Val[] args, int spanId, int depth)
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
        private static FuncInfo ResolveClosureFunc(Rt rt, Val cb)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            if (cd.FastInfo != null) return cd.FastInfo;
            FuncInfo fi = rt._funcs[cb.S];
            cd.FastInfo = fi;
            return fi;
        }
        public static Val CallIndirect0(Rt rt, int nextDepth, int spanId, Val cb)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] all = cb.ClosureCaps();
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallIndirect1(Rt rt, int nextDepth, int spanId, Val cb, Val a0)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = new Val[] { a0 };
            else
            {
                all = new Val[caps.Length + 1];
                Array.Copy(caps, 0, all, 0, caps.Length);
                all[caps.Length] = a0;
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long CallIndirect1I64_I64(Rt rt, int nextDepth, int spanId, Val cb, long a0)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            FuncInfo fi = cd.FastInfo ?? ResolveClosureFunc(rt, cb);
            Val[] caps = cd.Caps;
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256)
            {
                if (caps.Length == 0 && fi.MapI64 != null) return fi.MapI64(rt, nextDepth, a0);
                if (caps.Length == 1 && caps[0].Kind == ValKind.Int && fi.FastII_I != null)
                    return fi.FastII_I(rt, nextDepth, caps[0].I, a0);
            }
            return CallIndirect1(rt, nextDepth, spanId, cb, Val.MakeInt(a0)).I;
        }
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public static long CallIndirect2I64_I64(Rt rt, int nextDepth, int spanId, Val cb, long a0, long a1)
        {
            ClosureData cd = (ClosureData)cb.Obj;
            FuncInfo fi = cd.FastInfo ?? ResolveClosureFunc(rt, cb);
            if (cd.Caps.Length == 0 && !rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.FastII_I != null)
                return fi.FastII_I(rt, nextDepth, a0, a1);
            return CallIndirect2(rt, nextDepth, spanId, cb, Val.MakeInt(a0), Val.MakeInt(a1)).I;
        }
        public static Val CallIndirect2(Rt rt, int nextDepth, int spanId, Val cb, Val a0, Val a1)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = new Val[] { a0, a1 };
            else
            {
                all = new Val[caps.Length + 2];
                Array.Copy(caps, 0, all, 0, caps.Length);
                all[caps.Length] = a0;
                all[caps.Length + 1] = a1;
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallIndirectSync(Rt rt, int nextDepth, int spanId, Val cb, Val[] rest)
        {
            if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
            FuncInfo fi = ResolveClosureFunc(rt, cb);
            Val[] caps = cb.ClosureCaps();
            Val[] all;
            if (caps.Length == 0) all = rest;
            else if (rest.Length == 0) all = caps;
            else
            {
                all = new Val[caps.Length + rest.Length];
                Array.Copy(caps, 0, all, 0, caps.Length);
                Array.Copy(rest, 0, all, caps.Length, rest.Length);
            }
            if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                return fi.Fast(rt, nextDepth, all);
            return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
        }
        public static Val CallWitnessSync(Rt rt, int nextDepth, int spanId, string mname, Val ev, Val[] rest)
        {
            string target = ev.S + "." + mname;
            FuncInfo fi;
            if (rt._funcs.TryGetValue(target, out fi))
            {
                if (nextDepth > rt._maxDepth) ThrowStackOverflow(rt, spanId);
                Val[] deps = ev.EvidenceDeps();
                Val[] all;
                if (deps.Length == 0) all = rest;
                else
                {
                    all = new Val[deps.Length + rest.Length];
                    Array.Copy(deps, 0, all, 0, deps.Length);
                    Array.Copy(rest, 0, all, deps.Length, rest.Length);
                }
                if (!rt._bounded && rt._maxDepth > 260 && nextDepth < 256 && fi.Fast != null)
                    return fi.Fast(rt, nextDepth, all);
                return CallSyncBridgeSlow(rt, fi.Name, all, spanId, nextDepth);
            }
            if (mname == "show") return Val.MakeString(ScalarOps.ShowScalar(rest[0]));
            Failure err;
            if (mname == "eq")
            {
                bool eq = KeyOps.Compare(rt, nextDepth - 1, rt.SpanAt(spanId), true, rest[0], rest[1], out err);
                if (err != null) throw new GuestPanicException(err);
                return Val.MakeBool(eq);
            }
            if (mname == "hash")
            {
                Box<long> hs = (Box<long>)rest[1].Obj;
                long nh = KeyOps.Hash(rt, nextDepth - 1, rt.SpanAt(spanId), hs.Value, rest[0], out err);
                if (err != null) throw new GuestPanicException(err);
                hs.Value = nh;
                return Val.Unit;
            }
            throw new InvalidOperationException("unknown witness method: " + target);
        }
        [MethodImpl((MethodImplOptions)256)]
        public static Val ConstGetIdx(Rt rt, int cid)
        {
            return rt._constSlots[cid];
        }
        public static Val ConstGetSync(Rt rt, string name, int spanId)
        {
            Val cached;
            if (rt._constCache.TryGetValue(name, out cached)) return cached;
            throw new GuestPanicException(Failure.Simple(rt.SpanAt(spanId), "missing constant " + name));
        }

        internal Val ApplyPure(int callerDepth, Span callerAt, string fnName, Val[] args, out Failure err)
        {
            err = null;
            int nextDepth = callerDepth + 1;
            FuncInfo fi;
            if (!_bounded && _maxDepth > 260 && nextDepth < 256 && _funcs.TryGetValue(fnName, out fi) && fi.Fast != null)
            {
                try { return fi.Fast(this, nextDepth, args); }
                catch (GuestPanicException gp) { err = gp.Failure; return null; }
            }
            Stack<Frame> stack = new Stack<Frame>();
            CtrlKind savedCtrl = _ctrl; Val savedVal = _ctrlVal; Failure savedErr = _ctrlErr;
            string savedFn = _ctrlFn; Val[] savedArgs = _ctrlArgs; Span savedAt = _ctrlAt;
            int savedDepth = _ctrlDepth; Continuation savedAfter = _ctrlAfter;
            _ctrl = CtrlKind.Invoke;
            _ctrlFn = fnName;
            _ctrlArgs = args;
            _ctrlAt = callerAt;
            _ctrlDepth = nextDepth;
            _ctrlAfter = Continuation.Store;
            bool ok; Val v;
            bool done = Drive(stack, out ok, out v, out err);
            _ctrl = savedCtrl; _ctrlVal = savedVal; _ctrlErr = savedErr;
            _ctrlFn = savedFn; _ctrlArgs = savedArgs; _ctrlAt = savedAt;
            _ctrlDepth = savedDepth; _ctrlAfter = savedAfter;
            if (!done) throw new InvalidOperationException("suspended pure callback");
            return ok ? v : null;
        }

        private Failure EvalConsts()
        {
            for (int i = 0; i < _constOrder.Count; i++)
            {
                string name = _constOrder[i];
                Val existing;
                if (_constCache.TryGetValue(name, out existing))
                {
                    if (_constSlots != null) _constSlots[i] = existing;
                    continue;
                }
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
                if (_constSlots != null) _constSlots[i] = v;
            }
            return null;
        }

        [MethodImpl(MethodImplOptions.AggressiveOptimization)]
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
                    if (_sched.PendingIo > 0) DrainNetCompletions();
                    if (_sched.Ready.Count == 0 && _sched.PendingIo > 0)
                    {
                        while (_sched.Ready.Count == 0 && _sched.PendingIo > 0)
                        {
                            long remTicks;
                            bool hasTimer = _sched.TryNextTimerWaitTicks(out remTicks);
                            if (hasTimer && remTicks <= 0L)
                            {
                                _sched.DrainTimers();
                                continue;
                            }
                            if (_net != null)
                            {
                                _net.Signal.Reset();
                                Volatile.Write(ref _net.Waiting, 1);
                                Thread.MemoryBarrier();
                                DrainNetCompletions();
                                if (_sched.Ready.Count == 0 && _sched.PendingIo > 0)
                                {
                                    hasTimer = _sched.TryNextTimerWaitTicks(out remTicks);
                                    if (hasTimer)
                                    {
                                        if (remTicks > 0L)
                                            _net.WaitSignalOrTimer(remTicks);
                                    }
                                    else
                                    {
                                        _net.Signal.Wait();
                                    }
                                    DrainNetCompletions();
                                }
                                Volatile.Write(ref _net.Waiting, 0);
                            }
                            else if (hasTimer)
                            {
                                NetManager.SleepTimerTicks(remTicks, ref _sleepTimer);
                                _sched.DrainTimers();
                            }
                            else
                            {
                                break;
                            }
                        }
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
                    if (!_sched.TryGetFiber(item.Id, out next) || item.Gen != next.Generation) continue;
                    if (next.Status == FiberStatus.Finished) continue;
                    FiberStatus st = next.Status;
                    _sched.Current = item.Id;
                    next.Status = FiberStatus.Running;
                    curStack = next.Stack;
                    if (st == FiberStatus.Fresh)
                    {
                        _ctrl = CtrlKind.Invoke; _ctrlFn = next.FreshCb.S; _ctrlArgs = next.FreshCb.ClosureCaps(); _ctrlAt = next.FreshAt; _ctrlDepth = 1; _ctrlAfter = Continuation.Store;
                        break;
                    }
                    if (st == FiberStatus.Woken)
                    {
                        if (curStack.Count > 0)
                        {
                            Frame top = curStack.Peek();
                            top.Slots[top.Dst] = next.WokenVal;
                            _ctrl = CtrlKind.None;
                        }
                        else
                        {
                            _ctrl = CtrlKind.AcceptOk; _ctrlVal = next.WokenVal;
                        }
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
            bool ok;
            try
            {
                ok = rt.Execute(args ?? new string[0], out resVal, out resErr, out fatalMsg);
            }
            finally
            {
                if (rt._net != null) { rt._net.Dispose(); rt._net = null; }
                if (rt._sleepTimer != null) { rt._sleepTimer.Dispose(); rt._sleepTimer = null; }
            }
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
                    if (resVal.S == "Ok") return 0;
                    Console.Error.WriteLine(resVal.PayloadVal(0).S);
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
