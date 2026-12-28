(* Same-source FV-4 differential oracle driver (zero external OCaml deps).
   Reads IR JSON produced by `keel --dump-ir-json --kmi <path>`, projects it
   via `ValidatorProjection` into the Rocq-extracted `Ir_validate_oracle.KeelIrAst`
   AST (preserving full 64-bit signed Int64 and 64-bit IEEE-754 Float64 bits in
   arbitrary-precision `Z`), runs `Ir_validate_oracle.validate_program`, and
   checks 100% agreement with `keel --kmi-validate-bytes` plus exact
   `fn_slot_count == llvm_emit_compute_slot_count` parity on every valid function. *)

module O = Ir_validate_oracle
module A = O.KeelIrAst

let cl s = List.init (String.length s) (String.get s)
let str cs =
  let b = Buffer.create (List.length cs) in
  List.iter (Buffer.add_char b) cs;
  Buffer.contents b

(* ---- Lossless 64-bit Z conversions (zero 63-bit OCaml int truncation) ---- *)

let rec pos_of_uint64 (u : int64) : O.positive =
  if u = 1L then O.XH
  else
    let hi = Int64.shift_right_logical u 1 in
    if Int64.logand u 1L = 1L then O.XI (pos_of_uint64 hi)
    else O.XO (pos_of_uint64 hi)

let z_of_int64 (n : int64) : O.z =
  if n = 0L then O.Z0
  else if n > 0L then O.Zpos (pos_of_uint64 n)
  else O.Zneg (pos_of_uint64 (Int64.neg n))

let z_of_uint64 (u : int64) : O.z =
  if u = 0L then O.Z0 else O.Zpos (pos_of_uint64 u)

let rec uint64_of_pos : O.positive -> int64 = function
  | O.XH -> 1L
  | O.XO p -> Int64.shift_left (uint64_of_pos p) 1
  | O.XI p -> Int64.logor (Int64.shift_left (uint64_of_pos p) 1) 1L

let int64_of_z : O.z -> int64 = function
  | O.Z0 -> 0L
  | O.Zpos p -> uint64_of_pos p
  | O.Zneg p -> Int64.neg (uint64_of_pos p)

let uint64_of_z : O.z -> int64 = function
  | O.Z0 -> 0L
  | O.Zpos p -> uint64_of_pos p
  | O.Zneg _ -> failwith "unexpected negative Z for unsigned 64-bit float bits"

let hex_nibble c =
  if c >= '0' && c <= '9' then Char.code c - Char.code '0'
  else if c >= 'a' && c <= 'f' then Char.code c - Char.code 'a' + 10
  else if c >= 'A' && c <= 'F' then Char.code c - Char.code 'A' + 10
  else failwith (Printf.sprintf "invalid hex char: %C" c)

let uint64_of_hex16 (s : string) : int64 =
  if String.length s <> 16 then
    failwith (Printf.sprintf "expected 16-hex-digit float bits, got %S" s);
  let acc = ref 0L in
  for i = 0 to 15 do
    acc := Int64.logor (Int64.shift_left !acc 4) (Int64.of_int (hex_nibble s.[i]))
  done;
  !acc

(* ---- Minimal RFC 8259 JSON parser (stdlib-only) ---- *)

module Json = struct
  type t =
    | Null
    | Bool of bool
    | Int of int
    | Str of string
    | Arr of t list
    | Obj of (string * t) list

  type parser = { s : string; len : int; mutable pos : int }

  let skip_ws p =
    while p.pos < p.len &&
      (match p.s.[p.pos] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false)
    do
      p.pos <- p.pos + 1
    done

  let expect p ch =
    skip_ws p;
    if p.pos >= p.len || p.s.[p.pos] <> ch then
      failwith (Printf.sprintf "JSON: expected %C at pos %d" ch p.pos);
    p.pos <- p.pos + 1

  let parse_hex4 p =
    if p.pos + 4 > p.len then failwith "JSON: truncated \\uXXXX";
    let v =
      (hex_nibble p.s.[p.pos] lsl 12)
      lor (hex_nibble p.s.[p.pos + 1] lsl 8)
      lor (hex_nibble p.s.[p.pos + 2] lsl 4)
      lor hex_nibble p.s.[p.pos + 3]
    in
    p.pos <- p.pos + 4;
    v

  let add_utf8 buf cp =
    if cp < 0x80 then Buffer.add_char buf (Char.chr cp)
    else if cp < 0x800 then (
      Buffer.add_char buf (Char.chr (0xC0 lor (cp lsr 6)));
      Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F))))
    else if cp < 0x10000 then (
      Buffer.add_char buf (Char.chr (0xE0 lor (cp lsr 12)));
      Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
      Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F))))
    else (
      Buffer.add_char buf (Char.chr (0xF0 lor (cp lsr 18)));
      Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 12) land 0x3F)));
      Buffer.add_char buf (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
      Buffer.add_char buf (Char.chr (0x80 lor (cp land 0x3F))))

  let parse_string p =
    expect p '"';
    let buf = Buffer.create 32 in
    let rec loop () =
      if p.pos >= p.len then failwith "JSON: unterminated string";
      let c = p.s.[p.pos] in
      p.pos <- p.pos + 1;
      if c = '"' then Buffer.contents buf
      else if c = '\\' then (
        if p.pos >= p.len then failwith "JSON: unterminated escape";
        let e = p.s.[p.pos] in
        p.pos <- p.pos + 1;
        (match e with
         | '"' -> Buffer.add_char buf '"'
         | '\\' -> Buffer.add_char buf '\\'
         | '/' -> Buffer.add_char buf '/'
         | 'b' -> Buffer.add_char buf '\b'
         | 'f' -> Buffer.add_char buf '\012'
         | 'n' -> Buffer.add_char buf '\n'
         | 'r' -> Buffer.add_char buf '\r'
         | 't' -> Buffer.add_char buf '\t'
         | 'u' ->
             let u1 = parse_hex4 p in
             if u1 >= 0xD800 && u1 <= 0xDBFF then (
               if p.pos + 2 <= p.len && p.s.[p.pos] = '\\' && p.s.[p.pos + 1] = 'u' then (
                 p.pos <- p.pos + 2;
                 let u2 = parse_hex4 p in
                 let cp = 0x10000 + ((u1 - 0xD800) lsl 10) + (u2 - 0xDC00) in
                 add_utf8 buf cp)
               else failwith "JSON: unpaired high surrogate")
             else add_utf8 buf u1
         | _ -> failwith (Printf.sprintf "JSON: invalid escape \\%C" e));
        loop ())
      else (
        Buffer.add_char buf c;
        loop ())
    in
    loop ()

  let parse_int p =
    let start = p.pos in
    if p.pos < p.len && p.s.[p.pos] = '-' then p.pos <- p.pos + 1;
    while p.pos < p.len && p.s.[p.pos] >= '0' && p.s.[p.pos] <= '9' do
      p.pos <- p.pos + 1
    done;
    int_of_string (String.sub p.s start (p.pos - start))

  let rec parse_value p =
    skip_ws p;
    if p.pos >= p.len then failwith "JSON: unexpected EOF";
    match p.s.[p.pos] with
    | '"' -> Str (parse_string p)
    | '[' ->
        p.pos <- p.pos + 1;
        skip_ws p;
        if p.pos < p.len && p.s.[p.pos] = ']' then (
          p.pos <- p.pos + 1;
          Arr [])
        else
          let rec elems acc =
            let v = parse_value p in
            skip_ws p;
            if p.pos < p.len && p.s.[p.pos] = ',' then (
              p.pos <- p.pos + 1;
              elems (v :: acc))
            else (
              expect p ']';
              Arr (List.rev (v :: acc)))
          in
          elems []
    | '{' ->
        p.pos <- p.pos + 1;
        skip_ws p;
        if p.pos < p.len && p.s.[p.pos] = '}' then (
          p.pos <- p.pos + 1;
          Obj [])
        else
          let rec fields acc =
            let k = parse_string p in
            expect p ':';
            let v = parse_value p in
            skip_ws p;
            if p.pos < p.len && p.s.[p.pos] = ',' then (
              p.pos <- p.pos + 1;
              fields ((k, v) :: acc))
            else (
              expect p '}';
              Obj (List.rev ((k, v) :: acc)))
          in
          fields []
    | 't' ->
        if p.pos + 4 <= p.len && String.sub p.s p.pos 4 = "true" then (
          p.pos <- p.pos + 4;
          Bool true)
        else failwith "JSON: bad true"
    | 'f' ->
        if p.pos + 5 <= p.len && String.sub p.s p.pos 5 = "false" then (
          p.pos <- p.pos + 5;
          Bool false)
        else failwith "JSON: bad false"
    | 'n' ->
        if p.pos + 4 <= p.len && String.sub p.s p.pos 4 = "null" then (
          p.pos <- p.pos + 4;
          Null)
        else failwith "JSON: bad null"
    | '-' | '0' .. '9' -> Int (parse_int p)
    | c -> failwith (Printf.sprintf "JSON: unexpected char %C at %d" c p.pos)

  let parse s =
    let p = { s; len = String.length s; pos = 0 } in
    let v = parse_value p in
    skip_ws p;
    if p.pos <> p.len then failwith "JSON: trailing characters";
    v
end

(* ---- ValidatorProjection: lossless IR JSON -> FV-4 KeelIrAst ---- *)

module ValidatorProjection = struct
  open Json

  let as_str = function Str s -> s | _ -> failwith "expected JSON string"
  let as_bool = function Bool b -> b | _ -> failwith "expected JSON bool"
  let as_int = function Int n -> n | _ -> failwith "expected JSON int"
  let as_arr = function Arr xs -> xs | _ -> failwith "expected JSON array"
  let as_obj = function Obj fs -> fs | _ -> failwith "expected JSON object"

  let field obj key =
    match List.assoc_opt key (as_obj obj) with
    | Some v -> v
    | None -> failwith ("missing JSON field: " ^ key)

  let variant j = (as_str (field j "tag"), as_arr (field j "fields"))

  let rec project_ty j : A.ir_ty =
    match variant j with
    | "TUnit", [] -> A.TUnit
    | "TBool", [] -> A.TBool
    | "TInt", [] -> A.TInt
    | "TFloat", [] -> A.TFloat
    | "TRune", [] -> A.TRune
    | "TString", [] -> A.TString
    | "TBytes", [] -> A.TBytes
    | "TRange", [] -> A.TRange
    | "TFailure", [] -> A.TFailure
    | "TNever", [] -> A.TNever
    | "TU8x16", [] -> A.TU8x16
    | "TI32x4", [] -> A.TI32x4
    | "TI64x2", [] -> A.TI64x2
    | "TF64x2", [] -> A.TF64x2
    | "TVar", [ n ] -> A.TVar (cl (as_str n))
    | "TOption", [ x ] -> A.TOption (project_ty x)
    | "TResult", [ a; b ] -> A.TResult (project_ty a, project_ty b)
    | "TTuple", [ xs ] -> A.TTuple (List.map project_ty (as_arr xs))
    | "TList", [ x ] -> A.TList (project_ty x)
    | "TSet", [ x ] -> A.TSet (project_ty x)
    | "TMap", [ k; v ] -> A.TMap (project_ty k, project_ty v)
    | "TMutList", [ x ] -> A.TMutList (project_ty x)
    | "TMutSet", [ x ] -> A.TMutSet (project_ty x)
    | "TMutMap", [ k; v ] -> A.TMutMap (project_ty k, project_ty v)
    | "TAtomic", [ x ] -> A.TAtomic (project_ty x)
    | "TMutex", [ x ] -> A.TMutex (project_ty x)
    | "TChannel", [ x ] -> A.TChannel (project_ty x)
    | "TTask", [ x ] -> A.TTask (project_ty x)
    | "TNominal", [ n; ts ] -> A.TNominal (cl (as_str n), List.map project_ty (as_arr ts))
    | "TFn", [ s; ps; r; es ] ->
        A.TFn (as_bool s, List.map project_ty (as_arr ps), project_ty r,
               List.map (fun e -> cl (as_str e)) (as_arr es))
    | "TScopedMut", [ x ] -> A.TScopedMut (project_ty x)
    | "TScopedView", [ n; ts ] -> A.TScopedView (cl (as_str n), List.map project_ty (as_arr ts))
    | "TScopedFn", [ ps; r; es ] ->
        A.TScopedFn (List.map project_ty (as_arr ps), project_ty r,
                     List.map (fun e -> cl (as_str e)) (as_arr es))
    | "TCell", [ x ] -> A.TCell (project_ty x)
    | "TEvidence", [ n ] -> A.TEvidence (cl (as_str n))
    | tag, _ -> failwith ("unknown IrTy tag: " ^ tag)

  let project_lit j : A.ir_literal =
    match variant j with
    | "LUnit", [] -> A.LUnit
    | "LBool", [ b ] -> A.LBool (as_bool b)
    | "LInt", [ s ] ->
        let n64 = Int64.of_string (as_str s) in
        let z = z_of_int64 n64 in
        if int64_of_z z <> n64 then failwith ("LInt 64-bit Z truncation on " ^ as_str s);
        A.LInt z
    | "LFloat", [ s ] ->
        let bits = uint64_of_hex16 (as_str s) in
        let z = z_of_uint64 bits in
        if uint64_of_z z <> bits then failwith ("LFloat 64-bit Z truncation on " ^ as_str s);
        A.LFloat z
    | "LRune", [ cp ] -> A.LRune (as_int cp)
    | "LString", [ s ] -> A.LString (cl (as_str s))
    | "LBytes", [ hex ] ->
        let h = as_str hex in
        if String.length h mod 2 <> 0 then failwith "odd hex length in LBytes";
        A.LBytes (String.length h / 2)
    | tag, _ -> failwith ("unknown Literal tag: " ^ tag)

  let project_field j : A.ir_field =
    { A.fld_name = cl (as_str (field j "field"));
      fld_mut = as_bool (field j "mutable_field");
      fld_ty = project_ty (field j "field_ty") }

  let rec project_schema j : A.ir_schema =
    match variant j with
    | "Record", [ fs ] -> A.SRecord (List.map project_field (as_arr fs))
    | "Class", [ fs ] -> A.SClass (List.map project_field (as_arr fs))
    | "Enum", [ cs ] ->
        A.SEnum
          (List.map
             (fun c ->
               match as_arr c with
               | [ tag; fs ] -> (cl (as_str tag), List.map project_field (as_arr fs))
               | _ -> failwith "bad Enum case")
             (as_arr cs))
    | "Poly", [ ps; body ] ->
        A.SPoly (List.map (fun s -> cl (as_str s)) (as_arr ps), project_schema body)
    | tag, _ -> failwith ("unknown Schema tag: " ^ tag)

  let project_op j : A.ir_opcode =
    match variant j with
    | "Lit", [ l ] -> A.OpLiteral (project_lit l)
    | "ConstGet", [ s ] -> A.OpConstGet (cl (as_str s))
    | "Unary", [ s ] -> A.OpUnary (cl (as_str s))
    | "Binary", [ s ] -> A.OpBinary (cl (as_str s))
    | "IoOp", [ s ] -> A.OpIo (cl (as_str s))
    | "AsyncIoOp", [ s ] -> A.OpAsyncIo (cl (as_str s))
    | "IntOp", [ s ] -> A.OpInt (cl (as_str s))
    | "StringOp", [ s ] -> A.OpString (cl (as_str s))
    | "TupleMake", [] -> A.OpTupleMake
    | "TupleGet", [ i ] -> A.OpTupleGet (as_int i)
    | "Construct", [ s ] -> A.OpConstruct (cl (as_str s))
    | "FieldGet", [ s ] -> A.OpFieldGet (cl (as_str s))
    | "FieldSet", [ s ] -> A.OpFieldSet (cl (as_str s))
    | "Copy", [ fs ] -> A.OpCopy (List.map (fun s -> cl (as_str s)) (as_arr fs))
    | "Variant", [ o; t ] -> A.OpVariant (cl (as_str o), cl (as_str t))
    | "TagIs", [ s ] -> A.OpTagIs (cl (as_str s))
    | "Payload", [ i ] -> A.OpPayload (as_int i)
    | "ListMake", [] -> A.OpListMake
    | "Index", [] -> A.OpIndex
    | "CollectionNew", [] -> A.OpCollectionNew
    | "CollectionOp", [ s ] -> A.OpCollectionOp (cl (as_str s))
    | "BuilderNew", [] -> A.OpBuilderNew
    | "BuilderOp", [ s ] -> A.OpBuilderOp (cl (as_str s))
    | "BuilderFreeze", [] -> A.OpBuilderFreeze
    | "SliceBorrow", [] -> A.OpSliceBorrow
    | "SliceOp", [ s ] -> A.OpSliceOp (cl (as_str s))
    | "CellNew", [] -> A.OpCellNew
    | "CellGet", [] -> A.OpCellGet
    | "CellSet", [] -> A.OpCellSet
    | "ClosureMake", [ s ] -> A.OpClosureMake (cl (as_str s))
    | "CallDirect", [ s ] -> A.OpCallDirect (cl (as_str s))
    | "CallIndirect", [] -> A.OpCallIndirect
    | "EvidenceMake", [ s ] -> A.OpEvidenceMake (cl (as_str s))
    | "CallWitness", [ s ] -> A.OpCallWitness (cl (as_str s))
    | "DeferPush", [] -> A.OpDeferPush
    | "DeferRun", [] -> A.OpDeferRun
    | "RecoverEnter", [ l ] -> A.OpRecoverEnter (as_int l)
    | "RecoverExit", [] -> A.OpRecoverExit
    | "Panic", [] -> A.OpPanic
    | "Trace", [] -> A.OpTrace
    | "RefEq", [] -> A.OpRefEq
    | "AtomicOp", [ s ] -> A.OpAtomicOp (cl (as_str s))
    | "MutexOp", [ s ] -> A.OpMutexOp (cl (as_str s))
    | "ChannelOp", [ s ] -> A.OpChannelOp (cl (as_str s))
    | "TaskOp", [ s ] -> A.OpTaskOp (cl (as_str s))
    | "AsyncSpawn", [] -> A.OpAsyncSpawn
    | "AsyncAwait", [] -> A.OpAsyncAwait
    | "AsyncScope", [] -> A.OpAsyncScope
    | "AsyncPool", [] -> A.OpAsyncPool
    | "ParMap", [] -> A.OpParMap
    | "ParReduce", [] -> A.OpParReduce
    | "SimdOp", [ s ] -> A.OpSimd (cl (as_str s))
    | tag, _ -> failwith ("unknown Opcode tag: " ^ tag)

  let project_instr j : A.ir_instr =
    { A.i_dst = as_int (field j "dst");
      i_ty = project_ty (field j "ty");
      i_op = project_op (field j "op");
      i_args = List.map as_int (as_arr (field j "args")) }

  let project_edge j : A.ir_edge =
    (as_int (field j "label"), List.map as_int (as_arr (field j "args")))

  let project_term j : A.ir_term =
    match variant j with
    | "Goto", [ e ] -> A.TGoto (project_edge e)
    | "Branch", [ c; y; n ] -> A.TBranch (as_int c, project_edge y, project_edge n)
    | "SwitchTag", [ v; cs; d ] ->
        A.TSwitchTag
          (as_int v,
           List.map
             (fun c ->
               match as_arr c with
               | [ tag; e ] -> (cl (as_str tag), project_edge e)
               | _ -> failwith "bad SwitchTag case")
             (as_arr cs),
           project_edge d)
    | "Return", [ v ] -> A.TReturn (as_int v)
    | "TailSelf", [ args ] -> A.TTailSelf (List.map as_int (as_arr args))
    | "Unreachable", [] -> A.TUnreachable
    | tag, _ -> failwith ("unknown Terminator tag: " ^ tag)

  let project_block j : A.ir_block =
    let params =
      List.map
        (fun p ->
          match as_arr p with
          | [ id; t ] -> (as_int id, project_ty t)
          | _ -> failwith "bad block param")
        (as_arr (field j "params"))
    in
    { A.b_label = as_int (field j "label");
      b_params = params;
      b_code = List.map project_instr (as_arr (field j "code"));
      b_term = project_term (field j "term") }

  let project_func j : A.ir_func =
    let declared =
      match field j "declared" with
      | Null -> None
      | Arr xs -> Some (List.map (fun s -> cl (as_str s)) xs)
      | _ -> failwith "bad declared field"
    in
    { A.fn_name = cl (as_str (field j "name"));
      fn_eff_params = List.map (fun s -> cl (as_str s)) (as_arr (field j "eff_params"));
      fn_params = List.map project_ty (as_arr (field j "params"));
      fn_ret = project_ty (field j "ret");
      fn_declared = declared;
      fn_effects = List.map (fun s -> cl (as_str s)) (as_arr (field j "effects"));
      fn_entry = as_int (field j "entry");
      fn_blocks = List.map project_block (as_arr (field j "blocks"));
      fn_self_tail = as_bool (field j "self_tail") }

  let project_program j : A.ir_program =
    let schemas =
      List.map
        (fun s ->
          match as_arr s with
          | [ name; sch ] -> (cl (as_str name), project_schema sch)
          | _ -> failwith "bad schema pair")
        (as_arr (field j "schemas"))
    in
    let consts =
      List.map
        (fun c ->
          match as_arr c with
          | [ name; init ] -> (cl (as_str name), cl (as_str init))
          | _ -> failwith "bad const pair")
        (as_arr (field j "consts"))
    in
    let entry_mode =
      match variant (field j "entry_mode") with
      | "EvalMode", [] -> A.EvalMode
      | "CliMode", [] -> A.CliMode
      | tag, _ -> failwith ("unknown entry_mode tag: " ^ tag)
    in
    let cli_ret =
      match field j "cli_ret" with
      | Null -> None
      | r -> (
          match variant r with
          | "CliUnit", [] -> Some A.CliUnit
          | "CliInt", [] -> Some A.CliInt
          | "CliResultUnitString", [] -> Some A.CliResultUnitString
          | tag, _ -> failwith ("unknown cli_ret tag: " ^ tag))
    in
    { A.p_schemas = schemas;
      p_consts = consts;
      p_functions = List.map project_func (as_arr (field j "functions"));
      p_entry_name = cl (as_str (field j "entry_name"));
      p_entry_mode = entry_mode;
      p_cli_ret = cli_ret }
end

(* Mirrors compiler/llvm/llvm_emit.keel compute_slot_count (defs + uses). *)
let llvm_emit_compute_slot_count (f : A.ir_func) : int =
  let count = ref 0 in
  let bump v = if v >= !count then count := v + 1 in
  let bump_all vs = List.iter bump vs in
  List.iter
    (fun (b : A.ir_block) ->
      List.iter (fun (v, _) -> bump v) b.b_params;
      List.iter
        (fun (ins : A.ir_instr) ->
          bump ins.i_dst;
          bump_all ins.i_args)
        b.b_code;
      match b.b_term with
      | A.TGoto (_, args) -> bump_all args
      | A.TBranch (c, (_, y), (_, n)) -> bump c; bump_all y; bump_all n
      | A.TSwitchTag (v, cs, (_, d)) ->
          bump v;
          List.iter (fun (_, (_, a)) -> bump_all a) cs;
          bump_all d
      | A.TReturn v -> bump v
      | A.TTailSelf args -> bump_all args
      | A.TUnreachable -> ())
    f.fn_blocks;
  !count

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let () =
  if Array.length Sys.argv <> 2 then
    failwith "usage: check_fv4_diff <manifest.tsv>";
  let lines =
    String.split_on_char '\n' (read_file Sys.argv.(1))
    |> List.filter (fun l -> String.trim l <> "")
  in
  let total = ref 0 in
  let valid_fns = ref 0 in
  List.iter
    (fun line ->
      match String.split_on_char '\t' (String.trim line) with
      | [ label; expected_s; keel_s; json_path ] ->
          let expected_ok = expected_s = "true" in
          let keel_ok = keel_s = "true" in
          let prog = ValidatorProjection.project_program (Json.parse (read_file json_path)) in
          let fv4_ok, fv4_err =
            match O.validate_program prog with
            | O.Inr () -> (true, "")
            | O.Inl msg -> (false, str msg)
          in
          if keel_ok <> expected_ok then
            failwith
              (Printf.sprintf "[%s] self-hosted keel verdict mismatch: expected=%b got=%b"
                 label expected_ok keel_ok);
          if fv4_ok <> expected_ok then
            failwith
              (Printf.sprintf "[%s] FV-4 oracle verdict mismatch: expected=%b got=%b err=%S"
                 label expected_ok fv4_ok fv4_err);
          if fv4_ok <> keel_ok then
            failwith
              (Printf.sprintf "[%s] FV-4 vs keel divergence: fv4=%b keel=%b" label fv4_ok keel_ok);
          if fv4_ok then
            List.iter
              (fun (f : A.ir_func) ->
                let def_only = A.fn_slot_count f in
                let defs_and_uses = llvm_emit_compute_slot_count f in
                if def_only <> defs_and_uses then
                  failwith
                    (Printf.sprintf "[%s] fn_slot_count mismatch on %s: defs_only=%d defs_and_uses=%d"
                       label (str f.fn_name) def_only defs_and_uses);
                incr valid_fns)
              prog.p_functions;
          incr total
      | _ -> failwith ("malformed manifest line: " ^ line))
    lines;
  Printf.printf
    "[keel-fv] same-source KMI1 FV-4 differential PASSED (%d fixtures agreed 100%%, %d validated functions matched fn_slot_count).\n%!"
    !total !valid_fns
