(* Standalone FV-4 extracted oracle self-test (zero root Dune/lib dependency).
   Compiled inside proofs/_opam against freshly extracted ir_validate_oracle.ml.
   Covers positive slot-count parity and all 14 forged malformed-IR negative
   cases (3a..3n) with exact error-reason assertions. *)

module O = Ir_validate_oracle
module A = O.KeelIrAst

let cl s = List.init (String.length s) (String.get s)
let str cs =
  let b = Buffer.create (List.length cs) in
  List.iter (Buffer.add_char b) cs;
  Buffer.contents b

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

let zi (n : int) : O.z = z_of_int64 (Int64.of_int n)

let contains_sub ~sub s =
  let n = String.length s and m = String.length sub in
  if m = 0 then true
  else if m > n then false
  else
    let rec loop i =
      if i > n - m then false
      else if String.sub s i m = sub then true
      else loop (i + 1)
    in
    loop 0

let passes = ref 0

let expect_ok label prog =
  match O.validate_program prog with
  | O.Inr () -> incr passes
  | O.Inl err -> failwith (Printf.sprintf "FV-4 oracle rejected valid '%s': %s" label (str err))

let expect_err_sub label expected_sub prog =
  match O.validate_program prog with
  | O.Inl err ->
      let msg = str err in
      if contains_sub ~sub:expected_sub msg then incr passes
      else
        failwith
          (Printf.sprintf "FV-4 oracle rejected '%s' for wrong reason: expected '%s', got '%s'"
             label expected_sub msg)
  | O.Inr () -> failwith (Printf.sprintf "FV-4 oracle accepted malformed '%s'" label)

let mk_fn ?(eff_params = []) ?(params = []) ?(ret = A.TInt) ?(declared = None)
    ?(effects = []) ?(entry = 0) ?(self_tail = false) name blocks =
  { A.fn_name = cl name;
    fn_eff_params = List.map cl eff_params;
    fn_params = params;
    fn_ret = ret;
    fn_declared = Option.map (List.map cl) declared;
    fn_effects = List.map cl effects;
    fn_entry = entry;
    fn_blocks = blocks;
    fn_self_tail = self_tail }

let mk_prog ?(schemas = []) ?(consts = []) ?(entry_mode = A.EvalMode) ?(cli_ret = None) fns =
  { A.p_schemas = schemas;
    p_consts = List.map (fun (k, v) -> (cl k, cl v)) consts;
    p_functions = fns;
    p_entry_name = cl "main";
    p_entry_mode = entry_mode;
    p_cli_ret = cli_ret }

let () =
  (* Exact 64-bit signed Int64 and unsigned IEEE-754 Float64 bit preservation (no 63-bit truncation) *)
  List.iter (fun v ->
    if int64_of_z (z_of_int64 v) <> v then
      failwith (Printf.sprintf "Z round-trip truncated Int64 %Ld" v))
    [ Int64.min_int; Int64.add Int64.min_int 1L; -1L; 0L; 1L;
      Int64.sub Int64.max_int 1L; Int64.max_int ];
  List.iter (fun bits ->
    match z_of_uint64 bits with
    | O.Zpos p when uint64_of_pos p = bits -> ()
    | _ -> failwith (Printf.sprintf "Z round-trip truncated uint64 0x%016Lx" bits))
    [ 0x8000000000000000L; 0x7ff8000000000001L; 0xffffffffffffffffL ];
  incr passes;

  (* Valid pure multi-block program + exact fn_slot_count check *)
  let valid_fn =
    mk_fn "main"
      [ { A.b_label = 0; b_params = [];
          b_code =
            [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 20)); i_args = [] };
              { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 22)); i_args = [] };
              { A.i_dst = 2; i_ty = A.TInt; i_op = A.OpBinary (cl "+"); i_args = [ 0; 1 ] } ];
          b_term = A.TGoto (1, [ 2 ]) };
        { A.b_label = 1; b_params = [ (5, A.TInt) ]; b_code = []; b_term = A.TReturn 5 } ]
  in
  expect_ok "valid_pure_multiblock" (mk_prog [ valid_fn ]);
  if A.fn_slot_count valid_fn <> 6 then
    failwith (Printf.sprintf "expected fn_slot_count=6, got %d" (A.fn_slot_count valid_fn));
  incr passes;

  (* 3a. SSA use-before-def *)
  expect_err_sub "ssa_use_before_def" "undefined"
    (mk_prog [ mk_fn "main" [ { A.b_label = 0; b_params = []; b_code = []; b_term = A.TReturn 99 } ] ]);

  (* 3b. Duplicate SSA value definition *)
  expect_err_sub "dup_ssa_def" "duplicate"
    (mk_prog
       [ mk_fn "main"
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 2)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  (* 3c. Block edge arity mismatch *)
  expect_err_sub "edge_arity_mismatch" "arity"
    (mk_prog
       [ mk_fn "main"
           [ { A.b_label = 0; b_params = []; b_code = []; b_term = A.TGoto (1, []) };
             { A.b_label = 1; b_params = [ (0, A.TInt) ]; b_code = []; b_term = A.TReturn 0 } ] ]);

  (* 3d. Law 1: scoped value cannot be returned *)
  expect_err_sub "law1_scoped_return" "Law 1"
    (mk_prog
       [ mk_fn "main"
           ~params:[ A.TScopedMut A.TBytes ] ~ret:(A.TScopedMut A.TBytes)
           [ { A.b_label = 0; b_params = [ (0, A.TScopedMut A.TBytes) ];
               b_code = []; b_term = A.TReturn 0 } ] ]);

  (* 3e. INV-019: pure / {} function executing IO opcode *)
  expect_err_sub "inv019_pure_io" "effect"
    (mk_prog
       [ mk_fn "main" ~effects:[]
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpIo (cl "pid"); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  (* 3f. INV-019: pure / {} function calling effectful function *)
  expect_err_sub "inv019_pure_calls_io" "effect"
    (mk_prog
       [ mk_fn "helper" ~effects:[ "IO" ]
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpIo (cl "pid"); i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~effects:[]
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpCallDirect (cl "helper"); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  (* 3g. Law 3: scoped value used across async suspension (valid types, isolated Law 3) *)
  expect_err_sub "law3_scoped_across_await" "suspension"
    (mk_prog
       [ mk_fn "main"
           ~params:[ A.TScopedMut A.TBytes; A.TInt ] ~ret:A.TInt ~effects:[ "Async" ]
           [ { A.b_label = 0; b_params = [ (0, A.TScopedMut A.TBytes); (1, A.TInt) ];
               b_code =
                 [ { A.i_dst = 2; i_ty = A.TInt; i_op = A.OpAsyncAwait; i_args = [ 1 ] };
                   { A.i_dst = 3; i_ty = A.TBytes; i_op = A.OpBuilderFreeze; i_args = [ 0 ] } ];
               b_term = A.TReturn 2 } ] ]);

  (* 3h. INV-036: expanding polymorphic witness recursion *)
  expect_err_sub "inv036_expanding_witness" "INV-036"
    (mk_prog
       [ mk_fn "KImpl.m"
           ~params:[ A.TEvidence (cl "K"); A.TVar (cl "T"); A.TBool ] ~ret:A.TUnit
           [ { A.b_label = 0;
               b_params = [ (0, A.TEvidence (cl "K")); (1, A.TVar (cl "T")); (2, A.TBool) ];
               b_code = [ { A.i_dst = 3; i_ty = A.TList (A.TVar (cl "T")); i_op = A.OpListMake; i_args = [ 1 ] } ];
               b_term = A.TBranch (2, (1, []), (2, [])) };
             { A.b_label = 1; b_params = [];
               b_code =
                 [ { A.i_dst = 4; i_ty = A.TBool; i_op = A.OpLiteral (A.LBool false); i_args = [] };
                   { A.i_dst = 5; i_ty = A.TUnit; i_op = A.OpCallWitness (cl "m"); i_args = [ 0; 0; 3; 4 ] } ];
               b_term = A.TReturn 5 };
             { A.b_label = 2; b_params = [];
               b_code = [ { A.i_dst = 6; i_ty = A.TUnit; i_op = A.OpLiteral A.LUnit; i_args = [] } ];
               b_term = A.TReturn 6 } ];
         mk_fn "main"
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TEvidence (cl "K"); i_op = A.OpEvidenceMake (cl "KImpl"); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TBool; i_op = A.OpLiteral (A.LBool true); i_args = [] };
                   { A.i_dst = 3; i_ty = A.TUnit; i_op = A.OpCallWitness (cl "m"); i_args = [ 0; 0; 1; 2 ] };
                   { A.i_dst = 4; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 4 } ] ]);

  (* 3i. Strict operand typing: Unary "-" on Bool *)
  expect_err_sub "bad_unary_bool_neg" "unary"
    (mk_prog
       [ mk_fn "main"
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TBool; i_op = A.OpLiteral (A.LBool true); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpUnary (cl "-"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);

  (* 3j. Strict operand typing: Binary "+" on Int + Bool *)
  expect_err_sub "bad_binary_int_bool_add" "binary"
    (mk_prog
       [ mk_fn "main"
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TBool; i_op = A.OpLiteral (A.LBool true); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TInt; i_op = A.OpBinary (cl "+"); i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 2 } ] ]);

  (* 3k. Recursive type well-formedness: Atomic[String] forbidden *)
  expect_err_sub "bad_wf_atomic_string" "invalid function parameter type"
    (mk_prog
       [ mk_fn "main" ~params:[ A.TAtomic A.TString ]
           [ { A.b_label = 0; b_params = [ (0, A.TAtomic A.TString) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 1 } ] ]);

  (* 3l. Polymorphic effect substitution: pure caller invoking effect-poly callee with / IO callback *)
  expect_err_sub "bad_poly_eff_subst_io" "effect"
    (mk_prog
       [ mk_fn "apply_cb" ~eff_params:[ "e" ] ~declared:(Some [ "e" ]) ~effects:[ "e" ]
           ~params:[ A.TFn (false, [], A.TInt, [ cl "e" ]) ]
           [ { A.b_label = 0; b_params = [ (0, A.TFn (false, [], A.TInt, [ cl "e" ])) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpCallIndirect; i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ];
         mk_fn "io_cb" ~effects:[ "IO" ]
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpIo (cl "pid"); i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~effects:[]
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TFn (false, [], A.TInt, [ cl "IO" ]);
                     i_op = A.OpClosureMake (cl "io_cb"); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpCallDirect (cl "apply_cb"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);

  (* 3m. Law 3: scoped capture in active defer across suspension *)
  expect_err_sub "law3_scoped_defer_across_suspension" "cannot suspend"
    (mk_prog
       [ mk_fn "use_slice" ~params:[ A.TScopedView (cl "ByteSlice", []) ] ~ret:A.TUnit
           [ { A.b_label = 0; b_params = [ (0, A.TScopedView (cl "ByteSlice", [])) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TUnit; i_op = A.OpLiteral A.LUnit; i_args = [] } ];
               b_term = A.TReturn 1 } ];
         mk_fn "main" ~declared:(Some [ "Async" ]) ~effects:[ "Async" ]
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TString; i_op = A.OpLiteral (A.LString (cl "a")); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TBytes; i_op = A.OpString (cl "bytes"); i_args = [ 0 ] };
                   { A.i_dst = 10; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TRange; i_op = A.OpBinary (cl ".."); i_args = [ 10; 10 ] };
                   { A.i_dst = 3; i_ty = A.TScopedView (cl "ByteSlice", []); i_op = A.OpSliceBorrow; i_args = [ 1; 2 ] };
                   { A.i_dst = 4; i_ty = A.TScopedFn ([], A.TUnit, []); i_op = A.OpClosureMake (cl "use_slice"); i_args = [ 3 ] };
                   { A.i_dst = 5; i_ty = A.TUnit; i_op = A.OpDeferPush; i_args = [ 4 ] };
                   { A.i_dst = 6; i_ty = A.TChannel A.TInt; i_op = A.OpChannelOp (cl "new"); i_args = [] };
                   { A.i_dst = 7; i_ty = A.TOption A.TInt; i_op = A.OpChannelOp (cl "recv"); i_args = [ 6 ] };
                   { A.i_dst = 8; i_ty = A.TUnit; i_op = A.OpDeferRun; i_args = [] };
                   { A.i_dst = 9; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] } ];
               b_term = A.TReturn 9 } ] ]);

  (* 3n. Witness provenance: Call_witness without Evidence first operand *)
  expect_err_sub "bad_call_witness_no_evidence" "Evidence"
    (mk_prog
       [ mk_fn "main"
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TUnit; i_op = A.OpCallWitness (cl "m"); i_args = [ 0 ] } ];
               b_term = A.TReturn 0 } ] ]);

  (* 3o..3v. D2 aligned opcode negative checks *)
  let pt_schema =
    (cl "Pt", A.SRecord [ { A.fld_name = cl "x"; fld_mut = false; fld_ty = A.TInt } ])
  in
  let box_schema =
    (cl "Box", A.SClass [ { A.fld_name = cl "x"; fld_mut = false; fld_ty = A.TInt } ])
  in
  let color_schema =
    (cl "Color", A.SEnum [ (cl "Red", []); (cl "Rgb", [ { A.fld_name = cl "v"; fld_mut = false; fld_ty = A.TInt } ]) ])
  in
  (* 3o. OpConstruct on enum rejected *)
  expect_err_sub "bad_construct_enum" "enum"
    (mk_prog ~schemas:[ color_schema ]
       [ mk_fn "main" ~ret:(A.TNominal (cl "Color", []))
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TNominal (cl "Color", []); i_op = A.OpConstruct (cl "Color"); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3p. OpFieldGet unknown field rejected *)
  expect_err_sub "bad_field_get_unknown" "unknown field"
    (mk_prog ~schemas:[ pt_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Pt", []) ]
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Pt", [])) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpFieldGet (cl "y"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);
  (* 3q. OpFieldSet immutable class field rejected *)
  expect_err_sub "bad_field_set_immut" "not writable"
    (mk_prog ~schemas:[ box_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Box", []) ] ~effects:[ "Mut" ] ~ret:A.TUnit
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Box", [])) ];
               b_code =
                 [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 5)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TUnit; i_op = A.OpFieldSet (cl "x"); i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 2 } ] ]);
  (* 3r. OpCopy on class rejected *)
  expect_err_sub "bad_copy_class" "record"
    (mk_prog ~schemas:[ box_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Box", []) ] ~ret:(A.TNominal (cl "Box", []))
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Box", [])) ];
               b_code =
                 [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 2)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TNominal (cl "Box", []); i_op = A.OpCopy [ cl "x" ]; i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 2 } ] ]);
  (* 3s. OpVariant unknown tag rejected *)
  expect_err_sub "bad_variant_tag" "unknown variant tag"
    (mk_prog ~schemas:[ color_schema ]
       [ mk_fn "main" ~ret:(A.TNominal (cl "Color", []))
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TNominal (cl "Color", []); i_op = A.OpVariant (cl "Color", cl "Blue"); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3t. OpTagIs unknown tag rejected *)
  expect_err_sub "bad_tag_is_unknown" "tag_is"
    (mk_prog ~schemas:[ color_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Color", []) ] ~ret:A.TBool
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Color", [])) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TBool; i_op = A.OpTagIs (cl "Blue"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);
  (* 3u. OpBuilderNew record missing seed arg rejected *)
  expect_err_sub "bad_builder_new_no_seed" "seed"
    (mk_prog ~schemas:[ pt_schema ]
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TScopedMut (A.TNominal (cl "Pt", [])); i_op = A.OpBuilderNew; i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 1 } ] ]);
  (* 3v. OpBuilderFreeze on non-builder rejected *)
  expect_err_sub "bad_builder_freeze_non_mut" "builder_freeze"
    (mk_prog
       [ mk_fn "main" ~ret:A.TBytes
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TBytes; i_op = A.OpLiteral (A.LBytes 0); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TBytes; i_op = A.OpBuilderFreeze; i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);

  (* Stage v0.9a §2a closure negative checks (3w..3af) *)
  (* 3w. LRune surrogate rejected *)
  expect_err_sub "bad_rune_surrogate" "LRune"
    (mk_prog
       [ mk_fn "main" ~ret:A.TRune
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TRune; i_op = A.OpLiteral (A.LRune 0xD800); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3x. LRune out-of-range (> 0x10FFFF) rejected *)
  expect_err_sub "bad_rune_high" "LRune"
    (mk_prog
       [ mk_fn "main" ~ret:A.TRune
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TRune; i_op = A.OpLiteral (A.LRune 0x110000); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3y. CliMode bad return type rejected *)
  expect_err_sub "bad_cli_ret" "cli_ret"
    (mk_prog ~entry_mode:A.CliMode ~cli_ret:(Some A.CliUnit)
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3z. CliMode invalid parameter rejected *)
  expect_err_sub "bad_cli_param" "CLI entry"
    (mk_prog ~entry_mode:A.CliMode ~cli_ret:(Some A.CliUnit)
       [ mk_fn "main" ~params:[ A.TInt ] ~ret:A.TUnit
           [ { A.b_label = 0; b_params = [ (0, A.TInt) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TUnit; i_op = A.OpLiteral A.LUnit; i_args = [] } ];
               b_term = A.TReturn 1 } ] ]);
  (* 3aa. OpBinary == on non-Data class rejected *)
  expect_err_sub "bad_eq_non_data" "Data"
    (mk_prog ~schemas:[ box_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Box", []); A.TNominal (cl "Box", []) ] ~ret:A.TBool
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Box", [])); (1, A.TNominal (cl "Box", [])) ];
               b_code = [ { A.i_dst = 2; i_ty = A.TBool; i_op = A.OpBinary (cl "=="); i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 2 } ] ]);
  (* 3ab. Schema expanding generic recursion rejected *)
  let bad_rec_schema =
    (cl "Loop",
     A.SPoly ([ cl "T" ],
              A.SRecord [ { A.fld_name = cl "next"; fld_mut = false;
                            fld_ty = A.TOption (A.TNominal (cl "Loop", [ A.TList (A.TVar (cl "T")) ])) } ])) in
  expect_err_sub "bad_expanding_schema" "expanding generic recursion"
    (mk_prog ~schemas:[ bad_rec_schema ]
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3ac. Schema nested TList (TSet Float) invalid key rejected *)
  let bad_key_schema =
    (cl "Wrap",
     A.SRecord [ { A.fld_name = cl "ks"; fld_mut = false; fld_ty = A.TList (A.TSet A.TFloat) } ]) in
  expect_err_sub "bad_nested_schema_key" "key"
    (mk_prog ~schemas:[ bad_key_schema ]
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3ad. Unrefined OpPayload on Color rejected *)
  expect_err_sub "bad_unrefined_payload" "payload"
    (mk_prog ~schemas:[ color_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Color", []) ] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Color", [])) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpPayload 0; i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ] ]);
  (* 3ae. Non-exhaustive TSwitchTag with unreachable default rejected *)
  expect_err_sub "bad_switch_non_exhaustive" "non-exhaustive"
    (mk_prog ~schemas:[ color_schema ]
       [ mk_fn "main" ~params:[ A.TNominal (cl "Color", []) ] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [ (0, A.TNominal (cl "Color", [])) ];
               b_code = [];
               b_term = A.TSwitchTag (0, [ (cl "Red", (1, [])) ], (2, [])) };
             { A.b_label = 1; b_params = [];
               b_code = [ { A.i_dst = 3; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] } ];
               b_term = A.TReturn 3 };
             { A.b_label = 2; b_params = []; b_code = []; b_term = A.TUnreachable } ] ]);
  (* 3af. Forged raw OpIo "file_lock" crossing AsyncAwait rejected *)
  expect_err_sub "bad_raw_file_lock_suspend" "file_lock"
    (mk_prog
       [ mk_fn "main" ~params:[ A.TString; A.TInt ] ~effects:[ "IO"; "Async" ] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [ (0, A.TString); (1, A.TInt) ];
               b_code =
                 [ { A.i_dst = 2; i_ty = A.TResult (A.TInt, A.TString);
                     i_op = A.OpIo (cl "file_lock"); i_args = [ 0 ] };
                   { A.i_dst = 3; i_ty = A.TInt; i_op = A.OpAsyncAwait; i_args = [ 1 ] } ];
               b_term = A.TReturn 3 } ] ]);
  (* 3ag. Forged raw OpIo "file_lock" with dummy unlock closure ignoring lock token rejected *)
  expect_err_sub "bad_dummy_unlock_closure" "file_lock"
    (mk_prog
       [ mk_fn "dummy_unlock" ~params:[ A.TInt ] ~effects:[ "IO" ] ~ret:A.TUnit
           [ { A.b_label = 0; b_params = [ (0, A.TInt) ];
               b_code =
                 [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TResult (A.TUnit, A.TString);
                     i_op = A.OpIo (cl "file_unlock"); i_args = [ 1 ] };
                   { A.i_dst = 3; i_ty = A.TUnit; i_op = A.OpLiteral A.LUnit; i_args = [] } ];
               b_term = A.TReturn 3 } ];
         mk_fn "main" ~params:[ A.TString; A.TInt ] ~effects:[ "IO"; "Async" ] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [ (0, A.TString); (1, A.TInt) ];
               b_code =
                 [ { A.i_dst = 2; i_ty = A.TResult (A.TInt, A.TString);
                     i_op = A.OpIo (cl "file_lock"); i_args = [ 0 ] };
                   { A.i_dst = 3; i_ty = A.TBool; i_op = A.OpTagIs (cl "Ok"); i_args = [ 2 ] } ];
               b_term = A.TBranch (3, (1, []), (2, [])) };
             { A.b_label = 1; b_params = [];
               b_code =
                 [ { A.i_dst = 4; i_ty = A.TInt; i_op = A.OpPayload 0; i_args = [ 2 ] };
                   { A.i_dst = 5; i_ty = A.TScopedFn ([], A.TUnit, [ cl "IO" ]);
                     i_op = A.OpClosureMake (cl "dummy_unlock"); i_args = [ 4 ] };
                   { A.i_dst = 6; i_ty = A.TUnit; i_op = A.OpDeferPush; i_args = [ 5 ] };
                   { A.i_dst = 7; i_ty = A.TInt; i_op = A.OpAsyncAwait; i_args = [ 1 ] };
                   { A.i_dst = 8; i_ty = A.TUnit; i_op = A.OpDeferRun; i_args = [] } ];
               b_term = A.TReturn 7 };
             { A.b_label = 2; b_params = [];
               b_code = [ { A.i_dst = 9; i_ty = A.TInt; i_op = A.OpAsyncAwait; i_args = [ 1 ] } ];
               b_term = A.TReturn 9 } ] ]);
  (* 3ah. Invalid OpInt method rejected *)
  expect_err_sub "bad_int_op" "numeric"
    (mk_prog
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpInt (cl "bogus"); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  (* Wave 6.5 / Wave 7.1 parity checks (3ai..3aq) *)
  (* 3ai. Positive: auto-transient local unaliased TMutList push in pure / {} function *)
  expect_ok "valid_auto_transient_mutlist_push"
    (mk_prog
       [ mk_fn "main" ~effects:[] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TMutList A.TInt; i_op = A.OpCollectionNew; i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 42)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TUnit; i_op = A.OpCollectionOp (cl "push"); i_args = [ 0; 1 ] };
                   { A.i_dst = 3; i_ty = A.TInt; i_op = A.OpFieldGet (cl "len"); i_args = [ 0 ] };
                   { A.i_dst = 4; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] };
                   { A.i_dst = 5; i_ty = A.TInt; i_op = A.OpIndex; i_args = [ 0; 4 ] } ];
               b_term = A.TReturn 5 } ] ]);
  (* 3aj. Positive: OpCellNew with storable subtype fitting TCell inner type *)
  expect_ok "valid_cell_new_subtype_fits"
    (mk_prog
       [ mk_fn "main" ~effects:[] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TOption A.TNever;
                     i_op = A.OpVariant (cl "Option", cl "None"); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TCell (A.TOption A.TInt);
                     i_op = A.OpCellNew; i_args = [ 0 ] };
                   { A.i_dst = 2; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 7)); i_args = [] } ];
               b_term = A.TReturn 2 } ] ]);
  (* 3ak. Negative: escaping TMutList returned from pure / {} function rejected *)
  expect_err_sub "bad_escaping_mutlist_return" "effect"
    (mk_prog
       [ mk_fn "main" ~effects:[] ~ret:(A.TMutList A.TInt)
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TMutList A.TInt; i_op = A.OpCollectionNew; i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TUnit; i_op = A.OpCollectionOp (cl "push"); i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3al. Negative: escaping TMutList passed to direct call in pure / {} function rejected *)
  expect_err_sub "bad_escaping_mutlist_call" "effect"
    (mk_prog
       [ mk_fn "sink" ~params:[ A.TMutList A.TInt ] ~effects:[] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [ (0, A.TMutList A.TInt) ];
               b_code = [ { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpFieldGet (cl "len"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ];
         mk_fn "main" ~effects:[] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TMutList A.TInt; i_op = A.OpCollectionNew; i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TUnit; i_op = A.OpCollectionOp (cl "push"); i_args = [ 0; 1 ] };
                   { A.i_dst = 3; i_ty = A.TInt; i_op = A.OpCallDirect (cl "sink"); i_args = [ 0 ] } ];
               b_term = A.TReturn 3 } ] ]);
  (* 3am. Negative: TMutList with snapshot in pure / {} function rejected *)
  expect_err_sub "bad_escaping_mutlist_snapshot" "effect"
    (mk_prog
       [ mk_fn "main" ~effects:[] ~ret:(A.TList A.TInt)
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TMutList A.TInt; i_op = A.OpCollectionNew; i_args = [] };
                   { A.i_dst = 1; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 1)); i_args = [] };
                   { A.i_dst = 2; i_ty = A.TUnit; i_op = A.OpCollectionOp (cl "push"); i_args = [ 0; 1 ] };
                   { A.i_dst = 3; i_ty = A.TList A.TInt; i_op = A.OpCollectionOp (cl "snapshot"); i_args = [ 0 ] } ];
               b_term = A.TReturn 3 } ] ]);
  (* 3an. Negative: OpIndex on [TMutList(_); TRange] rejected *)
  expect_err_sub "bad_index_mutlist_range" "index"
    (mk_prog
       [ mk_fn "main" ~params:[ A.TMutList A.TInt; A.TRange ] ~ret:(A.TMutList A.TInt)
           [ { A.b_label = 0; b_params = [ (0, A.TMutList A.TInt); (1, A.TRange) ];
               b_code = [ { A.i_dst = 2; i_ty = A.TMutList A.TInt; i_op = A.OpIndex; i_args = [ 0; 1 ] } ];
               b_term = A.TReturn 2 } ] ]);
  (* 3ao. Negative: sparse SSA slot_count exceeding dense bound rejected *)
  expect_err_sub "bad_sparse_ssa_slot_count" "sparse SSA slot_count"
    (mk_prog
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 5000; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 5000 } ] ]);
  (* 3ap. Negative: SSA value id >= max_ssa_slot_count (1048576) rejected *)
  expect_err_sub "bad_ssa_id_range" "SSA value id out of range"
    (mk_prog
       [ mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 1048576; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 1048576 } ] ]);
  (* 3aq. Negative: block label >= 1000000000 rejected *)
  expect_err_sub "bad_block_label_range" "block label out of range"
    (mk_prog
       [ mk_fn "main" ~entry:1000000000 ~ret:A.TInt
           [ { A.b_label = 1000000000; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  (* 3ar. Positive: concrete Data constant initializer accepted *)
  expect_ok "valid_const_data_init"
    (mk_prog
       ~consts:[ ("K", "init_k") ]
       [ mk_fn "init_k" ~ret:(A.TList A.TInt)
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TList A.TInt; i_op = A.OpListMake; i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3as. Negative: forged const initializer returning TMutList rejected *)
  expect_err_sub "bad_const_mutlist" "concrete Data"
    (mk_prog
       ~consts:[ ("G", "init_g") ]
       [ mk_fn "init_g" ~ret:(A.TMutList A.TInt)
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TMutList A.TInt; i_op = A.OpCollectionNew; i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3at. Negative: forged const initializer returning TAtomic rejected *)
  expect_err_sub "bad_const_atomic" "concrete Data"
    (mk_prog
       ~consts:[ ("A", "init_a") ]
       [ mk_fn "init_a" ~ret:(A.TAtomic A.TInt)
           [ { A.b_label = 0; b_params = [];
               b_code =
                 [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] };
                   { A.i_dst = 1; i_ty = A.TAtomic A.TInt; i_op = A.OpAtomicOp (cl "new"); i_args = [ 0 ] } ];
               b_term = A.TReturn 1 } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3au. Negative: forged const initializer returning polymorphic TVar rejected *)
  expect_err_sub "bad_const_tvar" "concrete Data"
    (mk_prog
       ~consts:[ ("T", "init_t") ]
       [ mk_fn "init_t" ~ret:(A.TVar (cl "A"))
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TNever; i_op = A.OpPanic; i_args = [] } ];
               b_term = A.TUnreachable } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3av. Negative: forged const initializer with effect parameter rejected *)
  expect_err_sub "bad_const_eff_param" "INV-019"
    (mk_prog
       ~consts:[ ("E", "init_e") ]
       [ mk_fn "init_e" ~eff_params:[ "e" ] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);
  (* 3aw. Negative: forged const initializer with non-empty declared effect row rejected *)
  expect_err_sub "bad_const_declared_eff" "INV-019"
    (mk_prog
       ~consts:[ ("D", "init_d") ]
       [ mk_fn "init_d" ~declared:(Some [ "IO" ]) ~effects:[] ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ];
         mk_fn "main" ~ret:A.TInt
           [ { A.b_label = 0; b_params = [];
               b_code = [ { A.i_dst = 0; i_ty = A.TInt; i_op = A.OpLiteral (A.LInt (zi 0)); i_args = [] } ];
               b_term = A.TReturn 0 } ] ]);

  Printf.printf "[keel-fv] standalone FV-4 oracle checks PASSED (%d checks: Z64 + 4 valid + slot_count + 46 malformed cases).\n%!" !passes
