(** FV-4: Complete Builtin Opcode & Unicode Scalar Validation Tables.

    Mirrors `compiler/ir/ir_builtin.keel`, `compiler/check/builtin_io.keel`,
    `compiler/check/builtin_net.keel`, and `compiler/ir/ir_instruction.keel`. *)

From Stdlib Require Import String Ascii Bool List Arith ZArith.
From KeelProofs.fv4 Require Import ir_ast ir_validate_caps.
Import ListNotations KeelIrAst.
Open Scope string_scope.
Open Scope list_scope.

Definition rune_p256 : nat := Nat.mul 16 16.
Definition rune_p4096 : nat := Nat.mul 16 rune_p256.
Definition rune_p65536 : nat := Nat.mul 16 rune_p4096.
Definition rune_max_cp : nat := Nat.sub (Nat.mul 17 rune_p65536) 1.
Definition rune_surr_lo : nat := Nat.mul 216 rune_p256.
Definition rune_surr_hi : nat := Nat.sub (Nat.mul 224 rune_p256) 1.

Definition is_valid_rune_cp (cp : nat) : bool :=
  andb (Nat.leb cp rune_max_cp) (orb (Nat.ltb cp rune_surr_lo) (Nat.ltb rune_surr_hi cp)).

Definition is_number_ty (t : ir_ty) : bool :=
  orb (ir_ty_eqb t TInt) (ir_ty_eqb t TFloat).

Definition callback_sig (t : ir_ty) : option (list ir_ty * ir_ty * list string) :=
  match t with
  | TFn _ ps r es | TScopedFn ps r es => Some (ps, r, es)
  | _ => None
  end.

Definition check_callback_sig (actual : list ir_ty) (expected : list ir_ty)
    (ret : ir_ty) (res : ir_ty) : bool :=
  andb (ty_list_fits actual expected) (ir_ty_fits ret res).

Definition is_eff_var_name (s : string) : bool :=
  negb (orb (str_eqb s "IO") (orb (str_eqb s "Mut") (str_eqb s "Async"))).

Definition check_may_suspend_effs (_eff_params : list string) (es : list string) : bool :=
  existsb (fun e => orb (str_eqb e "Async") (is_eff_var_name e)) es.

(* Exact mirror of `compiler/check/builtin_io.keel:lookup` *)
Definition lookup_builtin_io (op : string) : option (list ir_ty * ir_ty) :=
  let sr := TResult TString TString in
  let ur := TResult TUnit TString in
  let br := TResult TBytes TString in
  let opt := TResult (TOption TString) TString in
  let proc := TResult (TTuple [TInt; TBytes; TBytes]) TString in
  if str_eqb op "read_file" then Some ([TString], sr)
  else if str_eqb op "realpath" then Some ([TString], sr)
  else if str_eqb op "read_file_bytes" then Some ([TString], br)
  else if str_eqb op "write_file_bytes" then Some ([TString; TBytes], ur)
  else if str_eqb op "create_file_excl" then Some ([TString; TBytes], ur)
  else if str_eqb op "write_file" then Some ([TString; TString], ur)
  else if str_eqb op "println" then Some ([TString], ur)
  else if str_eqb op "eprintln" then Some ([TString], ur)
  else if str_eqb op "read_stdin" then Some ([], sr)
  else if str_eqb op "read_stdin_line" then Some ([], opt)
  else if str_eqb op "read_stdin_bytes" then Some ([TInt], br)
  else if str_eqb op "write_stdout_bytes" then Some ([TBytes], ur)
  else if str_eqb op "get_env" then Some ([TString], opt)
  else if str_eqb op "all_env" then Some ([], TResult (TList (TTuple [TString; TString])) TString)
  else if str_eqb op "current_dir" then Some ([], sr)
  else if str_eqb op "executable_path" then Some ([], sr)
  else if str_eqb op "platform" then Some ([], TTuple [TString; TString])
  else if str_eqb op "pid" then Some ([], TInt)
  else if str_eqb op "monotonic_ns" then Some ([], TInt)
  else if str_eqb op "read_dir" then Some ([TString], TResult (TList TString) TString)
  else if str_eqb op "create_dir" then Some ([TString], ur)
  else if str_eqb op "remove_dir" then Some ([TString], ur)
  else if str_eqb op "remove_file" then Some ([TString], ur)
  else if str_eqb op "rename" then Some ([TString; TString], ur)
  else if str_eqb op "metadata" then Some ([TString], TResult (TTuple [TString; TInt]) TString)
  else if str_eqb op "run" then Some ([TString; TList TString], proc)
  else if str_eqb op "run_with" then
    Some ([TString; TList TString; TBytes; TList (TTuple [TString; TOption TString]);
           TOption TString; TInt], proc)
  else None.

(* Exact mirror of `compiler/check/builtin_net.keel` *)
Definition lookup_builtin_net_sync (op : string) : option (list ir_ty * ir_ty) :=
  let ur := TResult TUnit TString in
  let addr := TResult (TTuple [TString; TInt]) TString in
  if str_eqb op "close" then Some ([TInt], ur)
  else if str_eqb op "shutdown_write" then Some ([TInt], ur)
  else if str_eqb op "local_addr" then Some ([TInt], addr)
  else if str_eqb op "peer_addr" then Some ([TInt], addr)
  else if str_eqb op "tcp_set_nodelay" then Some ([TInt; TBool], ur)
  else None.

Definition lookup_builtin_net_async (op : string) : option (list ir_ty * ir_ty) :=
  let ir := TResult TInt TString in
  if str_eqb op "tcp_listen" then Some ([TString; TInt], ir)
  else if str_eqb op "tcp_accept" then Some ([TInt], TResult (TTuple [TInt; TString; TInt]) TString)
  else if str_eqb op "tcp_connect" then Some ([TString; TInt], ir)
  else if str_eqb op "tcp_read" then Some ([TInt; TInt], TResult TBytes TString)
  else if str_eqb op "tcp_write" then Some ([TInt; TBytes], ir)
  else if str_eqb op "sleep_ms" then Some ([TInt], TResult TUnit TString)
  else None.

Definition strip_net_prefix (op : string) : option string :=
  match op with
  | String "n"%char (String "e"%char (String "t"%char (String "_"%char rest))) => Some rest
  | _ => None
  end.

Definition check_sync_io_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  if str_eqb op "file_lock" then
    match args with
    | [TString] => inr (TResult TInt TString)
    | _ => inl "invalid IO file_lock operands"
    end
  else if str_eqb op "file_unlock" then
    match args with
    | [TInt] => inr (TResult TUnit TString)
    | _ => inl "invalid IO file_unlock operands"
    end
  else if str_eqb op "run" then
    match args with
    | [TString; a1] =>
        if ir_ty_fits a1 (TList TString) then inr (TResult (TTuple [TInt; TBytes; TBytes]) TString)
        else inl "invalid IO run operands"
    | _ => inl "invalid IO run operands"
    end
  else if str_eqb op "run_with" then
    match args with
    | [TString; a1; TBytes; a3; a4; TInt] =>
        if andb (ir_ty_fits a1 (TList TString))
                (andb (ir_ty_fits a3 (TList (TTuple [TString; TOption TString])))
                      (ir_ty_fits a4 (TOption TString)))
        then inr (TResult (TTuple [TInt; TBytes; TBytes]) TString)
        else inl "invalid IO run_with operands"
    | _ => inl "invalid IO run_with operands"
    end
  else
    let sig :=
      match strip_net_prefix op with
      | Some name => lookup_builtin_net_sync name
      | None => lookup_builtin_io op
      end in
    match sig with
    | Some (ps, ret) =>
        if ty_list_eqb args ps then inr ret else inl "invalid IO operation argument types"
    | None => inl "unknown sync IO operation"
    end.

Definition check_async_io_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match lookup_builtin_net_async op with
  | Some (ps, ret) =>
      if ty_list_eqb args ps then inr ret else inl "invalid AsyncIo operation argument types"
  | None => inl "unknown AsyncIo operation"
  end.

Definition check_int_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [a] =>
      if andb (is_number_ty a) (str_eqb op "to_string") then inr TString
      else if andb (ir_ty_eqb a TFloat) (orb (str_eqb op "to_bits") (str_eqb op "to_int")) then inr TInt
      else if ir_ty_eqb a TInt then
        if str_eqb op "to_float" then inr TFloat
        else if str_eqb op "checked_neg" then inr (TOption TInt)
        else if orb (str_eqb op "saturating_neg") (str_eqb op "wrapping_neg") then inr TInt
        else inl "invalid unary numeric operation"
      else inl "invalid unary numeric operation"
  | [a; b] =>
      if andb (ir_ty_eqb a TInt) (ir_ty_eqb b TInt) then
        if str_mem op ["checked_add"; "checked_sub"; "checked_mul"; "checked_div";
                       "checked_rem"; "checked_shl"; "checked_shr"; "checked_ushr"]
        then inr (TOption TInt)
        else if str_mem op ["wrapping_add"; "wrapping_sub"; "wrapping_mul"; "wrapping_div";
                            "wrapping_rem"; "wrapping_shl"; "wrapping_shr"; "wrapping_ushr";
                            "saturating_add"; "saturating_sub"; "saturating_mul"; "saturating_div"]
        then inr TInt
        else inl "invalid binary numeric operation"
      else inl "invalid binary numeric operation"
  | _ => inl "invalid numeric operation arity"
  end.

Definition check_string_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [] => if str_eqb op "empty" then inr TBytes else inl "invalid nullary string operation"
  | [a] =>
      if str_eqb op "show" then
        if showable_ty a then inr TString else inl "invalid Show operand"
      else if ir_ty_eqb a TString then
        if orb (str_eqb op "from_string") (str_eqb op "bytes") then inr TBytes
        else if str_eqb op "byte_len" then inr TInt
        else if str_eqb op "runes" then inr (TList TRune)
        else if str_eqb op "rune_spans" then inr (TList (TTuple [TRune; TInt; TInt]))
        else inl "invalid string operation"
      else if ir_ty_eqb a TBytes then
        if str_eqb op "to_string" then inr (TResult TString TString)
        else if str_eqb op "len" then inr TInt
        else inl "invalid bytes operation"
      else inl "invalid string/bytes operation"
  | [a; b] =>
      if andb (str_eqb op "concat") (andb (ir_ty_eqb a TString) (ir_ty_eqb b TString)) then inr TString
      else if andb (str_eqb op "byte_at") (andb (ir_ty_eqb a TBytes) (ir_ty_eqb b TInt)) then inr TInt
      else inl "invalid binary string/bytes operation"
  | _ => inl "invalid string operation arity"
  end.

Definition simd_info (prefix : string) : option (ir_ty * ir_ty * nat * bool * bool) :=
  if str_eqb prefix "u8x16" then Some (TU8x16, TInt, 16%nat, true, true)
  else if str_eqb prefix "i32x4" then Some (TI32x4, TInt, 4%nat, true, true)
  else if str_eqb prefix "i64x2" then Some (TI64x2, TInt, 2%nat, true, false)
  else if str_eqb prefix "f64x2" then Some (TF64x2, TFloat, 2%nat, false, false)
  else None.

Fixpoint simd_split_aux (acc : string) (s : string) : option (string * string) :=
  match s with
  | EmptyString => None
  | String c rest =>
      if Ascii.eqb c "."%char then Some (acc, rest)
      else simd_split_aux (String.append acc (String c EmptyString)) rest
  end.

Definition simd_split (op : string) : option (string * string) :=
  simd_split_aux EmptyString op.

Definition check_simd_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match simd_split op with
  | None => inl "invalid SIMD operation"
  | Some (prefix, method) =>
      match simd_info prefix with
      | None => inl "invalid SIMD operation"
      | Some (vty, lane, lanes, is_int, has_sat) =>
          let n := length args in
          if andb (str_eqb method "splat") (andb (Nat.eqb n 1) (ty_list_eqb args [lane])) then inr vty
          else if andb (str_eqb method "from_lanes")
                       (andb (Nat.eqb n lanes) (forallb (ir_ty_eqb lane) args)) then inr vty
          else if andb (str_eqb method "load_bytes") (ty_list_eqb args [TBytes; TInt]) then inr vty
          else if andb (str_eqb method "load_slice")
                       (ty_list_eqb args [TScopedView "ByteSlice" []; TInt]) then inr vty
          else if andb (str_eqb method "from_bits")
                       (andb (negb is_int) (ty_list_eqb args [TI64x2])) then inr TF64x2
          else if andb (str_eqb method "extract") (ty_list_eqb args [vty; TInt]) then inr lane
          else if andb (str_eqb method "replace") (ty_list_eqb args [vty; TInt; lane]) then inr vty
          else if andb (str_eqb method "to_bytes") (ty_list_eqb args [vty]) then inr TBytes
          else if andb (str_eqb method "to_u8x16") (ty_list_eqb args [vty]) then inr TU8x16
          else if andb (str_eqb method "to_i32x4") (ty_list_eqb args [vty]) then inr TI32x4
          else if andb (str_eqb method "to_i64x2") (ty_list_eqb args [vty]) then inr TI64x2
          else if andb (str_eqb method "to_f64x2") (ty_list_eqb args [vty]) then inr TF64x2
          else if andb (str_eqb method "to_bits")
                       (andb (negb is_int) (ty_list_eqb args [vty])) then inr TI64x2
          else if andb (str_eqb method "not") (ty_list_eqb args [vty]) then inr vty
          else if andb (str_eqb method "bitselect") (ty_list_eqb args [vty; vty; vty]) then inr vty
          else if andb (str_eqb method "neg")
                       (andb (negb (str_eqb prefix "u8x16")) (ty_list_eqb args [vty])) then inr vty
          else if andb (str_eqb method "wrapping_sum")
                       (andb is_int (ty_list_eqb args [vty])) then inr TInt
          else if andb (str_eqb method "sum_u64")
                       (andb (str_eqb prefix "u8x16") (ty_list_eqb args [vty])) then inr TInt
          else if andb (str_eqb method "sum_i64")
                       (andb (str_eqb prefix "i32x4") (ty_list_eqb args [vty])) then inr TInt
          else if andb (str_eqb method "div")
                       (andb (negb is_int) (ty_list_eqb args [vty; vty])) then inr vty
          else if andb (str_eqb method "abs")
                       (andb (negb is_int) (ty_list_eqb args [vty])) then inr vty
          else if andb (str_eqb method "sqrt")
                       (andb (negb is_int) (ty_list_eqb args [vty])) then inr vty
          else if andb (str_eqb method "sum")
                       (andb (negb is_int) (ty_list_eqb args [vty])) then inr TFloat
          else if ty_list_eqb args [vty; vty] then
            if str_mem method ["and"; "or"; "xor"; "add"; "sub"; "mul"] then inr vty
            else if andb has_sat (orb (str_eqb method "sat_add") (str_eqb method "sat_sub")) then inr vty
            else if andb (orb has_sat (negb is_int))
                         (orb (str_eqb method "min") (str_eqb method "max")) then inr vty
            else if str_mem method ["eq_mask"; "lt_mask"; "le_mask"; "gt_mask"; "ge_mask"] then
              inr (if is_int then vty else TI64x2)
            else inl "invalid SIMD operation"
          else if andb is_int (ty_list_eqb args [vty; TInt]) then
            if orb (str_eqb method "shl")
                   (orb (str_eqb method "shr")
                        (andb (str_eqb method "ushr") (negb (str_eqb prefix "u8x16"))))
            then inr vty
            else inl "invalid SIMD operation"
          else inl "invalid SIMD operation"
      end
  end.

Definition check_index_op (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TList x; TInt] | [TMutList x; TInt] => inr x
  | [TList x; TRange] => inr (TList x)
  | [TBytes; TInt] => inr TInt
  | [TBytes; TRange] => inr TBytes
  | _ => inl "invalid index operands"
  end.

Definition check_collection_new (schemas : list (string * ir_schema)) (fns : list ir_func)
    (res : ir_ty) (args : list ir_ty) : sum string ir_ty :=
  bind_res (check_cond (Nat.eqb (length args) 0) "collection_new expects 0 args") (fun _ =>
  match res with
  | TBytes | TList _ | TMutList _ => inr res
  | TSet k | TMutSet k | TMap k _ | TMutMap k _ =>
      bind_res (require_cap schemas fns CapKey k) (fun _ => inr res)
  | _ => inl "invalid collection type in collection_new"
  end).

Definition check_collection_op_on (schemas : list (string * ir_schema)) (fns : list ir_func)
    (op : string) (args : list ir_ty) (recv : ir_ty) (is_mut is_builder : bool)
    : sum string ir_ty :=
  match recv, args with
  | TBytes, [_] =>
      if andb is_builder (str_eqb op "len") then inr TInt else inl "invalid bytes builder op"
  | TBytes, [_; a1] =>
      if is_builder then
        if andb (str_eqb op "push_byte") (ir_ty_eqb a1 TInt) then inr TUnit
        else if andb (str_eqb op "push_string") (ir_ty_eqb a1 TString) then inr TUnit
        else if andb (str_eqb op "push_slice") (ir_ty_eqb a1 (TScopedView "ByteSlice" [])) then inr TUnit
        else inl "invalid bytes builder op"
      else inl "invalid bytes op"
  | TBytes, [_; a1; a2] =>
      if andb is_builder (andb (str_eqb op "set_byte")
                               (andb (ir_ty_eqb a1 TInt) (ir_ty_eqb a2 TInt)))
      then inr TUnit else inl "invalid bytes builder set_byte op"
  | TList t, [_] =>
      if str_eqb op "len" then inr TInt
      else if andb is_mut (str_eqb op "pop") then inr (TOption t)
      else if andb is_mut (andb (negb is_builder) (str_eqb op "snapshot")) then inr (TList t)
      else inl "invalid list op"
  | TList t, [_; a1] =>
      if andb (str_eqb op "get") (ir_ty_eqb a1 TInt) then inr (TOption t)
      else if andb is_mut (andb (str_eqb op "push") (ir_ty_fits a1 t)) then inr TUnit
      else if andb (negb is_mut) (andb (str_eqb op "join")
                   (andb (ir_ty_eqb t TString) (ir_ty_eqb a1 TString))) then inr TString
      else if andb (negb is_mut) (orb (str_eqb op "map") (str_eqb op "for_each")) then
        match callback_sig a1 with
        | Some ([p0], ret, _) =>
            if ir_ty_fits t p0 then
              if str_eqb op "map" then inr (TList ret)
              else if ir_ty_fits ret TUnit then inr TUnit
              else inl "for_each callback must return Unit"
            else inl "collection callback arg mismatch"
        | _ => inl "collection op expects 1-arg callback"
        end
      else inl "invalid list op"
  | TList t, [_; a1; a2] =>
      if andb is_mut (andb (str_eqb op "set") (andb (ir_ty_eqb a1 TInt) (ir_ty_fits a2 t)))
      then inr TUnit else inl "invalid list set op"
  | TSet k, [_] =>
      bind_res (require_cap schemas fns CapKey k) (fun _ =>
      if str_eqb op "len" then inr TInt
      else if andb is_mut (andb (negb is_builder) (str_eqb op "snapshot")) then inr (TSet k)
      else inl "invalid set op")
  | TSet k, [_; a1] =>
      if andb (ir_ty_fits a1 k)
              (orb (str_eqb op "contains")
                   (andb is_mut (orb (str_eqb op "insert") (str_eqb op "remove"))))
      then bind_res (require_cap schemas fns CapKeyExec k) (fun _ => inr TBool)
      else inl "invalid set op"
  | TMap k v, [_] =>
      bind_res (require_cap schemas fns CapKey k) (fun _ =>
      if str_eqb op "len" then inr TInt
      else if str_eqb op "entries" then inr (TList (TTuple [k; v]))
      else if andb is_mut (andb (negb is_builder) (str_eqb op "snapshot")) then inr (TMap k v)
      else inl "invalid map op")
  | TMap k v, [_; a1] =>
      if ir_ty_fits a1 k then
        bind_res (require_cap schemas fns CapKeyExec k) (fun _ =>
        if str_eqb op "contains" then inr TBool
        else if orb (str_eqb op "get") (andb is_mut (str_eqb op "remove")) then inr (TOption v)
        else inl "invalid map op")
      else inl "invalid map key arg"
  | TMap k v, [_; a1; a2] =>
      if andb is_mut (andb (str_eqb op "insert") (andb (ir_ty_fits a1 k) (ir_ty_fits a2 v)))
      then bind_res (require_cap schemas fns CapKeyExec k) (fun _ => inr (TOption v))
      else inl "invalid map insert op"
  | _, _ => inl "invalid collection operation"
  end.

Definition check_collection_op (schemas : list (string * ir_schema)) (fns : list ir_func)
    (op : string) (args : list ir_ty) : sum string ir_ty :=
  match args with
  | TMutList t :: _ => check_collection_op_on schemas fns op args (TList t) true false
  | TMutSet k :: _ => check_collection_op_on schemas fns op args (TSet k) true false
  | TMutMap k v :: _ => check_collection_op_on schemas fns op args (TMap k v) true false
  | recv :: _ => check_collection_op_on schemas fns op args recv false false
  | [] => inl "collection_op expects receiver"
  end.

Definition check_builder_op (schemas : list (string * ir_schema)) (fns : list ir_func)
    (op : string) (args : list ir_ty) : sum string ir_ty :=
  match args with
  | TScopedMut t :: _ => check_collection_op_on schemas fns op args t true true
  | _ => inl "builder_op expects scoped mut builder receiver"
  end.

Definition check_slice_borrow (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [recv; TRange] =>
      if orb (ir_ty_eqb recv TBytes) (ir_ty_eqb recv (TScopedMut TBytes))
      then inr (TScopedView "ByteSlice" [])
      else inl "slice_borrow requires Bytes or scoped mut Bytes"
  | _ => inl "slice_borrow expects receiver and Range"
  end.

Definition check_slice_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TScopedView "ByteSlice" []] =>
      if str_eqb op "len" then inr TInt else inl "invalid ByteSlice op"
  | [TScopedView "ByteSlice" []; TInt] =>
      if str_eqb op "byte_at" then inr TInt else inl "invalid ByteSlice op"
  | [TScopedView "HashState" []; TInt] =>
      if str_eqb op "write_int" then inr TUnit else inl "invalid HashState op"
  | [TScopedView "HashState" []; TBytes] =>
      if str_eqb op "write_bytes" then inr TUnit else inl "invalid HashState op"
  | _ => inl "invalid slice_op operands"
  end.

Definition check_atomic_op (op : string) (res : ir_ty) (args : list ir_ty) : sum string ir_ty :=
  if str_eqb op "new" then
    match res, args with
    | TAtomic t, [a0] =>
        if andb (orb (ir_ty_eqb t TInt) (ir_ty_eqb t TBool)) (ir_ty_fits a0 t)
        then inr res else inl "invalid Atomic.new"
    | _, _ => inl "invalid Atomic.new"
    end
  else
    match op, args with
    | "load", [TAtomic t] => inr t
    | "store", [TAtomic t; v] =>
        if ir_ty_fits v t then inr TUnit else inl "Atomic.store type mismatch"
    | "fetch_add", [TAtomic TInt; TInt] => inr TInt
    | "compare_exchange", [TAtomic t; exp; des] =>
        if andb (ir_ty_fits exp t) (ir_ty_fits des t) then inr (TResult t t)
        else inl "Atomic.compare_exchange type mismatch"
    | _, _ => inl "invalid Atomic op"
    end.

Definition check_mutex_op (schemas : list (string * ir_schema)) (fns : list ir_func)
    (eff_params : list string) (op : string) (res : ir_ty) (args : list ir_ty) : sum string ir_ty :=
  if str_eqb op "new" then
    match res, args with
    | TMutex t, [a0] =>
        if ir_ty_fits a0 t then
          bind_res (require_cap schemas fns CapSend t) (fun _ => inr res)
        else inl "Mutex.new arg mismatch"
    | _, _ => inl "invalid Mutex.new"
    end
  else
    match op, args with
    | "get", [TScopedView "MutexGuard" [t]] => inr t
    | "set", [TScopedView "MutexGuard" [t]; v] =>
        if ir_ty_fits v t then inr TUnit else inl "MutexGuard.set type mismatch"
    | "with_lock", [TMutex t; cb] =>
        match callback_sig cb with
        | Some ([p0], ret, es) =>
            if andb (ir_ty_fits (TScopedView "MutexGuard" [t]) p0)
                    (negb (check_may_suspend_effs eff_params es))
            then inr ret else inl "Mutex.with_lock callback invalid or may suspend"
        | _ => inl "Mutex.with_lock expects 1-arg callback"
        end
    | _, _ => inl "invalid Mutex op"
    end.

Definition check_channel_op (schemas : list (string * ir_schema)) (fns : list ir_func)
    (op : string) (res : ir_ty) (args : list ir_ty) : sum string ir_ty :=
  if str_eqb op "new" then
    match res, args with
    | TChannel t, [] => bind_res (require_cap schemas fns CapSend t) (fun _ => inr res)
    | _, _ => inl "invalid Channel.new"
    end
  else
    match op, args with
    | "send", [TChannel t; v] =>
        if ir_ty_fits v t then inr TUnit else inl "Channel.send type mismatch"
    | "recv", [TChannel t] => inr (TOption t)
    | "close", [TChannel _] => inr TUnit
    | _, _ => inl "invalid Channel op"
    end.

Definition check_task_op (op : string) (args : list ir_ty) : sum string ir_ty :=
  match op, args with
  | "join", [TTask t] => inr (TResult t TFailure)
  | "cancel", [TTask _] => inr TUnit
  | _, _ => inl "invalid Task op"
  end.

Definition check_async_spawn (schemas : list (string * ir_schema)) (fns : list ir_func)
    (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TFn true [] ret _] =>
      bind_res (require_cap schemas fns CapSend ret) (fun _ => inr (TTask ret))
  | _ => inl "async.spawn expects zero-arg Sendable fn"
  end.

Definition check_async_scope (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [cb] =>
      match callback_sig cb with
      | Some ([], ret, _) => inr ret
      | Some ([TScopedView "AsyncScope" []], ret, _) => inr ret
      | _ => inl "async.scope callback signature mismatch"
      end
  | _ => inl "async.scope expects 1 callback"
  end.

Definition check_async_pool (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TInt; cb] =>
      match callback_sig cb with
      | Some ([], ret, _) => inr ret
      | Some ([TScopedView "AsyncScope" []], ret, _) => inr ret
      | _ => inl "async.pool callback signature mismatch"
      end
  | _ => inl "async.pool expects (Int, callback)"
  end.

Definition check_par_map (schemas : list (string * ir_schema)) (fns : list ir_func)
    (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TList t; TFn true [p0] ret []] =>
      if ir_ty_fits t p0 then
        bind_res (require_cap schemas fns CapData t) (fun _ =>
        bind_res (require_cap schemas fns CapData ret) (fun _ => inr (TList ret)))
      else inl "par.map callback arg mismatch"
  | _ => inl "par.map expects List[T] and pure Sendable fn(T) -> R"
  end.

Definition check_par_reduce (schemas : list (string * ir_schema)) (fns : list ir_func)
    (args : list ir_ty) : sum string ir_ty :=
  match args with
  | [TList t; TFn true [p0; p1] ret []] =>
      if andb (ir_ty_fits t p0) (andb (ir_ty_fits t p1) (ir_ty_fits ret t)) then
        bind_res (require_cap schemas fns CapData t) (fun _ => inr (TOption t))
      else inl "par.reduce callback signature mismatch"
  | _ => inl "par.reduce expects List[T] and pure Sendable fn(T, T) -> T"
  end.

Definition check_ref_eq_op (schemas : list (string * ir_schema)) (args : list ir_ty)
    : sum string ir_ty :=
  match args with
  | [a; b] =>
      if ir_ty_fits a b then
        match a with
        | TMutList _ | TMutSet _ | TMutMap _ _ => inr TBool
        | TNominal _ _ =>
            match schema_shape schemas a with
            | Some (SClass _) => inr TBool
            | _ => inl "ref_eq nominal receiver must be a class"
            end
        | _ => inl "ref_eq requires class or mutable collection"
        end
      else inl "ref_eq operand type mismatch"
  | _ => inl "ref_eq expects 2 args"
  end.
