
(** val implb : bool -> bool -> bool **)

let implb b1 b2 =
  if b1 then b2 else true

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

type ('a, 'b) sum =
| Inl of 'a
| Inr of 'b

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

(** val add : int -> int -> int **)

let rec add = (+)

(** val mul : int -> int -> int **)

let rec mul = ( * )

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Nat =
 struct
  (** val add : int -> int -> int **)

  let rec add n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun p -> Stdlib.Int.succ (add p m))
      n

  (** val mul : int -> int -> int **)

  let rec mul n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 0)
      (fun p -> add m (mul p m))
      n

  (** val sub : int -> int -> int **)

  let rec sub n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> n)
      (fun k ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n)
        (fun l -> sub k l)
        m)
      n

  (** val ltb : int -> int -> bool **)

  let ltb n m =
    (<=) (Stdlib.Int.succ n) m

  (** val max : int -> int -> int **)

  let rec max n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun n' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n)
        (fun m' -> Stdlib.Int.succ (max n' m'))
        m)
      n
 end

type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val nth_error : 'a1 list -> int -> 'a1 option **)

let rec nth_error l n =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> match l with
              | [] -> None
              | x :: _ -> Some x)
    (fun n0 -> match l with
               | [] -> None
               | _ :: l' -> nth_error l' n0)
    n

(** val concat : 'a1 list list -> 'a1 list **)

let rec concat = function
| [] -> []
| x :: l0 -> app x (concat l0)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec combine l l' =
  match l with
  | [] -> []
  | x :: tl ->
    (match l' with
     | [] -> []
     | y :: tl' -> (x, y) :: (combine tl tl'))

(** val string_dec : char list -> char list -> bool **)

let rec string_dec s x =
  match s with
  | [] -> (match x with
           | [] -> true
           | _::_ -> false)
  | a::s0 ->
    (match x with
     | [] -> false
     | a0::s1 -> if (=) a a0 then string_dec s0 s1 else false)

(** val append : char list -> char list -> char list **)

let rec append s1 s2 =
  match s1 with
  | [] -> s2
  | c::s1' -> c::(append s1' s2)

module KeelIrAst =
 struct
  type ir_ty =
  | TUnit
  | TBool
  | TInt
  | TFloat
  | TRune
  | TString
  | TBytes
  | TRange
  | TFailure
  | TNever
  | TU8x16
  | TI32x4
  | TI64x2
  | TF64x2
  | TVar of char list
  | TOption of ir_ty
  | TResult of ir_ty * ir_ty
  | TTuple of ir_ty list
  | TList of ir_ty
  | TSet of ir_ty
  | TMap of ir_ty * ir_ty
  | TMutList of ir_ty
  | TMutSet of ir_ty
  | TMutMap of ir_ty * ir_ty
  | TAtomic of ir_ty
  | TMutex of ir_ty
  | TChannel of ir_ty
  | TTask of ir_ty
  | TNominal of char list * ir_ty list
  | TFn of bool * ir_ty list * ir_ty * char list list
  | TScopedMut of ir_ty
  | TScopedView of char list * ir_ty list
  | TScopedFn of ir_ty list * ir_ty * char list list
  | TCell of ir_ty
  | TEvidence of char list

  type ir_literal =
  | LUnit
  | LBool of bool
  | LInt of z
  | LFloat of z
  | LRune of int
  | LString of char list
  | LBytes of int

  type ir_field = { fld_name : char list; fld_mut : bool; fld_ty : ir_ty }

  (** val fld_name : ir_field -> char list **)

  let fld_name i =
    i.fld_name

  (** val fld_mut : ir_field -> bool **)

  let fld_mut i =
    i.fld_mut

  (** val fld_ty : ir_field -> ir_ty **)

  let fld_ty i =
    i.fld_ty

  type ir_schema =
  | SRecord of ir_field list
  | SClass of ir_field list
  | SEnum of (char list * ir_field list) list
  | SPoly of char list list * ir_schema

  type ir_opcode =
  | OpLiteral of ir_literal
  | OpConstGet of char list
  | OpUnary of char list
  | OpBinary of char list
  | OpIo of char list
  | OpAsyncIo of char list
  | OpInt of char list
  | OpString of char list
  | OpTupleMake
  | OpTupleGet of int
  | OpConstruct of char list
  | OpFieldGet of char list
  | OpFieldSet of char list
  | OpCopy of char list list
  | OpVariant of char list * char list
  | OpTagIs of char list
  | OpPayload of int
  | OpListMake
  | OpIndex
  | OpCollectionNew
  | OpCollectionOp of char list
  | OpBuilderNew
  | OpBuilderOp of char list
  | OpBuilderFreeze
  | OpSliceBorrow
  | OpSliceOp of char list
  | OpCellNew
  | OpCellGet
  | OpCellSet
  | OpClosureMake of char list
  | OpCallDirect of char list
  | OpCallIndirect
  | OpEvidenceMake of char list
  | OpCallWitness of char list
  | OpDeferPush
  | OpDeferRun
  | OpRecoverEnter of int
  | OpRecoverExit
  | OpPanic
  | OpTrace
  | OpRefEq
  | OpAtomicOp of char list
  | OpMutexOp of char list
  | OpChannelOp of char list
  | OpTaskOp of char list
  | OpAsyncSpawn
  | OpAsyncAwait
  | OpAsyncScope
  | OpParMap
  | OpParReduce
  | OpSimd of char list

  type value_id = int

  type ir_param = value_id * ir_ty

  type ir_instr = { i_dst : value_id; i_ty : ir_ty; i_op : ir_opcode;
                    i_args : value_id list }

  (** val i_dst : ir_instr -> value_id **)

  let i_dst i =
    i.i_dst

  (** val i_ty : ir_instr -> ir_ty **)

  let i_ty i =
    i.i_ty

  (** val i_op : ir_instr -> ir_opcode **)

  let i_op i =
    i.i_op

  (** val i_args : ir_instr -> value_id list **)

  let i_args i =
    i.i_args

  type ir_edge = int * value_id list

  type ir_term =
  | TGoto of ir_edge
  | TBranch of value_id * ir_edge * ir_edge
  | TSwitchTag of value_id * (char list * ir_edge) list * ir_edge
  | TReturn of value_id
  | TTailSelf of value_id list
  | TUnreachable

  type ir_block = { b_label : int; b_params : ir_param list;
                    b_code : ir_instr list; b_term : ir_term }

  (** val b_label : ir_block -> int **)

  let b_label i =
    i.b_label

  (** val b_params : ir_block -> ir_param list **)

  let b_params i =
    i.b_params

  (** val b_code : ir_block -> ir_instr list **)

  let b_code i =
    i.b_code

  (** val b_term : ir_block -> ir_term **)

  let b_term i =
    i.b_term

  type ir_func = { fn_name : char list; fn_eff_params : char list list;
                   fn_params : ir_ty list; fn_ret : ir_ty;
                   fn_declared : char list list option;
                   fn_effects : char list list; fn_entry : int;
                   fn_blocks : ir_block list; fn_self_tail : bool }

  (** val fn_name : ir_func -> char list **)

  let fn_name i =
    i.fn_name

  (** val fn_eff_params : ir_func -> char list list **)

  let fn_eff_params i =
    i.fn_eff_params

  (** val fn_params : ir_func -> ir_ty list **)

  let fn_params i =
    i.fn_params

  (** val fn_ret : ir_func -> ir_ty **)

  let fn_ret i =
    i.fn_ret

  (** val fn_declared : ir_func -> char list list option **)

  let fn_declared i =
    i.fn_declared

  (** val fn_effects : ir_func -> char list list **)

  let fn_effects i =
    i.fn_effects

  (** val fn_entry : ir_func -> int **)

  let fn_entry i =
    i.fn_entry

  (** val fn_blocks : ir_func -> ir_block list **)

  let fn_blocks i =
    i.fn_blocks

  type ir_entry_mode =
  | EvalMode
  | CliMode

  type ir_cli_ret =
  | CliUnit
  | CliInt
  | CliResultUnitString

  type ir_program = { p_schemas : (char list * ir_schema) list;
                      p_consts : (char list * char list) list;
                      p_functions : ir_func list; p_entry_name : char list;
                      p_entry_mode : ir_entry_mode;
                      p_cli_ret : ir_cli_ret option }

  (** val p_schemas : ir_program -> (char list * ir_schema) list **)

  let p_schemas i =
    i.p_schemas

  (** val p_consts : ir_program -> (char list * char list) list **)

  let p_consts i =
    i.p_consts

  (** val p_functions : ir_program -> ir_func list **)

  let p_functions i =
    i.p_functions

  (** val p_entry_name : ir_program -> char list **)

  let p_entry_name i =
    i.p_entry_name

  (** val p_entry_mode : ir_program -> ir_entry_mode **)

  let p_entry_mode i =
    i.p_entry_mode

  (** val p_cli_ret : ir_program -> ir_cli_ret option **)

  let p_cli_ret i =
    i.p_cli_ret

  (** val str_eqb : char list -> char list -> bool **)

  let str_eqb a b =
    if string_dec a b then true else false

  (** val str_mem : char list -> char list list -> bool **)

  let rec str_mem x = function
  | [] -> false
  | y :: rest -> (||) (str_eqb x y) (str_mem x rest)

  (** val eff_subb : char list list -> char list list -> bool **)

  let eff_subb sub0 sup =
    forallb (fun e -> str_mem e sup) sub0

  (** val eff_eqb : char list list -> char list list -> bool **)

  let eff_eqb e1 e2 =
    (&&) (eff_subb e1 e2) (eff_subb e2 e1)

  (** val ir_ty_eqb : ir_ty -> ir_ty -> bool **)

  let rec ir_ty_eqb a b =
    match a with
    | TUnit -> (match b with
                | TUnit -> true
                | _ -> false)
    | TBool -> (match b with
                | TBool -> true
                | _ -> false)
    | TInt -> (match b with
               | TInt -> true
               | _ -> false)
    | TFloat -> (match b with
                 | TFloat -> true
                 | _ -> false)
    | TRune -> (match b with
                | TRune -> true
                | _ -> false)
    | TString -> (match b with
                  | TString -> true
                  | _ -> false)
    | TBytes -> (match b with
                 | TBytes -> true
                 | _ -> false)
    | TRange -> (match b with
                 | TRange -> true
                 | _ -> false)
    | TFailure -> (match b with
                   | TFailure -> true
                   | _ -> false)
    | TNever -> (match b with
                 | TNever -> true
                 | _ -> false)
    | TU8x16 -> (match b with
                 | TU8x16 -> true
                 | _ -> false)
    | TI32x4 -> (match b with
                 | TI32x4 -> true
                 | _ -> false)
    | TI64x2 -> (match b with
                 | TI64x2 -> true
                 | _ -> false)
    | TF64x2 -> (match b with
                 | TF64x2 -> true
                 | _ -> false)
    | TVar x -> (match b with
                 | TVar y -> str_eqb x y
                 | _ -> false)
    | TOption x -> (match b with
                    | TOption y -> ir_ty_eqb x y
                    | _ -> false)
    | TResult (a1, a2) ->
      (match b with
       | TResult (b1, b2) -> (&&) (ir_ty_eqb a1 b1) (ir_ty_eqb a2 b2)
       | _ -> false)
    | TTuple xs ->
      (match b with
       | TTuple ys ->
         let rec go l1 l2 =
           match l1 with
           | [] -> (match l2 with
                    | [] -> true
                    | _ :: _ -> false)
           | x :: r1 ->
             (match l2 with
              | [] -> false
              | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
         in go xs ys
       | _ -> false)
    | TList x -> (match b with
                  | TList y -> ir_ty_eqb x y
                  | _ -> false)
    | TSet x -> (match b with
                 | TSet y -> ir_ty_eqb x y
                 | _ -> false)
    | TMap (a1, a2) ->
      (match b with
       | TMap (b1, b2) -> (&&) (ir_ty_eqb a1 b1) (ir_ty_eqb a2 b2)
       | _ -> false)
    | TMutList x -> (match b with
                     | TMutList y -> ir_ty_eqb x y
                     | _ -> false)
    | TMutSet x -> (match b with
                    | TMutSet y -> ir_ty_eqb x y
                    | _ -> false)
    | TMutMap (a1, a2) ->
      (match b with
       | TMutMap (b1, b2) -> (&&) (ir_ty_eqb a1 b1) (ir_ty_eqb a2 b2)
       | _ -> false)
    | TAtomic x -> (match b with
                    | TAtomic y -> ir_ty_eqb x y
                    | _ -> false)
    | TMutex x -> (match b with
                   | TMutex y -> ir_ty_eqb x y
                   | _ -> false)
    | TChannel x -> (match b with
                     | TChannel y -> ir_ty_eqb x y
                     | _ -> false)
    | TTask x -> (match b with
                  | TTask y -> ir_ty_eqb x y
                  | _ -> false)
    | TNominal (n1, xs) ->
      (match b with
       | TNominal (n2, ys) ->
         (&&) (str_eqb n1 n2)
           (let rec go l1 l2 =
              match l1 with
              | [] -> (match l2 with
                       | [] -> true
                       | _ :: _ -> false)
              | x :: r1 ->
                (match l2 with
                 | [] -> false
                 | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
            in go xs ys)
       | _ -> false)
    | TFn (s1, ps1, r1, e1) ->
      (match b with
       | TFn (s2, ps2, r2, e2) ->
         (&&) (eqb s1 s2)
           ((&&)
             (let rec go l1 l2 =
                match l1 with
                | [] -> (match l2 with
                         | [] -> true
                         | _ :: _ -> false)
                | x :: r3 ->
                  (match l2 with
                   | [] -> false
                   | y :: r4 -> (&&) (ir_ty_eqb x y) (go r3 r4))
              in go ps1 ps2)
             ((&&) (ir_ty_eqb r1 r2) (eff_eqb e1 e2)))
       | _ -> false)
    | TScopedMut x ->
      (match b with
       | TScopedMut y -> ir_ty_eqb x y
       | _ -> false)
    | TScopedView (n1, xs) ->
      (match b with
       | TScopedView (n2, ys) ->
         (&&) (str_eqb n1 n2)
           (let rec go l1 l2 =
              match l1 with
              | [] -> (match l2 with
                       | [] -> true
                       | _ :: _ -> false)
              | x :: r1 ->
                (match l2 with
                 | [] -> false
                 | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
            in go xs ys)
       | _ -> false)
    | TScopedFn (ps1, r1, e1) ->
      (match b with
       | TScopedFn (ps2, r2, e2) ->
         (&&)
           (let rec go l1 l2 =
              match l1 with
              | [] -> (match l2 with
                       | [] -> true
                       | _ :: _ -> false)
              | x :: r3 ->
                (match l2 with
                 | [] -> false
                 | y :: r4 -> (&&) (ir_ty_eqb x y) (go r3 r4))
            in go ps1 ps2)
           ((&&) (ir_ty_eqb r1 r2) (eff_eqb e1 e2))
       | _ -> false)
    | TCell x -> (match b with
                  | TCell y -> ir_ty_eqb x y
                  | _ -> false)
    | TEvidence i1 ->
      (match b with
       | TEvidence i2 -> str_eqb i1 i2
       | _ -> false)

  (** val ir_ty_fits : ir_ty -> ir_ty -> bool **)

  let rec ir_ty_fits a b =
    if ir_ty_eqb a b
    then true
    else (match a with
          | TNever -> true
          | TOption x ->
            (match b with
             | TOption y -> ir_ty_fits x y
             | _ -> false)
          | TResult (k, v) ->
            (match b with
             | TResult (l, w) -> (&&) (ir_ty_fits k l) (ir_ty_fits v w)
             | _ -> false)
          | TTuple xs ->
            (match b with
             | TTuple ys ->
               let rec go l1 l2 =
                 match l1 with
                 | [] -> (match l2 with
                          | [] -> true
                          | _ :: _ -> false)
                 | x :: r1 ->
                   (match l2 with
                    | [] -> false
                    | y :: r2 -> (&&) (ir_ty_fits x y) (go r1 r2))
               in go xs ys
             | _ -> false)
          | TFn (s, xs, r, e1) ->
            (match b with
             | TFn (t, ys, q, e2) ->
               (&&) ((||) s (negb t))
                 ((&&)
                   (let rec go l1 l2 =
                      match l1 with
                      | [] -> (match l2 with
                               | [] -> true
                               | _ :: _ -> false)
                      | x :: r1 ->
                        (match l2 with
                         | [] -> false
                         | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
                    in go xs ys)
                   ((&&) (ir_ty_fits r q) (eff_subb e1 e2)))
             | TScopedFn (ys, q, e2) ->
               (&&)
                 (let rec go l1 l2 =
                    match l1 with
                    | [] -> (match l2 with
                             | [] -> true
                             | _ :: _ -> false)
                    | x :: r1 ->
                      (match l2 with
                       | [] -> false
                       | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
                  in go xs ys)
                 ((&&) (ir_ty_fits r q) (eff_subb e1 e2))
             | _ -> false)
          | TScopedFn (xs, r, e1) ->
            (match b with
             | TScopedFn (ys, q, e2) ->
               (&&)
                 (let rec go l1 l2 =
                    match l1 with
                    | [] -> (match l2 with
                             | [] -> true
                             | _ :: _ -> false)
                    | x :: r1 ->
                      (match l2 with
                       | [] -> false
                       | y :: r2 -> (&&) (ir_ty_eqb x y) (go r1 r2))
                  in go xs ys)
                 ((&&) (ir_ty_fits r q) (eff_subb e1 e2))
             | _ -> false)
          | _ -> false)

  (** val ty_wf_flag : bool -> ir_ty -> bool **)

  let rec ty_wf_flag allow_scoped = function
  | TOption x -> ty_wf_flag false x
  | TResult (k, v) -> (&&) (ty_wf_flag false k) (ty_wf_flag false v)
  | TTuple ts ->
    (&&) ((<=) (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length ts))
      (let rec go = function
       | [] -> true
       | a :: r -> (&&) (ty_wf_flag false a) (go r)
       in go ts)
  | TList x -> ty_wf_flag false x
  | TSet x -> ty_wf_flag false x
  | TMap (k, v) -> (&&) (ty_wf_flag false k) (ty_wf_flag false v)
  | TMutList x -> ty_wf_flag false x
  | TMutSet x -> ty_wf_flag false x
  | TMutMap (k, v) -> (&&) (ty_wf_flag false k) (ty_wf_flag false v)
  | TAtomic x -> ty_wf_flag false x
  | TMutex x -> ty_wf_flag false x
  | TChannel x -> ty_wf_flag false x
  | TTask x -> ty_wf_flag false x
  | TNominal (_, ts) ->
    let rec go = function
    | [] -> true
    | a :: r -> (&&) (ty_wf_flag false a) (go r)
    in go ts
  | TFn (_, ps, r, _) ->
    (&&)
      (let rec go = function
       | [] -> true
       | a :: r0 -> (&&) (ty_wf_flag true a) (go r0)
       in go ps)
      (ty_wf_flag false r)
  | TScopedMut x -> if allow_scoped then ty_wf_flag false x else false
  | TScopedView (_, ts) ->
    if allow_scoped
    then let rec go = function
         | [] -> true
         | a :: r -> (&&) (ty_wf_flag false a) (go r)
         in go ts
    else false
  | TScopedFn (ps, r, _) ->
    if allow_scoped
    then (&&)
           (let rec go = function
            | [] -> true
            | a :: r0 -> (&&) (ty_wf_flag true a) (go r0)
            in go ps)
           (ty_wf_flag false r)
    else false
  | TCell x -> if allow_scoped then ty_wf_flag false x else false
  | _ -> true

  (** val storable_ty : ir_ty -> bool **)

  let storable_ty t =
    ty_wf_flag false t

  (** val param_ty : ir_ty -> bool **)

  let param_ty t =
    ty_wf_flag true t

  (** val is_scoped_ty : ir_ty -> bool **)

  let is_scoped_ty = function
  | TScopedMut _ -> true
  | TScopedView (_, _) -> true
  | TScopedFn (_, _, _) -> true
  | _ -> false

  (** val max_list : int list -> int **)

  let max_list xs =
    fold_right Nat.max 0 xs

  (** val block_def_slots : ir_block -> value_id list **)

  let block_def_slots b =
    app (map fst b.b_params) (map (fun i -> i.i_dst) b.b_code)

  (** val fn_def_slots : ir_func -> value_id list **)

  let fn_def_slots f =
    concat (map block_def_slots f.fn_blocks)

  (** val fn_slot_count : ir_func -> int **)

  let fn_slot_count f =
    match fn_def_slots f with
    | [] -> 0
    | v :: l -> Stdlib.Int.succ (max_list (v :: l))

  (** val is_mut_collection_op : char list -> bool **)

  let is_mut_collection_op op =
    (||) (str_eqb op ('p'::('u'::('s'::('h'::[])))))
      ((||) (str_eqb op ('s'::('e'::('t'::[]))))
        ((||) (str_eqb op ('i'::('n'::('s'::('e'::('r'::('t'::[])))))))
          ((||) (str_eqb op ('p'::('u'::('t'::[]))))
            ((||) (str_eqb op ('r'::('e'::('m'::('o'::('v'::('e'::[])))))))
              ((||) (str_eqb op ('p'::('o'::('p'::[]))))
                ((||) (str_eqb op ('c'::('l'::('e'::('a'::('r'::[]))))))
                  (str_eqb op ('e'::('x'::('t'::('e'::('n'::('d'::[])))))))))))))

  (** val is_mut_mutex_op : char list -> bool **)

  let is_mut_mutex_op op =
    (||) (str_eqb op ('s'::('e'::('t'::[]))))
      ((||) (str_eqb op ('r'::('e'::('p'::('l'::('a'::('c'::('e'::[]))))))))
        (str_eqb op
          ('w'::('i'::('t'::('h'::('_'::('l'::('o'::('c'::('k'::[])))))))))))

  (** val is_mut_store_op : ir_opcode -> bool **)

  let is_mut_store_op = function
  | OpFieldSet _ -> true
  | OpCollectionOp name -> is_mut_collection_op name
  | OpBuilderOp _ -> true
  | OpCellSet -> true
  | OpMutexOp name -> is_mut_mutex_op name
  | OpChannelOp name -> str_eqb name ('s'::('e'::('n'::('d'::[]))))
  | _ -> false

  (** val runtime_helper_has_write_barrier : ir_opcode -> bool **)

  let runtime_helper_has_write_barrier = function
  | OpFieldSet _ -> true
  | OpCollectionOp _ -> true
  | OpBuilderOp _ -> true
  | OpCellSet -> true
  | OpMutexOp _ -> true
  | OpChannelOp _ -> true
  | _ -> false

  (** val is_mut_collection_ty : ir_ty -> bool **)

  let is_mut_collection_ty = function
  | TMutList _ -> true
  | TMutSet _ -> true
  | TMutMap (_, _) -> true
  | _ -> false

  (** val intrinsic_op_effects : ir_opcode -> ir_ty list -> char list list **)

  let intrinsic_op_effects op arg_tys =
    match op with
    | OpIo _ -> ('I'::('O'::[])) :: []
    | OpAsyncIo _ ->
      ('I'::('O'::[])) :: (('A'::('s'::('y'::('n'::('c'::[]))))) :: [])
    | OpFieldSet _ ->
      (match arg_tys with
       | [] -> []
       | i :: _ ->
         (match i with
          | TNominal (_, _) -> ('M'::('u'::('t'::[]))) :: []
          | _ -> []))
    | OpCollectionOp name ->
      (match arg_tys with
       | [] -> []
       | recv :: _ ->
         if (&&) (is_mut_collection_ty recv)
              ((||) (str_eqb name ('p'::('u'::('s'::('h'::[])))))
                ((||) (str_eqb name ('p'::('o'::('p'::[]))))
                  ((||) (str_eqb name ('s'::('e'::('t'::[]))))
                    ((||)
                      (str_eqb name
                        ('i'::('n'::('s'::('e'::('r'::('t'::[])))))))
                      (str_eqb name
                        ('r'::('e'::('m'::('o'::('v'::('e'::[])))))))))))
         then ('M'::('u'::('t'::[]))) :: []
         else [])
    | OpTrace -> ('I'::('O'::[])) :: []
    | OpAtomicOp name ->
      if (||) (str_eqb name ('s'::('t'::('o'::('r'::('e'::[]))))))
           ((||)
             (str_eqb name
               ('f'::('e'::('t'::('c'::('h'::('_'::('a'::('d'::('d'::[]))))))))))
             (str_eqb name
               ('c'::('o'::('m'::('p'::('a'::('r'::('e'::('_'::('e'::('x'::('c'::('h'::('a'::('n'::('g'::('e'::[]))))))))))))))))))
      then ('M'::('u'::('t'::[]))) :: []
      else []
    | OpMutexOp name ->
      if str_eqb name ('s'::('e'::('t'::[])))
      then ('M'::('u'::('t'::[]))) :: []
      else []
    | OpChannelOp name ->
      if (||) (str_eqb name ('s'::('e'::('n'::('d'::[])))))
           (str_eqb name ('r'::('e'::('c'::('v'::[])))))
      then ('A'::('s'::('y'::('n'::('c'::[]))))) :: []
      else if str_eqb name ('c'::('l'::('o'::('s'::('e'::[])))))
           then ('M'::('u'::('t'::[]))) :: []
           else []
    | OpTaskOp name ->
      if str_eqb name ('j'::('o'::('i'::('n'::[]))))
      then ('A'::('s'::('y'::('n'::('c'::[]))))) :: []
      else if str_eqb name ('c'::('a'::('n'::('c'::('e'::('l'::[]))))))
           then ('M'::('u'::('t'::[]))) :: []
           else []
    | OpAsyncSpawn -> ('A'::('s'::('y'::('n'::('c'::[]))))) :: []
    | OpAsyncAwait -> ('A'::('s'::('y'::('n'::('c'::[]))))) :: []
    | OpAsyncScope -> ('A'::('s'::('y'::('n'::('c'::[]))))) :: []
    | _ -> []

  (** val intrinsic_may_suspend : ir_opcode -> bool **)

  let intrinsic_may_suspend = function
  | OpAsyncIo _ -> true
  | OpChannelOp name ->
    (||) (str_eqb name ('s'::('e'::('n'::('d'::[])))))
      (str_eqb name ('r'::('e'::('c'::('v'::[])))))
  | OpTaskOp name -> str_eqb name ('j'::('o'::('i'::('n'::[]))))
  | OpAsyncSpawn -> true
  | OpAsyncAwait -> true
  | OpAsyncScope -> true
  | _ -> false
 end

(** val nat_mem : int -> int list -> bool **)

let rec nat_mem x = function
| [] -> false
| y :: rest -> (||) ((=) x y) (nat_mem x rest)

(** val nat_add : int -> int list -> int list **)

let nat_add x xs =
  if nat_mem x xs then xs else x :: xs

(** val nat_remove : int -> int list -> int list **)

let rec nat_remove x = function
| [] -> []
| y :: rest -> if (=) x y then nat_remove x rest else y :: (nat_remove x rest)

(** val nat_inter : int list -> int list -> int list **)

let nat_inter xs ys =
  filter (fun x -> nat_mem x ys) xs

(** val nat_union : int list -> int list -> int list **)

let nat_union xs ys =
  fold_right nat_add ys xs

(** val nat_subb : int list -> int list -> bool **)

let nat_subb xs ys =
  forallb (fun x -> nat_mem x ys) xs

(** val nat_set_eqb : int list -> int list -> bool **)

let nat_set_eqb xs ys =
  (&&) (nat_subb xs ys) (nat_subb ys xs)

(** val str_add : char list -> char list list -> char list list **)

let str_add x xs =
  if KeelIrAst.str_mem x xs then xs else x :: xs

(** val str_union : char list list -> char list list -> char list list **)

let str_union xs ys =
  fold_right str_add xs ys

(** val str_subb : char list list -> char list list -> bool **)

let str_subb xs ys =
  forallb (fun x -> KeelIrAst.str_mem x ys) xs

(** val str_set_eqb : char list list -> char list list -> bool **)

let str_set_eqb xs ys =
  (&&) (str_subb xs ys) (str_subb ys xs)

(** val nodup_str : char list list -> bool **)

let rec nodup_str = function
| [] -> true
| x :: rest -> (&&) (negb (KeelIrAst.str_mem x rest)) (nodup_str rest)

(** val nodup_nat : int list -> bool **)

let rec nodup_nat = function
| [] -> true
| x :: rest -> (&&) (negb (nat_mem x rest)) (nodup_nat rest)

(** val assoc_str : char list -> (char list * 'a1) list -> 'a1 option **)

let rec assoc_str k = function
| [] -> None
| p :: rest ->
  let (k', v) = p in
  if KeelIrAst.str_eqb k k' then Some v else assoc_str k rest

(** val assoc_nat : int -> (int * 'a1) list -> 'a1 option **)

let rec assoc_nat k = function
| [] -> None
| p :: rest ->
  let (k', v) = p in if (=) k k' then Some v else assoc_nat k rest

(** val lookup_func :
    char list -> KeelIrAst.ir_func list -> KeelIrAst.ir_func option **)

let rec lookup_func name = function
| [] -> None
| f :: rest ->
  if KeelIrAst.str_eqb name f.KeelIrAst.fn_name
  then Some f
  else lookup_func name rest

(** val bind_res :
    (char list, 'a1) sum -> ('a1 -> (char list, 'a2) sum) -> (char list, 'a2)
    sum **)

let bind_res r f =
  match r with
  | Inl e -> Inl e
  | Inr a -> f a

(** val check_cond : bool -> char list -> (char list, unit) sum **)

let check_cond b msg =
  if b then Inr () else Inl msg

(** val check_all :
    ('a1 -> (char list, unit) sum) -> 'a1 list -> (char list, unit) sum **)

let rec check_all f = function
| [] -> Inr ()
| x :: rest -> bind_res (f x) (fun _ -> check_all f rest)

(** val ty_list_fits :
    KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list -> bool **)

let rec ty_list_fits actual expected =
  match actual with
  | [] -> (match expected with
           | [] -> true
           | _ :: _ -> false)
  | a :: r1 ->
    (match expected with
     | [] -> false
     | b :: r2 -> (&&) (KeelIrAst.ir_ty_fits a b) (ty_list_fits r1 r2))

(** val ty_list_eqb : KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list -> bool **)

let rec ty_list_eqb xs ys =
  match xs with
  | [] -> (match ys with
           | [] -> true
           | _ :: _ -> false)
  | x :: r1 ->
    (match ys with
     | [] -> false
     | y :: r2 -> (&&) (KeelIrAst.ir_ty_eqb x y) (ty_list_eqb r1 r2))

(** val schema_params : KeelIrAst.ir_schema -> char list list **)

let schema_params = function
| KeelIrAst.SPoly (ps, _) -> ps
| _ -> []

(** val schema_body : KeelIrAst.ir_schema -> KeelIrAst.ir_schema **)

let schema_body s = match s with
| KeelIrAst.SPoly (_, body) -> body
| _ -> s

(** val schema_arity : KeelIrAst.ir_schema -> int **)

let schema_arity s =
  length (schema_params s)

(** val schema_fields : KeelIrAst.ir_schema -> KeelIrAst.ir_field list **)

let schema_fields s =
  match schema_body s with
  | KeelIrAst.SRecord fs -> fs
  | KeelIrAst.SClass fs -> fs
  | KeelIrAst.SEnum cs -> concat (map snd cs)
  | KeelIrAst.SPoly (_, _) -> []

(** val is_record_schema : KeelIrAst.ir_schema -> bool **)

let is_record_schema = function
| KeelIrAst.SRecord _ -> true
| KeelIrAst.SPoly (_, body) ->
  (match body with
   | KeelIrAst.SRecord _ -> true
   | _ -> false)
| _ -> false

(** val is_buildable_ty :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> bool **)

let is_buildable_ty schemas = function
| KeelIrAst.TBytes -> true
| KeelIrAst.TList _ -> true
| KeelIrAst.TSet _ -> true
| KeelIrAst.TMap (_, _) -> true
| KeelIrAst.TNominal (n, _) ->
  (match assoc_str n schemas with
   | Some s -> is_record_schema s
   | None -> false)
| _ -> false

(** val ty_children : KeelIrAst.ir_ty -> KeelIrAst.ir_ty list **)

let ty_children = function
| KeelIrAst.TOption x -> x :: []
| KeelIrAst.TResult (k, v) -> k :: (v :: [])
| KeelIrAst.TTuple xs -> xs
| KeelIrAst.TList x -> x :: []
| KeelIrAst.TSet x -> x :: []
| KeelIrAst.TMap (k, v) -> k :: (v :: [])
| KeelIrAst.TMutList x -> x :: []
| KeelIrAst.TMutSet x -> x :: []
| KeelIrAst.TMutMap (k, v) -> k :: (v :: [])
| KeelIrAst.TAtomic x -> x :: []
| KeelIrAst.TMutex x -> x :: []
| KeelIrAst.TChannel x -> x :: []
| KeelIrAst.TTask x -> x :: []
| KeelIrAst.TNominal (_, xs) -> xs
| KeelIrAst.TFn (_, ps, r, _) -> r :: ps
| KeelIrAst.TScopedMut x -> x :: []
| KeelIrAst.TScopedView (_, xs) -> xs
| KeelIrAst.TScopedFn (ps, r, _) -> r :: ps
| KeelIrAst.TCell x -> x :: []
| _ -> []

(** val ty_vars_of : KeelIrAst.ir_ty -> char list list **)

let rec ty_vars_of = function
| KeelIrAst.TVar n -> n :: []
| KeelIrAst.TOption x -> ty_vars_of x
| KeelIrAst.TResult (a, b) -> app (ty_vars_of a) (ty_vars_of b)
| KeelIrAst.TTuple xs ->
  let rec go = function
  | [] -> []
  | a :: r -> app (ty_vars_of a) (go r)
  in go xs
| KeelIrAst.TList x -> ty_vars_of x
| KeelIrAst.TSet x -> ty_vars_of x
| KeelIrAst.TMap (a, b) -> app (ty_vars_of a) (ty_vars_of b)
| KeelIrAst.TMutList x -> ty_vars_of x
| KeelIrAst.TMutSet x -> ty_vars_of x
| KeelIrAst.TMutMap (a, b) -> app (ty_vars_of a) (ty_vars_of b)
| KeelIrAst.TAtomic x -> ty_vars_of x
| KeelIrAst.TMutex x -> ty_vars_of x
| KeelIrAst.TChannel x -> ty_vars_of x
| KeelIrAst.TTask x -> ty_vars_of x
| KeelIrAst.TNominal (_, xs) ->
  let rec go = function
  | [] -> []
  | a :: r -> app (ty_vars_of a) (go r)
  in go xs
| KeelIrAst.TFn (_, ps, r, _) ->
  app
    (let rec go = function
     | [] -> []
     | a :: r0 -> app (ty_vars_of a) (go r0)
     in go ps)
    (ty_vars_of r)
| KeelIrAst.TScopedMut x -> ty_vars_of x
| KeelIrAst.TScopedView (_, xs) ->
  let rec go = function
  | [] -> []
  | a :: r -> app (ty_vars_of a) (go r)
  in go xs
| KeelIrAst.TScopedFn (ps, r, _) ->
  app
    (let rec go = function
     | [] -> []
     | a :: r0 -> app (ty_vars_of a) (go r0)
     in go ps)
    (ty_vars_of r)
| KeelIrAst.TCell x -> ty_vars_of x
| _ -> []

(** val ty_contains_var : char list -> KeelIrAst.ir_ty -> bool **)

let ty_contains_var v t =
  KeelIrAst.str_mem v (ty_vars_of t)

(** val subst_ty :
    (char list * KeelIrAst.ir_ty) list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty **)

let rec subst_ty env t = match t with
| KeelIrAst.TVar n -> (match assoc_str n env with
                       | Some x -> x
                       | None -> t)
| KeelIrAst.TOption x -> KeelIrAst.TOption (subst_ty env x)
| KeelIrAst.TResult (a, b) ->
  KeelIrAst.TResult ((subst_ty env a), (subst_ty env b))
| KeelIrAst.TTuple xs ->
  KeelIrAst.TTuple
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty env a) :: (go r)
     in go xs)
| KeelIrAst.TList x -> KeelIrAst.TList (subst_ty env x)
| KeelIrAst.TSet x -> KeelIrAst.TSet (subst_ty env x)
| KeelIrAst.TMap (k, v) -> KeelIrAst.TMap ((subst_ty env k), (subst_ty env v))
| KeelIrAst.TMutList x -> KeelIrAst.TMutList (subst_ty env x)
| KeelIrAst.TMutSet x -> KeelIrAst.TMutSet (subst_ty env x)
| KeelIrAst.TMutMap (k, v) ->
  KeelIrAst.TMutMap ((subst_ty env k), (subst_ty env v))
| KeelIrAst.TAtomic x -> KeelIrAst.TAtomic (subst_ty env x)
| KeelIrAst.TMutex x -> KeelIrAst.TMutex (subst_ty env x)
| KeelIrAst.TChannel x -> KeelIrAst.TChannel (subst_ty env x)
| KeelIrAst.TTask x -> KeelIrAst.TTask (subst_ty env x)
| KeelIrAst.TNominal (n, xs) ->
  KeelIrAst.TNominal (n,
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty env a) :: (go r)
     in go xs))
| KeelIrAst.TFn (s, ps, r, es) ->
  KeelIrAst.TFn (s,
    (let rec go = function
     | [] -> []
     | a :: r0 -> (subst_ty env a) :: (go r0)
     in go ps),
    (subst_ty env r), es)
| KeelIrAst.TScopedMut x -> KeelIrAst.TScopedMut (subst_ty env x)
| KeelIrAst.TScopedView (n, xs) ->
  KeelIrAst.TScopedView (n,
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty env a) :: (go r)
     in go xs))
| KeelIrAst.TScopedFn (ps, r, es) ->
  KeelIrAst.TScopedFn
    ((let rec go = function
      | [] -> []
      | a :: r0 -> (subst_ty env a) :: (go r0)
      in go ps),
    (subst_ty env r), es)
| KeelIrAst.TCell x -> KeelIrAst.TCell (subst_ty env x)
| _ -> t

(** val subst_fields :
    (char list * KeelIrAst.ir_ty) list -> KeelIrAst.ir_field list ->
    KeelIrAst.ir_field list **)

let subst_fields env fs =
  map (fun f -> { KeelIrAst.fld_name = f.KeelIrAst.fld_name;
    KeelIrAst.fld_mut = f.KeelIrAst.fld_mut; KeelIrAst.fld_ty =
    (subst_ty env f.KeelIrAst.fld_ty) }) fs

(** val instantiate_schema :
    (char list * KeelIrAst.ir_schema) list -> char list -> KeelIrAst.ir_ty
    list -> KeelIrAst.ir_schema option **)

let instantiate_schema schemas name ts =
  match assoc_str name schemas with
  | Some s ->
    (match s with
     | KeelIrAst.SPoly (ps, body) ->
       if (=) (length ps) (length ts)
       then let env = combine ps ts in
            (match body with
             | KeelIrAst.SRecord fs ->
               Some (KeelIrAst.SRecord (subst_fields env fs))
             | KeelIrAst.SClass fs ->
               Some (KeelIrAst.SClass (subst_fields env fs))
             | KeelIrAst.SEnum cs ->
               Some (KeelIrAst.SEnum
                 (map (fun pat ->
                   let (c, fs) = pat in (c, (subst_fields env fs))) cs))
             | KeelIrAst.SPoly (_, _) -> None)
       else None
     | _ -> if (=) (length ts) 0 then Some s else None)
  | None -> None

(** val schema_shape :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty ->
    KeelIrAst.ir_schema option **)

let schema_shape schemas = function
| KeelIrAst.TNominal (n, ts) -> instantiate_schema schemas n ts
| KeelIrAst.TScopedMut t0 ->
  (match t0 with
   | KeelIrAst.TNominal (n, ts) -> instantiate_schema schemas n ts
   | _ -> None)
| _ -> None

(** val find_field :
    char list -> KeelIrAst.ir_field list -> KeelIrAst.ir_field option **)

let rec find_field k = function
| [] -> None
| f :: rest ->
  if KeelIrAst.str_eqb f.KeelIrAst.fld_name k
  then Some f
  else find_field k rest

(** val lookup_schema_field :
    KeelIrAst.ir_schema -> char list -> KeelIrAst.ir_field option **)

let lookup_schema_field s k =
  match s with
  | KeelIrAst.SRecord fs -> find_field k fs
  | KeelIrAst.SClass fs -> find_field k fs
  | _ -> None

(** val variants_of_ty :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty ->
    (char list * KeelIrAst.ir_ty list) list option **)

let variants_of_ty schemas = function
| KeelIrAst.TOption x ->
  Some ((('N'::('o'::('n'::('e'::[])))),
    []) :: ((('S'::('o'::('m'::('e'::[])))), (x :: [])) :: []))
| KeelIrAst.TResult (v, e) ->
  Some ((('O'::('k'::[])), (v :: [])) :: ((('E'::('r'::('r'::[]))),
    (e :: [])) :: []))
| KeelIrAst.TNominal (n, ts) ->
  (match instantiate_schema schemas n ts with
   | Some i ->
     (match i with
      | KeelIrAst.SEnum cs ->
        Some
          (map (fun pat ->
            let (c, fs) = pat in (c, (map (fun i0 -> i0.KeelIrAst.fld_ty) fs)))
            cs)
      | _ -> None)
   | None -> None)
| _ -> None

(** val variant_owner : KeelIrAst.ir_ty -> char list option **)

let variant_owner = function
| KeelIrAst.TOption _ -> Some ('O'::('p'::('t'::('i'::('o'::('n'::[]))))))
| KeelIrAst.TResult (_, _) ->
  Some ('R'::('e'::('s'::('u'::('l'::('t'::[]))))))
| KeelIrAst.TNominal (m, _) -> Some m
| _ -> None

(** val showable_ty : KeelIrAst.ir_ty -> bool **)

let showable_ty = function
| KeelIrAst.TUnit -> true
| KeelIrAst.TBool -> true
| KeelIrAst.TInt -> true
| KeelIrAst.TFloat -> true
| KeelIrAst.TRune -> true
| KeelIrAst.TString -> true
| KeelIrAst.TU8x16 -> true
| KeelIrAst.TI32x4 -> true
| KeelIrAst.TI64x2 -> true
| KeelIrAst.TF64x2 -> true
| _ -> false

(** val is_evidence_ty : KeelIrAst.ir_ty -> bool **)

let is_evidence_ty = function
| KeelIrAst.TEvidence _ -> true
| _ -> false

type ir_cap =
| CapSend
| CapData
| CapKey
| CapEqOnly
| CapHashOnly
| CapKeyExec
| CapShow

(** val cap_is_send : ir_cap -> bool **)

let cap_is_send = function
| CapSend -> true
| _ -> false

(** val ty_mem : KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> bool **)

let rec ty_mem t = function
| [] -> false
| x :: rest -> (||) (KeelIrAst.ir_ty_eqb t x) (ty_mem t rest)

(** val structural_cap :
    int -> (char list * KeelIrAst.ir_schema) list -> ir_cap ->
    KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> bool **)

let rec structural_cap fuel schemas cap seen t =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> false)
    (fun fuel' ->
    let send = cap_is_send cap in
    (match t with
     | KeelIrAst.TOption x -> structural_cap fuel' schemas cap seen x
     | KeelIrAst.TResult (k, v) ->
       (&&) (structural_cap fuel' schemas cap seen k)
         (structural_cap fuel' schemas cap seen v)
     | KeelIrAst.TTuple ts ->
       (&&) ((<=) (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length ts))
         (forallb (structural_cap fuel' schemas cap seen) ts)
     | KeelIrAst.TList x -> structural_cap fuel' schemas cap seen x
     | KeelIrAst.TSet x -> structural_cap fuel' schemas cap seen x
     | KeelIrAst.TMap (k, v) ->
       (&&) (structural_cap fuel' schemas cap seen k)
         (structural_cap fuel' schemas cap seen v)
     | KeelIrAst.TMutList _ -> false
     | KeelIrAst.TMutSet _ -> false
     | KeelIrAst.TMutMap (_, _) -> false
     | KeelIrAst.TAtomic x ->
       (&&) send
         ((||) (KeelIrAst.ir_ty_eqb x KeelIrAst.TInt)
           (KeelIrAst.ir_ty_eqb x KeelIrAst.TBool))
     | KeelIrAst.TMutex x ->
       (&&) send (structural_cap fuel' schemas cap seen x)
     | KeelIrAst.TChannel x ->
       (&&) send (structural_cap fuel' schemas cap seen x)
     | KeelIrAst.TTask x ->
       (&&) send (structural_cap fuel' schemas cap seen x)
     | KeelIrAst.TNominal (n, ts) ->
       if ty_mem t seen
       then true
       else (match instantiate_schema schemas n ts with
             | Some i ->
               (match i with
                | KeelIrAst.SRecord fs ->
                  forallb (fun f ->
                    (&&) (negb f.KeelIrAst.fld_mut)
                      (structural_cap fuel' schemas cap (t :: seen)
                        f.KeelIrAst.fld_ty))
                    fs
                | KeelIrAst.SEnum cs ->
                  forallb (fun f ->
                    (&&) (negb f.KeelIrAst.fld_mut)
                      (structural_cap fuel' schemas cap (t :: seen)
                        f.KeelIrAst.fld_ty))
                    (concat (map snd cs))
                | _ -> false)
             | None -> false)
     | KeelIrAst.TFn (s, _, _, _) -> (&&) send s
     | KeelIrAst.TScopedMut _ -> false
     | KeelIrAst.TScopedView (_, _) -> false
     | KeelIrAst.TScopedFn (_, _, _) -> false
     | KeelIrAst.TCell _ -> false
     | _ -> true))
    fuel

(** val func_is_pure : KeelIrAst.ir_func -> bool **)

let func_is_pure f =
  let decl_pure =
    match f.KeelIrAst.fn_declared with
    | Some es -> (=) (length es) 0
    | None -> true
  in
  (&&) ((=) (length f.KeelIrAst.fn_effects) 0) decl_pure

(** val check_key_method :
    KeelIrAst.ir_func list -> char list -> KeelIrAst.ir_ty list ->
    KeelIrAst.ir_ty -> bool **)

let check_key_method fns name args res =
  match lookup_func name fns with
  | Some f ->
    (&&) (func_is_pure f)
      ((&&) ((=) (length f.KeelIrAst.fn_params) (length args))
        ((&&) (ty_list_fits args f.KeelIrAst.fn_params)
          (KeelIrAst.ir_ty_fits f.KeelIrAst.fn_ret res)))
  | None -> false

(** val require_cap_aux :
    int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list
    -> ir_cap -> KeelIrAst.ir_ty -> (char list, unit) sum **)

let rec require_cap_aux fuel schemas fns cap t =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Inl
    ('c'::('a'::('p'::('a'::('b'::('i'::('l'::('i'::('t'::('y'::(' '::('c'::('h'::('e'::('c'::('k'::(' '::('f'::('u'::('e'::('l'::(' '::('e'::('x'::('h'::('a'::('u'::('s'::('t'::('e'::('d'::[]))))))))))))))))))))))))))))))))
    (fun fuel' ->
    match t with
    | KeelIrAst.TVar _ -> Inr ()
    | _ ->
      (match cap with
       | CapSend ->
         check_cond (structural_cap fuel' schemas CapSend [] t)
           ('t'::('y'::('p'::('e'::(' '::('d'::('o'::('e'::('s'::(' '::('n'::('o'::('t'::(' '::('s'::('a'::('t'::('i'::('s'::('f'::('y'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::[]))))))))))))))))))))))))))))))
       | CapData ->
         check_cond (structural_cap fuel' schemas CapData [] t)
           ('t'::('y'::('p'::('e'::(' '::('d'::('o'::('e'::('s'::(' '::('n'::('o'::('t'::(' '::('s'::('a'::('t'::('i'::('s'::('f'::('y'::(' '::('D'::('a'::('t'::('a'::[]))))))))))))))))))))))))))
       | CapShow ->
         check_cond (showable_ty t)
           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('h'::('o'::('w'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))
       | _ ->
         (match t with
          | KeelIrAst.TUnit -> Inr ()
          | KeelIrAst.TBool -> Inr ()
          | KeelIrAst.TInt -> Inr ()
          | KeelIrAst.TRune -> Inr ()
          | KeelIrAst.TString -> Inr ()
          | KeelIrAst.TBytes -> Inr ()
          | KeelIrAst.TU8x16 -> Inr ()
          | KeelIrAst.TI32x4 -> Inr ()
          | KeelIrAst.TI64x2 -> Inr ()
          | KeelIrAst.TOption x -> require_cap_aux fuel' schemas fns cap x
          | KeelIrAst.TTuple xs ->
            bind_res
              (check_cond
                ((<=) (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length xs))
                ('t'::('u'::('p'::('l'::('e'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('a'::('t'::(' '::('l'::('e'::('a'::('s'::('t'::(' '::('t'::('w'::('o'::(' '::('e'::('l'::('e'::('m'::('e'::('n'::('t'::('s'::[])))))))))))))))))))))))))))))))))))))
              (fun _ -> check_all (require_cap_aux fuel' schemas fns cap) xs)
          | KeelIrAst.TList x -> require_cap_aux fuel' schemas fns cap x
          | KeelIrAst.TSet x -> require_cap_aux fuel' schemas fns cap x
          | KeelIrAst.TMap (k, v) ->
            bind_res (require_cap_aux fuel' schemas fns cap k) (fun _ ->
              require_cap_aux fuel' schemas fns cap v)
          | KeelIrAst.TNominal (n, _) ->
            bind_res
              (check_cond (structural_cap fuel' schemas CapData [] t)
                ('k'::('e'::('y'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('u'::('s'::('t'::(' '::('s'::('a'::('t'::('i'::('s'::('f'::('y'::(' '::('D'::('a'::('t'::('a'::[])))))))))))))))))))))))))))
              (fun _ ->
              bind_res
                (check_cond
                  (check_key_method fns (append n ('.'::('e'::('q'::[]))))
                    (t :: (t :: [])) KeelIrAst.TBool)
                  ('k'::('e'::('y'::(' '::('t'::('y'::('p'::('e'::(' '::('l'::('a'::('c'::('k'::('s'::(' '::('p'::('u'::('r'::('e'::(' '::('E'::('q'::('.'::('e'::('q'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[])))))))))))))))))))))))))))))))))
                (fun _ ->
                check_cond
                  (check_key_method fns
                    (append n ('.'::('h'::('a'::('s'::('h'::[]))))))
                    (t :: ((KeelIrAst.TScopedView
                    (('H'::('a'::('s'::('h'::('S'::('t'::('a'::('t'::('e'::[]))))))))),
                    [])) :: [])) KeelIrAst.TUnit)
                  ('k'::('e'::('y'::(' '::('t'::('y'::('p'::('e'::(' '::('l'::('a'::('c'::('k'::('s'::(' '::('p'::('u'::('r'::('e'::(' '::('H'::('a'::('s'::('h'::('a'::('b'::('l'::('e'::('.'::('h'::('a'::('s'::('h'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[]))))))))))))))))))))))))))))))))))))))))))
          | _ ->
            Inl
              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('k'::('e'::('y'::(' '::('t'::('y'::('p'::('e'::(' '::('('::('l'::('a'::('c'::('k'::('s'::(' '::('E'::('q'::('+'::('H'::('a'::('s'::('h'::('a'::('b'::('l'::('e'::(')'::[]))))))))))))))))))))))))))))))))))))))))))))))))))
    fuel

(** val require_cap :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    ir_cap -> KeelIrAst.ir_ty -> (char list, unit) sum **)

let require_cap schemas fns cap t =
  require_cap_aux (Stdlib.Int.succ
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))))))))))))))))))))))))))))))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0)))) (length schemas))))
    schemas fns cap t

(** val eq_keys_ok_aux :
    int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list
    -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> (char list, unit) sum **)

let rec eq_keys_ok_aux fuel schemas fns seen t =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Inr ())
    (fun fuel' ->
    match t with
    | KeelIrAst.TOption x -> eq_keys_ok_aux fuel' schemas fns seen x
    | KeelIrAst.TResult (x, y) ->
      bind_res (eq_keys_ok_aux fuel' schemas fns seen x) (fun _ ->
        eq_keys_ok_aux fuel' schemas fns seen y)
    | KeelIrAst.TTuple xs ->
      check_all (eq_keys_ok_aux fuel' schemas fns seen) xs
    | KeelIrAst.TList x -> eq_keys_ok_aux fuel' schemas fns seen x
    | KeelIrAst.TSet k -> require_cap schemas fns CapEqOnly k
    | KeelIrAst.TMap (k, v) ->
      bind_res (require_cap schemas fns CapEqOnly k) (fun _ ->
        eq_keys_ok_aux fuel' schemas fns seen v)
    | KeelIrAst.TMutList x -> eq_keys_ok_aux fuel' schemas fns seen x
    | KeelIrAst.TMutSet k -> require_cap schemas fns CapEqOnly k
    | KeelIrAst.TMutMap (k, v) ->
      bind_res (require_cap schemas fns CapEqOnly k) (fun _ ->
        eq_keys_ok_aux fuel' schemas fns seen v)
    | KeelIrAst.TNominal (n, xs) ->
      if ty_mem t seen
      then Inr ()
      else (match instantiate_schema schemas n xs with
            | Some s ->
              check_all (fun f ->
                eq_keys_ok_aux fuel' schemas fns (t :: seen)
                  f.KeelIrAst.fld_ty)
                (schema_fields s)
            | None ->
              Inl
                ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('i'::('n'::(' '::('e'::('q'::('u'::('a'::('l'::('i'::('t'::('y'::(' '::('c'::('h'::('e'::('c'::('k'::[])))))))))))))))))))))))))))))))))
    | _ -> Inr ())
    fuel

(** val eq_keys_ok :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty -> (char list, unit) sum **)

let eq_keys_ok schemas fns t =
  eq_keys_ok_aux (Stdlib.Int.succ
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))))))))))))))))))))))))))))))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0)))) (length schemas))))
    schemas fns [] t

(** val wf_ty_in :
    (char list * KeelIrAst.ir_schema) list -> bool -> KeelIrAst.ir_ty -> bool **)

let rec wf_ty_in schemas allow_scoped = function
| KeelIrAst.TOption x -> wf_ty_in schemas false x
| KeelIrAst.TResult (k, v) ->
  (&&) (wf_ty_in schemas false k) (wf_ty_in schemas false v)
| KeelIrAst.TTuple ts ->
  (&&) ((<=) (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length ts))
    (let rec go = function
     | [] -> true
     | a :: rest -> (&&) (wf_ty_in schemas false a) (go rest)
     in go ts)
| KeelIrAst.TList x -> wf_ty_in schemas false x
| KeelIrAst.TSet x -> wf_ty_in schemas false x
| KeelIrAst.TMap (k, v) ->
  (&&) (wf_ty_in schemas false k) (wf_ty_in schemas false v)
| KeelIrAst.TMutList x -> wf_ty_in schemas false x
| KeelIrAst.TMutSet x -> wf_ty_in schemas false x
| KeelIrAst.TMutMap (k, v) ->
  (&&) (wf_ty_in schemas false k) (wf_ty_in schemas false v)
| KeelIrAst.TAtomic x ->
  (||) (KeelIrAst.ir_ty_eqb x KeelIrAst.TInt)
    (KeelIrAst.ir_ty_eqb x KeelIrAst.TBool)
| KeelIrAst.TMutex x -> wf_ty_in schemas false x
| KeelIrAst.TChannel x -> wf_ty_in schemas false x
| KeelIrAst.TTask x -> wf_ty_in schemas false x
| KeelIrAst.TNominal (n, ts) ->
  (match assoc_str n schemas with
   | Some s ->
     (&&) ((=) (length ts) (schema_arity s))
       (let rec go = function
        | [] -> true
        | a :: rest -> (&&) (wf_ty_in schemas false a) (go rest)
        in go ts)
   | None -> false)
| KeelIrAst.TFn (_, ps, r, _) ->
  (&&)
    (let rec go = function
     | [] -> true
     | a :: rest -> (&&) (wf_ty_in schemas true a) (go rest)
     in go ps)
    (wf_ty_in schemas false r)
| KeelIrAst.TScopedMut inner ->
  if allow_scoped
  then (&&) (wf_ty_in schemas false inner) (is_buildable_ty schemas inner)
  else false
| KeelIrAst.TScopedView (name, xs) ->
  if allow_scoped
  then if (||)
            (KeelIrAst.str_eqb name
              ('A'::('s'::('y'::('n'::('c'::('S'::('c'::('o'::('p'::('e'::[])))))))))))
            ((||)
              (KeelIrAst.str_eqb name
                ('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::[]))))))))))
              (KeelIrAst.str_eqb name
                ('H'::('a'::('s'::('h'::('S'::('t'::('a'::('t'::('e'::[])))))))))))
       then (=) (length xs) 0
       else if KeelIrAst.str_eqb name
                 ('M'::('u'::('t'::('e'::('x'::('G'::('u'::('a'::('r'::('d'::[]))))))))))
            then (match xs with
                  | [] -> false
                  | x :: l ->
                    (match l with
                     | [] -> wf_ty_in schemas false x
                     | _ :: _ -> false))
            else false
  else false
| KeelIrAst.TScopedFn (ps, r, _) ->
  if allow_scoped
  then (&&)
         (let rec go = function
          | [] -> true
          | a :: rest -> (&&) (wf_ty_in schemas true a) (go rest)
          in go ps)
         (wf_ty_in schemas false r)
  else false
| KeelIrAst.TCell inner ->
  if allow_scoped then wf_ty_in schemas false inner else false
| _ -> true

type flow_node = (char list * int) * char list

(** val flow_node_eqb : flow_node -> flow_node -> bool **)

let flow_node_eqb a b =
  let (p, v1) = a in
  let (n1, c1) = p in
  let (p0, v2) = b in
  let (n2, c2) = p0 in
  (&&) (KeelIrAst.str_eqb n1 n2) ((&&) ((=) c1 c2) (KeelIrAst.str_eqb v1 v2))

(** val flow_node_mem : flow_node -> flow_node list -> bool **)

let flow_node_mem x xs =
  existsb (flow_node_eqb x) xs

type flow_edge = flow_node * flow_node

(** val schema_param_edges :
    (char list * KeelIrAst.ir_schema) list -> char list -> KeelIrAst.ir_ty ->
    (flow_edge * bool) list **)

let rec schema_param_edges schemas src t =
  let direct =
    match t with
    | KeelIrAst.TUnit -> []
    | KeelIrAst.TBool -> []
    | KeelIrAst.TInt -> []
    | KeelIrAst.TFloat -> []
    | KeelIrAst.TRune -> []
    | KeelIrAst.TString -> []
    | KeelIrAst.TBytes -> []
    | KeelIrAst.TRange -> []
    | KeelIrAst.TFailure -> []
    | KeelIrAst.TNever -> []
    | KeelIrAst.TU8x16 -> []
    | KeelIrAst.TI32x4 -> []
    | KeelIrAst.TI64x2 -> []
    | KeelIrAst.TF64x2 -> []
    | KeelIrAst.TVar _ -> []
    | KeelIrAst.TOption _ -> []
    | KeelIrAst.TResult (_, _) -> []
    | KeelIrAst.TTuple _ -> []
    | KeelIrAst.TList _ -> []
    | KeelIrAst.TSet _ -> []
    | KeelIrAst.TMap (_, _) -> []
    | KeelIrAst.TMutList _ -> []
    | KeelIrAst.TMutSet _ -> []
    | KeelIrAst.TMutMap (_, _) -> []
    | KeelIrAst.TAtomic _ -> []
    | KeelIrAst.TMutex _ -> []
    | KeelIrAst.TChannel _ -> []
    | KeelIrAst.TTask _ -> []
    | KeelIrAst.TNominal (n, ts) ->
      (match assoc_str n schemas with
       | Some s ->
         concat
           (map (fun pat ->
             let (p, arg) = pat in
             let wraps = match arg with
                         | KeelIrAst.TVar _ -> false
                         | _ -> true
             in
             map (fun v -> ((((src, 0), v), ((n, 0), p)), wraps))
               (ty_vars_of arg))
             (combine (schema_params s) ts))
       | None -> [])
    | KeelIrAst.TScopedView (n, ts) ->
      (match assoc_str n schemas with
       | Some s ->
         concat
           (map (fun pat ->
             let (p, arg) = pat in
             let wraps = match arg with
                         | KeelIrAst.TVar _ -> false
                         | _ -> true
             in
             map (fun v -> ((((src, 0), v), ((n, 0), p)), wraps))
               (ty_vars_of arg))
             (combine (schema_params s) ts))
       | None -> [])
    | _ -> []
  in
  let sub0 =
    match t with
    | KeelIrAst.TUnit -> []
    | KeelIrAst.TBool -> []
    | KeelIrAst.TInt -> []
    | KeelIrAst.TFloat -> []
    | KeelIrAst.TRune -> []
    | KeelIrAst.TString -> []
    | KeelIrAst.TBytes -> []
    | KeelIrAst.TRange -> []
    | KeelIrAst.TFailure -> []
    | KeelIrAst.TNever -> []
    | KeelIrAst.TU8x16 -> []
    | KeelIrAst.TI32x4 -> []
    | KeelIrAst.TI64x2 -> []
    | KeelIrAst.TF64x2 -> []
    | KeelIrAst.TVar _ -> []
    | KeelIrAst.TOption x -> schema_param_edges schemas src x
    | KeelIrAst.TResult (k, v) ->
      app (schema_param_edges schemas src k)
        (schema_param_edges schemas src v)
    | KeelIrAst.TTuple xs ->
      let rec go = function
      | [] -> []
      | x :: r -> app (schema_param_edges schemas src x) (go r)
      in go xs
    | KeelIrAst.TList x -> schema_param_edges schemas src x
    | KeelIrAst.TSet x -> schema_param_edges schemas src x
    | KeelIrAst.TMap (k, v) ->
      app (schema_param_edges schemas src k)
        (schema_param_edges schemas src v)
    | KeelIrAst.TMutList x -> schema_param_edges schemas src x
    | KeelIrAst.TMutSet x -> schema_param_edges schemas src x
    | KeelIrAst.TMutMap (k, v) ->
      app (schema_param_edges schemas src k)
        (schema_param_edges schemas src v)
    | KeelIrAst.TAtomic x -> schema_param_edges schemas src x
    | KeelIrAst.TMutex x -> schema_param_edges schemas src x
    | KeelIrAst.TChannel x -> schema_param_edges schemas src x
    | KeelIrAst.TTask x -> schema_param_edges schemas src x
    | KeelIrAst.TNominal (_, xs) ->
      let rec go = function
      | [] -> []
      | x :: r -> app (schema_param_edges schemas src x) (go r)
      in go xs
    | KeelIrAst.TFn (_, ps, r, _) ->
      app (schema_param_edges schemas src r)
        (let rec go = function
         | [] -> []
         | x :: r0 -> app (schema_param_edges schemas src x) (go r0)
         in go ps)
    | KeelIrAst.TScopedMut x -> schema_param_edges schemas src x
    | KeelIrAst.TScopedView (_, xs) ->
      let rec go = function
      | [] -> []
      | x :: r -> app (schema_param_edges schemas src x) (go r)
      in go xs
    | KeelIrAst.TScopedFn (ps, r, _) ->
      app (schema_param_edges schemas src r)
        (let rec go = function
         | [] -> []
         | x :: r0 -> app (schema_param_edges schemas src x) (go r0)
         in go ps)
    | KeelIrAst.TCell x -> schema_param_edges schemas src x
    | KeelIrAst.TEvidence _ -> []
  in
  app direct sub0

(** val flow_adj : flow_edge list -> flow_node -> flow_node list **)

let flow_adj edges cur =
  concat
    (map (fun e -> if flow_node_eqb (fst e) cur then (snd e) :: [] else [])
      edges)

(** val flow_reaches :
    int -> flow_edge list -> flow_node list -> flow_node -> flow_node -> bool **)

let rec flow_reaches fuel edges seen start cur =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> false)
    (fun fuel' ->
    if flow_node_eqb cur start
    then true
    else if flow_node_mem cur seen
         then false
         else existsb (flow_reaches fuel' edges (cur :: seen) start)
                (flow_adj edges cur))
    fuel

(** val check_flow_finite : (flow_edge * bool) list -> bool **)

let check_flow_finite tagged_edges =
  let edges = map fst tagged_edges in
  let growing = map fst (filter snd tagged_edges) in
  let fuel = Stdlib.Int.succ (add (length edges) (length growing)) in
  forallb (fun pat ->
    let (s, e) = pat in negb (flow_reaches fuel edges [] s e)) growing

(** val check_unique_fields :
    KeelIrAst.ir_field list -> (char list, unit) sum **)

let check_unique_fields fs =
  check_cond (nodup_str (map (fun i -> i.KeelIrAst.fld_name) fs))
    ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('f'::('i'::('e'::('l'::('d'::[]))))))))))))))))))))))

(** val check_schema_entry :
    (char list * KeelIrAst.ir_schema) list ->
    (char list * KeelIrAst.ir_schema) -> (char list, unit) sum **)

let check_schema_entry schemas = function
| (_, sch) ->
  let ps = schema_params sch in
  bind_res
    (check_cond (nodup_str ps)
      ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('t'::('y'::('p'::('e'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[]))))))))))))))))))))))))))))))))
    (fun _ ->
    bind_res
      (match sch with
       | KeelIrAst.SPoly (_, body) ->
         (match body with
          | KeelIrAst.SPoly (_, _) ->
            Inl
              ('n'::('e'::('s'::('t'::('e'::('d'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('b'::('i'::('n'::('d'::('e'::('r'::[]))))))))))))))))))))
          | _ -> Inr ())
       | _ -> Inr ())
      (fun _ ->
      bind_res
        (match schema_body sch with
         | KeelIrAst.SRecord fs -> check_unique_fields fs
         | KeelIrAst.SClass fs -> check_unique_fields fs
         | KeelIrAst.SEnum cs ->
           bind_res
             (check_cond (nodup_str (map fst cs))
               ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('e'::('n'::('u'::('m'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::[])))))))))))))))))))))))
             (fun _ -> check_all (fun c -> check_unique_fields (snd c)) cs)
         | KeelIrAst.SPoly (_, _) ->
           Inl
             ('n'::('e'::('s'::('t'::('e'::('d'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('b'::('i'::('n'::('d'::('e'::('r'::[])))))))))))))))))))))
        (fun _ ->
        let fs = schema_fields sch in
        check_all (fun f ->
          bind_res
            (check_cond (KeelIrAst.storable_ty f.KeelIrAst.fld_ty)
              ('s'::('c'::('o'::('p'::('e'::('d'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::[])))))))))))))))))))))))
            (fun _ ->
            bind_res
              (check_cond (str_subb (ty_vars_of f.KeelIrAst.fld_ty) ps)
                ('u'::('n'::('b'::('o'::('u'::('n'::('d'::(' '::('t'::('y'::('p'::('e'::(' '::('v'::('a'::('r'::('i'::('a'::('b'::('l'::('e'::(' '::('i'::('n'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::[]))))))))))))))))))))))))))))))))
              (fun _ ->
              check_cond (wf_ty_in schemas false f.KeelIrAst.fld_ty)
                ('i'::('l'::('l'::('-'::('f'::('o'::('r'::('m'::('e'::('d'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('t'::('y'::('p'::('e'::(' '::('i'::('n'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::[]))))))))))))))))))))))))))))))))))
          fs)))

(** val wf_ty_caps_aux :
    int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list
    -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> (char list, unit) sum **)

let rec wf_ty_caps_aux fuel schemas fns seen t =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Inl
    ('c'::('a'::('p'::('a'::('b'::('i'::('l'::('i'::('t'::('y'::(' '::('c'::('h'::('e'::('c'::('k'::(' '::('f'::('u'::('e'::('l'::(' '::('e'::('x'::('h'::('a'::('u'::('s'::('t'::('e'::('d'::[]))))))))))))))))))))))))))))))))
    (fun fuel' ->
    match t with
    | KeelIrAst.TOption x -> wf_ty_caps_aux fuel' schemas fns seen x
    | KeelIrAst.TResult (a, b) ->
      bind_res (wf_ty_caps_aux fuel' schemas fns seen a) (fun _ ->
        wf_ty_caps_aux fuel' schemas fns seen b)
    | KeelIrAst.TTuple xs ->
      check_all (wf_ty_caps_aux fuel' schemas fns seen) xs
    | KeelIrAst.TList x -> wf_ty_caps_aux fuel' schemas fns seen x
    | KeelIrAst.TSet k ->
      bind_res (require_cap schemas fns CapData k) (fun _ ->
        bind_res (require_cap schemas fns CapKey k) (fun _ ->
          wf_ty_caps_aux fuel' schemas fns seen k))
    | KeelIrAst.TMap (k, v) ->
      bind_res (require_cap schemas fns CapData k) (fun _ ->
        bind_res (require_cap schemas fns CapKey k) (fun _ ->
          bind_res (wf_ty_caps_aux fuel' schemas fns seen k) (fun _ ->
            wf_ty_caps_aux fuel' schemas fns seen v)))
    | KeelIrAst.TMutList x -> wf_ty_caps_aux fuel' schemas fns seen x
    | KeelIrAst.TMutSet k ->
      bind_res (require_cap schemas fns CapData k) (fun _ ->
        bind_res (require_cap schemas fns CapKey k) (fun _ ->
          wf_ty_caps_aux fuel' schemas fns seen k))
    | KeelIrAst.TMutMap (k, v) ->
      bind_res (require_cap schemas fns CapData k) (fun _ ->
        bind_res (require_cap schemas fns CapKey k) (fun _ ->
          bind_res (wf_ty_caps_aux fuel' schemas fns seen k) (fun _ ->
            wf_ty_caps_aux fuel' schemas fns seen v)))
    | KeelIrAst.TAtomic x -> wf_ty_caps_aux fuel' schemas fns seen x
    | KeelIrAst.TMutex x ->
      bind_res (require_cap schemas fns CapSend x) (fun _ ->
        wf_ty_caps_aux fuel' schemas fns seen x)
    | KeelIrAst.TChannel x ->
      bind_res (require_cap schemas fns CapSend x) (fun _ ->
        wf_ty_caps_aux fuel' schemas fns seen x)
    | KeelIrAst.TTask x ->
      bind_res (require_cap schemas fns CapSend x) (fun _ ->
        wf_ty_caps_aux fuel' schemas fns seen x)
    | KeelIrAst.TNominal (n, ts) ->
      bind_res (check_all (wf_ty_caps_aux fuel' schemas fns seen) ts)
        (fun _ ->
        if (||) (ty_mem t seen) ((=) (length ts) 0)
        then Inr ()
        else (match instantiate_schema schemas n ts with
              | Some s ->
                check_all (fun f ->
                  wf_ty_caps_aux fuel' schemas fns (t :: seen)
                    f.KeelIrAst.fld_ty)
                  (schema_fields s)
              | None ->
                Inl
                  ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('i'::('n'::(' '::('c'::('a'::('p'::('a'::('b'::('i'::('l'::('i'::('t'::('y'::(' '::('c'::('h'::('e'::('c'::('k'::[])))))))))))))))))))))))))))))))))))))
    | KeelIrAst.TFn (_, ps, r, _) ->
      bind_res (check_all (wf_ty_caps_aux fuel' schemas fns seen) ps)
        (fun _ -> wf_ty_caps_aux fuel' schemas fns seen r)
    | KeelIrAst.TScopedMut x -> wf_ty_caps_aux fuel' schemas fns seen x
    | KeelIrAst.TScopedView (name, args) ->
      (match args with
       | [] -> Inr ()
       | x :: l ->
         (match l with
          | [] ->
            if KeelIrAst.str_eqb name
                 ('M'::('u'::('t'::('e'::('x'::('G'::('u'::('a'::('r'::('d'::[]))))))))))
            then bind_res (require_cap schemas fns CapSend x) (fun _ ->
                   wf_ty_caps_aux fuel' schemas fns seen x)
            else Inr ()
          | _ :: _ -> Inr ()))
    | KeelIrAst.TScopedFn (ps, r, _) ->
      bind_res (check_all (wf_ty_caps_aux fuel' schemas fns seen) ps)
        (fun _ -> wf_ty_caps_aux fuel' schemas fns seen r)
    | KeelIrAst.TCell x -> wf_ty_caps_aux fuel' schemas fns seen x
    | _ -> Inr ())
    fuel

(** val wf_ty_caps :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty -> (char list, unit) sum **)

let wf_ty_caps schemas fns t =
  wf_ty_caps_aux (Stdlib.Int.succ
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))))))))))))))))))))))))))))))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0)))) (length schemas))))
    schemas fns [] t

(** val check_schemas :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    (char list, unit) sum **)

let check_schemas schemas fns =
  bind_res (check_all (check_schema_entry schemas) schemas) (fun _ ->
    let edges =
      concat
        (map (fun pat ->
          let (name, sch) = pat in
          concat
            (map (fun f ->
              schema_param_edges schemas name f.KeelIrAst.fld_ty)
              (schema_fields sch)))
          schemas)
    in
    bind_res
      (check_cond (check_flow_finite edges)
        ('e'::('x'::('p'::('a'::('n'::('d'::('i'::('n'::('g'::(' '::('g'::('e'::('n'::('e'::('r'::('i'::('c'::(' '::('r'::('e'::('c'::('u'::('r'::('s'::('i'::('o'::('n'::(' '::('i'::('n'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::[]))))))))))))))))))))))))))))))))))))))
      (fun _ ->
      check_all (fun pat ->
        let (name, sch) = pat in
        let self = KeelIrAst.TNominal (name,
          (map (fun x -> KeelIrAst.TVar x) (schema_params sch)))
        in
        check_all (fun f ->
          wf_ty_caps_aux (Stdlib.Int.succ
            (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ
              0))))))))))))))))))))))))))))))))
              (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ 0)))) (length schemas))))
            schemas fns (self :: []) f.KeelIrAst.fld_ty)
          (schema_fields sch))
        schemas))

type tag_facts = (KeelIrAst.value_id * char list list) list

(** val tag_lookup :
    KeelIrAst.value_id -> tag_facts -> char list list option **)

let tag_lookup =
  assoc_nat

(** val tag_remove : KeelIrAst.value_id -> tag_facts -> tag_facts **)

let rec tag_remove id = function
| [] -> []
| p :: rest ->
  let (k, v) = p in
  if (=) k id then tag_remove id rest else (k, v) :: (tag_remove id rest)

(** val tag_assign :
    tag_facts -> KeelIrAst.value_id -> char list list option -> tag_facts **)

let tag_assign m id ts =
  let m' = tag_remove id m in
  (match ts with
   | Some xs -> (id, xs) :: m'
   | None -> m')

(** val tag_restrict :
    tag_facts -> KeelIrAst.value_id -> char list list -> tag_facts **)

let tag_restrict m id allowed =
  let possible =
    match tag_lookup id m with
    | Some old -> filter (fun t -> KeelIrAst.str_mem t old) allowed
    | None -> allowed
  in
  tag_assign m id (Some possible)

(** val tag_merge : tag_facts -> tag_facts -> tag_facts **)

let tag_merge a b =
  concat
    (map (fun pat ->
      let (k, ts1) = pat in
      (match tag_lookup k b with
       | Some ts2 -> (k, (str_union ts1 ts2)) :: []
       | None -> []))
      a)

(** val tag_facts_eqb : tag_facts -> tag_facts -> bool **)

let tag_facts_eqb a b =
  (&&)
    (forallb (fun pat ->
      let (k, ts1) = pat in
      (match tag_lookup k b with
       | Some ts2 -> str_set_eqb ts1 ts2
       | None -> false))
      a)
    (forallb (fun pat ->
      let (k, _) = pat in
      (match tag_lookup k a with
       | Some _ -> true
       | None -> false))
      b)

(** val tag_edge :
    tag_facts -> KeelIrAst.ir_param list -> KeelIrAst.value_id list ->
    tag_facts **)

let tag_edge m params args =
  fold_left (fun acc pat ->
    let (p, arg) = pat in tag_assign acc (fst p) (tag_lookup arg m))
    (combine params args) m

(** val tag_except : char list list -> char list list -> char list list **)

let tag_except all remove =
  filter (fun t -> negb (KeelIrAst.str_mem t remove)) all

(** val tag_cases :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> char list
    list option **)

let tag_cases schemas ty =
  match variants_of_ty schemas ty with
  | Some vs -> Some (map fst vs)
  | None -> None

(** val check_payload_refined :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> tag_facts ->
    KeelIrAst.value_id -> int -> KeelIrAst.ir_ty -> (char list, unit) sum **)

let check_payload_refined schemas ty facts scrut idx res =
  match variants_of_ty schemas ty with
  | Some vs ->
    check_all (fun pat ->
      let (tag, flds) = pat in
      let possible =
        match tag_lookup scrut facts with
        | Some ts -> KeelIrAst.str_mem tag ts
        | None -> true
      in
      if possible
      then (match nth_error flds idx with
            | Some ft ->
              check_cond (KeelIrAst.ir_ty_fits ft res)
                ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('p'::('r'::('o'::('j'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))
            | None ->
              Inl
                ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('p'::('r'::('o'::('j'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('u'::('t'::(' '::('o'::('f'::(' '::('b'::('o'::('u'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))))))))))
      else Inr ()) vs
  | None ->
    Inl
      ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[])))))))))))))))))))))))))))))))))

(** val switch_tags_exhaustive :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> char list
    list -> bool **)

let switch_tags_exhaustive schemas ty case_tags =
  match tag_cases schemas ty with
  | Some all -> str_subb all case_tags
  | None -> false

(** val rune_p256 : int **)

let rune_p256 =
  Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))))))))))))))

(** val rune_p4096 : int **)

let rune_p4096 =
  Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))) rune_p256

(** val rune_p65536 : int **)

let rune_p65536 =
  Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))) rune_p4096

(** val rune_max_cp : int **)

let rune_max_cp =
  Nat.sub
    (Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))))))))) rune_p65536)
    (Stdlib.Int.succ 0)

(** val rune_surr_lo : int **)

let rune_surr_lo =
  Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    rune_p256

(** val rune_surr_hi : int **)

let rune_surr_hi =
  Nat.sub
    (Nat.mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ
      0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      rune_p256)
    (Stdlib.Int.succ 0)

(** val is_valid_rune_cp : int -> bool **)

let is_valid_rune_cp cp =
  (&&) ((<=) cp rune_max_cp)
    ((||) (Nat.ltb cp rune_surr_lo) (Nat.ltb rune_surr_hi cp))

(** val is_number_ty : KeelIrAst.ir_ty -> bool **)

let is_number_ty t =
  (||) (KeelIrAst.ir_ty_eqb t KeelIrAst.TInt)
    (KeelIrAst.ir_ty_eqb t KeelIrAst.TFloat)

(** val callback_sig :
    KeelIrAst.ir_ty -> ((KeelIrAst.ir_ty list * KeelIrAst.ir_ty) * char list
    list) option **)

let callback_sig = function
| KeelIrAst.TFn (_, ps, r, es) -> Some ((ps, r), es)
| KeelIrAst.TScopedFn (ps, r, es) -> Some ((ps, r), es)
| _ -> None

(** val check_may_suspend_effs : char list list -> char list list -> bool **)

let check_may_suspend_effs eff_params es =
  existsb (fun e ->
    (||) (KeelIrAst.str_eqb e ('A'::('s'::('y'::('n'::('c'::[]))))))
      (KeelIrAst.str_mem e eff_params))
    es

(** val lookup_builtin_io :
    char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option **)

let lookup_builtin_io op =
  let sr = KeelIrAst.TResult (KeelIrAst.TString, KeelIrAst.TString) in
  let ur = KeelIrAst.TResult (KeelIrAst.TUnit, KeelIrAst.TString) in
  let br = KeelIrAst.TResult (KeelIrAst.TBytes, KeelIrAst.TString) in
  let opt = KeelIrAst.TResult ((KeelIrAst.TOption KeelIrAst.TString),
    KeelIrAst.TString)
  in
  let proc = KeelIrAst.TResult ((KeelIrAst.TTuple
    (KeelIrAst.TInt :: (KeelIrAst.TBytes :: (KeelIrAst.TBytes :: [])))),
    KeelIrAst.TString)
  in
  if KeelIrAst.str_eqb op
       ('r'::('e'::('a'::('d'::('_'::('f'::('i'::('l'::('e'::[])))))))))
  then Some ((KeelIrAst.TString :: []), sr)
  else if KeelIrAst.str_eqb op
            ('r'::('e'::('a'::('l'::('p'::('a'::('t'::('h'::[]))))))))
       then Some ((KeelIrAst.TString :: []), sr)
       else if KeelIrAst.str_eqb op
                 ('r'::('e'::('a'::('d'::('_'::('f'::('i'::('l'::('e'::('_'::('b'::('y'::('t'::('e'::('s'::[])))))))))))))))
            then Some ((KeelIrAst.TString :: []), br)
            else if KeelIrAst.str_eqb op
                      ('w'::('r'::('i'::('t'::('e'::('_'::('f'::('i'::('l'::('e'::('_'::('b'::('y'::('t'::('e'::('s'::[]))))))))))))))))
                 then Some ((KeelIrAst.TString :: (KeelIrAst.TBytes :: [])),
                        ur)
                 else if KeelIrAst.str_eqb op
                           ('c'::('r'::('e'::('a'::('t'::('e'::('_'::('f'::('i'::('l'::('e'::('_'::('e'::('x'::('c'::('l'::[]))))))))))))))))
                      then Some
                             ((KeelIrAst.TString :: (KeelIrAst.TBytes :: [])),
                             ur)
                      else if KeelIrAst.str_eqb op
                                ('w'::('r'::('i'::('t'::('e'::('_'::('f'::('i'::('l'::('e'::[]))))))))))
                           then Some
                                  ((KeelIrAst.TString :: (KeelIrAst.TString :: [])),
                                  ur)
                           else if KeelIrAst.str_eqb op
                                     ('p'::('r'::('i'::('n'::('t'::('l'::('n'::[])))))))
                                then Some ((KeelIrAst.TString :: []), ur)
                                else if KeelIrAst.str_eqb op
                                          ('e'::('p'::('r'::('i'::('n'::('t'::('l'::('n'::[]))))))))
                                     then Some ((KeelIrAst.TString :: []), ur)
                                     else if KeelIrAst.str_eqb op
                                               ('r'::('e'::('a'::('d'::('_'::('s'::('t'::('d'::('i'::('n'::[]))))))))))
                                          then Some ([], sr)
                                          else if KeelIrAst.str_eqb op
                                                    ('r'::('e'::('a'::('d'::('_'::('s'::('t'::('d'::('i'::('n'::('_'::('l'::('i'::('n'::('e'::[])))))))))))))))
                                               then Some ([], opt)
                                               else if KeelIrAst.str_eqb op
                                                         ('r'::('e'::('a'::('d'::('_'::('s'::('t'::('d'::('i'::('n'::('_'::('b'::('y'::('t'::('e'::('s'::[]))))))))))))))))
                                                    then Some
                                                           ((KeelIrAst.TInt :: []),
                                                           br)
                                                    else if KeelIrAst.str_eqb
                                                              op
                                                              ('w'::('r'::('i'::('t'::('e'::('_'::('s'::('t'::('d'::('o'::('u'::('t'::('_'::('b'::('y'::('t'::('e'::('s'::[]))))))))))))))))))
                                                         then Some
                                                                ((KeelIrAst.TBytes :: []),
                                                                ur)
                                                         else if KeelIrAst.str_eqb
                                                                   op
                                                                   ('g'::('e'::('t'::('_'::('e'::('n'::('v'::[])))))))
                                                              then Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    opt)
                                                              else if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('a'::('l'::('l'::('_'::('e'::('n'::('v'::[])))))))
                                                                   then 
                                                                    Some ([],
                                                                    (KeelIrAst.TResult
                                                                    ((KeelIrAst.TList
                                                                    (KeelIrAst.TTuple
                                                                    (KeelIrAst.TString :: (KeelIrAst.TString :: [])))),
                                                                    KeelIrAst.TString)))
                                                                   else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('c'::('u'::('r'::('r'::('e'::('n'::('t'::('_'::('d'::('i'::('r'::[])))))))))))
                                                                    then 
                                                                    Some ([],
                                                                    sr)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('e'::('x'::('e'::('c'::('u'::('t'::('a'::('b'::('l'::('e'::('_'::('p'::('a'::('t'::('h'::[])))))))))))))))
                                                                    then 
                                                                    Some ([],
                                                                    sr)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('p'::('l'::('a'::('t'::('f'::('o'::('r'::('m'::[]))))))))
                                                                    then 
                                                                    Some ([],
                                                                    (KeelIrAst.TTuple
                                                                    (KeelIrAst.TString :: (KeelIrAst.TString :: []))))
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('p'::('i'::('d'::[])))
                                                                    then 
                                                                    Some ([],
                                                                    KeelIrAst.TInt)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('m'::('o'::('n'::('o'::('t'::('o'::('n'::('i'::('c'::('_'::('n'::('s'::[]))))))))))))
                                                                    then 
                                                                    Some ([],
                                                                    KeelIrAst.TInt)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('e'::('a'::('d'::('_'::('d'::('i'::('r'::[]))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    (KeelIrAst.TResult
                                                                    ((KeelIrAst.TList
                                                                    KeelIrAst.TString),
                                                                    KeelIrAst.TString)))
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('c'::('r'::('e'::('a'::('t'::('e'::('_'::('d'::('i'::('r'::[]))))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    ur)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('e'::('m'::('o'::('v'::('e'::('_'::('d'::('i'::('r'::[]))))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    ur)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('e'::('m'::('o'::('v'::('e'::('_'::('f'::('i'::('l'::('e'::[])))))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    ur)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('e'::('n'::('a'::('m'::('e'::[]))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: (KeelIrAst.TString :: [])),
                                                                    ur)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('m'::('e'::('t'::('a'::('d'::('a'::('t'::('a'::[]))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: []),
                                                                    (KeelIrAst.TResult
                                                                    ((KeelIrAst.TTuple
                                                                    (KeelIrAst.TString :: (KeelIrAst.TInt :: []))),
                                                                    KeelIrAst.TString)))
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('u'::('n'::[])))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: ((KeelIrAst.TList
                                                                    KeelIrAst.TString) :: [])),
                                                                    proc)
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::[]))))))))
                                                                    then 
                                                                    Some
                                                                    ((KeelIrAst.TString :: ((KeelIrAst.TList
                                                                    KeelIrAst.TString) :: (KeelIrAst.TBytes :: ((KeelIrAst.TList
                                                                    (KeelIrAst.TTuple
                                                                    (KeelIrAst.TString :: ((KeelIrAst.TOption
                                                                    KeelIrAst.TString) :: [])))) :: ((KeelIrAst.TOption
                                                                    KeelIrAst.TString) :: (KeelIrAst.TInt :: [])))))),
                                                                    proc)
                                                                    else None

(** val lookup_builtin_net_sync :
    char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option **)

let lookup_builtin_net_sync op =
  let ur = KeelIrAst.TResult (KeelIrAst.TUnit, KeelIrAst.TString) in
  let addr = KeelIrAst.TResult ((KeelIrAst.TTuple
    (KeelIrAst.TString :: (KeelIrAst.TInt :: []))), KeelIrAst.TString)
  in
  if KeelIrAst.str_eqb op ('c'::('l'::('o'::('s'::('e'::[])))))
  then Some ((KeelIrAst.TInt :: []), ur)
  else if KeelIrAst.str_eqb op
            ('s'::('h'::('u'::('t'::('d'::('o'::('w'::('n'::('_'::('w'::('r'::('i'::('t'::('e'::[]))))))))))))))
       then Some ((KeelIrAst.TInt :: []), ur)
       else if KeelIrAst.str_eqb op
                 ('l'::('o'::('c'::('a'::('l'::('_'::('a'::('d'::('d'::('r'::[]))))))))))
            then Some ((KeelIrAst.TInt :: []), addr)
            else if KeelIrAst.str_eqb op
                      ('p'::('e'::('e'::('r'::('_'::('a'::('d'::('d'::('r'::[])))))))))
                 then Some ((KeelIrAst.TInt :: []), addr)
                 else if KeelIrAst.str_eqb op
                           ('t'::('c'::('p'::('_'::('s'::('e'::('t'::('_'::('n'::('o'::('d'::('e'::('l'::('a'::('y'::[])))))))))))))))
                      then Some ((KeelIrAst.TInt :: (KeelIrAst.TBool :: [])),
                             ur)
                      else None

(** val lookup_builtin_net_async :
    char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option **)

let lookup_builtin_net_async op =
  let ir = KeelIrAst.TResult (KeelIrAst.TInt, KeelIrAst.TString) in
  if KeelIrAst.str_eqb op
       ('t'::('c'::('p'::('_'::('l'::('i'::('s'::('t'::('e'::('n'::[]))))))))))
  then Some ((KeelIrAst.TString :: (KeelIrAst.TInt :: [])), ir)
  else if KeelIrAst.str_eqb op
            ('t'::('c'::('p'::('_'::('a'::('c'::('c'::('e'::('p'::('t'::[]))))))))))
       then Some ((KeelIrAst.TInt :: []), (KeelIrAst.TResult
              ((KeelIrAst.TTuple
              (KeelIrAst.TInt :: (KeelIrAst.TString :: (KeelIrAst.TInt :: [])))),
              KeelIrAst.TString)))
       else if KeelIrAst.str_eqb op
                 ('t'::('c'::('p'::('_'::('c'::('o'::('n'::('n'::('e'::('c'::('t'::[])))))))))))
            then Some ((KeelIrAst.TString :: (KeelIrAst.TInt :: [])), ir)
            else if KeelIrAst.str_eqb op
                      ('t'::('c'::('p'::('_'::('r'::('e'::('a'::('d'::[]))))))))
                 then Some ((KeelIrAst.TInt :: (KeelIrAst.TInt :: [])),
                        (KeelIrAst.TResult (KeelIrAst.TBytes,
                        KeelIrAst.TString)))
                 else if KeelIrAst.str_eqb op
                           ('t'::('c'::('p'::('_'::('w'::('r'::('i'::('t'::('e'::[])))))))))
                      then Some
                             ((KeelIrAst.TInt :: (KeelIrAst.TBytes :: [])),
                             ir)
                      else if KeelIrAst.str_eqb op
                                ('s'::('l'::('e'::('e'::('p'::('_'::('m'::('s'::[]))))))))
                           then Some ((KeelIrAst.TInt :: []),
                                  (KeelIrAst.TResult (KeelIrAst.TUnit,
                                  KeelIrAst.TString)))
                           else None

(** val strip_net_prefix : char list -> char list option **)

let strip_net_prefix = function
| [] -> None
| a::s ->
  (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
    (fun b b0 b1 b2 b3 b4 b5 b6 ->
    if b
    then None
    else if b0
         then if b1
              then if b2
                   then if b3
                        then None
                        else if b4
                             then if b5
                                  then if b6
                                       then None
                                       else (match s with
                                             | [] -> None
                                             | a0::s0 ->
                                               (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                 (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                 if b7
                                                 then if b8
                                                      then None
                                                      else if b9
                                                           then if b10
                                                                then None
                                                                else 
                                                                  if b11
                                                                  then None
                                                                  else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then None
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    None
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then None
                                                                    else 
                                                                    if b16
                                                                    then None
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then None
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then None
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    None
                                                                    | a2::rest ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    if b28
                                                                    then None
                                                                    else 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then None
                                                                    else 
                                                                    Some rest
                                                                    else None
                                                                    else None
                                                                    else None
                                                                    else None
                                                                    else None
                                                                    else None)
                                                                    a2)
                                                                    else None
                                                                    else None
                                                                    else None
                                                                    else None)
                                                                    a1)
                                                                    else None
                                                                    else None
                                                           else None
                                                 else None)
                                                 a0)
                                  else None
                             else None
                   else None
              else None
         else None)
    a

(** val check_sync_io_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_sync_io_op op args =
  if KeelIrAst.str_eqb op
       ('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::[])))))))))
  then (match args with
        | [] ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))
        | i :: l ->
          (match i with
           | KeelIrAst.TString ->
             (match l with
              | [] ->
                Inr (KeelIrAst.TResult (KeelIrAst.TInt, KeelIrAst.TString))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))
           | _ ->
             Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))
  else if KeelIrAst.str_eqb op
            ('f'::('i'::('l'::('e'::('_'::('u'::('n'::('l'::('o'::('c'::('k'::[])))))))))))
       then (match args with
             | [] ->
               Inl
                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('u'::('n'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))
             | i :: l ->
               (match i with
                | KeelIrAst.TInt ->
                  (match l with
                   | [] ->
                     Inr (KeelIrAst.TResult (KeelIrAst.TUnit,
                       KeelIrAst.TString))
                   | _ :: _ ->
                     Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('u'::('n'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))))
                | _ ->
                  Inl
                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('f'::('i'::('l'::('e'::('_'::('u'::('n'::('l'::('o'::('c'::('k'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))))
       else if KeelIrAst.str_eqb op ('r'::('u'::('n'::[])))
            then (match args with
                  | [] ->
                    Inl
                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
                  | i :: l ->
                    (match i with
                     | KeelIrAst.TString ->
                       (match l with
                        | [] ->
                          Inl
                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
                        | a1 :: l0 ->
                          (match l0 with
                           | [] ->
                             if KeelIrAst.ir_ty_fits a1 (KeelIrAst.TList
                                  KeelIrAst.TString)
                             then Inr (KeelIrAst.TResult ((KeelIrAst.TTuple
                                    (KeelIrAst.TInt :: (KeelIrAst.TBytes :: (KeelIrAst.TBytes :: [])))),
                                    KeelIrAst.TString))
                             else Inl
                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
                           | _ :: _ ->
                             Inl
                               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                     | _ ->
                       Inl
                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
            else if KeelIrAst.str_eqb op
                      ('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::[]))))))))
                 then (match args with
                       | [] ->
                         Inl
                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                       | i :: l ->
                         (match i with
                          | KeelIrAst.TString ->
                            (match l with
                             | [] ->
                               Inl
                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                             | a1 :: l0 ->
                               (match l0 with
                                | [] ->
                                  Inl
                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                                | i0 :: l1 ->
                                  (match i0 with
                                   | KeelIrAst.TBytes ->
                                     (match l1 with
                                      | [] ->
                                        Inl
                                          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                                      | a3 :: l2 ->
                                        (match l2 with
                                         | [] ->
                                           Inl
                                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                                         | a4 :: l3 ->
                                           (match l3 with
                                            | [] ->
                                              Inl
                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                                            | i1 :: l4 ->
                                              (match i1 with
                                               | KeelIrAst.TInt ->
                                                 (match l4 with
                                                  | [] ->
                                                    if (&&)
                                                         (KeelIrAst.ir_ty_fits
                                                           a1
                                                           (KeelIrAst.TList
                                                           KeelIrAst.TString))
                                                         ((&&)
                                                           (KeelIrAst.ir_ty_fits
                                                             a3
                                                             (KeelIrAst.TList
                                                             (KeelIrAst.TTuple
                                                             (KeelIrAst.TString :: ((KeelIrAst.TOption
                                                             KeelIrAst.TString) :: [])))))
                                                           (KeelIrAst.ir_ty_fits
                                                             a4
                                                             (KeelIrAst.TOption
                                                             KeelIrAst.TString)))
                                                    then Inr
                                                           (KeelIrAst.TResult
                                                           ((KeelIrAst.TTuple
                                                           (KeelIrAst.TInt :: (KeelIrAst.TBytes :: (KeelIrAst.TBytes :: [])))),
                                                           KeelIrAst.TString))
                                                    else Inl
                                                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))
                                                  | _ :: _ ->
                                                    Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))
                                               | _ ->
                                                 Inl
                                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))))
                                   | _ ->
                                     Inl
                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))
                          | _ ->
                            Inl
                              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('r'::('u'::('n'::('_'::('w'::('i'::('t'::('h'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))
                 else let sig0 =
                        match strip_net_prefix op with
                        | Some name -> lookup_builtin_net_sync name
                        | None -> lookup_builtin_io op
                      in
                      (match sig0 with
                       | Some p ->
                         let (ps, ret) = p in
                         if ty_list_eqb args ps
                         then Inr ret
                         else Inl
                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('I'::('O'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::(' '::('t'::('y'::('p'::('e'::('s'::[])))))))))))))))))))))))))))))))))))
                       | None ->
                         Inl
                           ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('s'::('y'::('n'::('c'::(' '::('I'::('O'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))

(** val check_async_io_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_async_io_op op args =
  match lookup_builtin_net_async op with
  | Some p ->
    let (ps, ret) = p in
    if ty_list_eqb args ps
    then Inr ret
    else Inl
           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('s'::('y'::('n'::('c'::('I'::('o'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::(' '::('t'::('y'::('p'::('e'::('s'::[]))))))))))))))))))))))))))))))))))))))))
  | None ->
    Inl
      ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('A'::('s'::('y'::('n'::('c'::('I'::('o'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))

(** val check_int_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_int_op op = function
| [] ->
  Inl
    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::(' '::('a'::('r'::('i'::('t'::('y'::[])))))))))))))))))))))))))))))))
| a :: l ->
  (match l with
   | [] ->
     if (&&) (is_number_ty a)
          (KeelIrAst.str_eqb op
            ('t'::('o'::('_'::('s'::('t'::('r'::('i'::('n'::('g'::[]))))))))))
     then Inr KeelIrAst.TString
     else if (&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TFloat)
               ((||)
                 (KeelIrAst.str_eqb op
                   ('t'::('o'::('_'::('b'::('i'::('t'::('s'::[]))))))))
                 (KeelIrAst.str_eqb op
                   ('t'::('o'::('_'::('i'::('n'::('t'::[]))))))))
          then Inr KeelIrAst.TInt
          else if KeelIrAst.ir_ty_eqb a KeelIrAst.TInt
               then if KeelIrAst.str_eqb op
                         ('t'::('o'::('_'::('f'::('l'::('o'::('a'::('t'::[]))))))))
                    then Inr KeelIrAst.TFloat
                    else if KeelIrAst.str_eqb op
                              ('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('n'::('e'::('g'::[])))))))))))
                         then Inr (KeelIrAst.TOption KeelIrAst.TInt)
                         else if (||)
                                   (KeelIrAst.str_eqb op
                                     ('s'::('a'::('t'::('u'::('r'::('a'::('t'::('i'::('n'::('g'::('_'::('n'::('e'::('g'::[])))))))))))))))
                                   (KeelIrAst.str_eqb op
                                     ('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('n'::('e'::('g'::[])))))))))))))
                              then Inr KeelIrAst.TInt
                              else Inl
                                     ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('u'::('n'::('a'::('r'::('y'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))
               else Inl
                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('u'::('n'::('a'::('r'::('y'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))
   | b :: l0 ->
     (match l0 with
      | [] ->
        if (&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TInt)
             (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt)
        then if KeelIrAst.str_mem op
                  (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('a'::('d'::('d'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('s'::('u'::('b'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('m'::('u'::('l'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('d'::('i'::('v'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('r'::('e'::('m'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('s'::('h'::('l'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('s'::('h'::('r'::[]))))))))))) :: (('c'::('h'::('e'::('c'::('k'::('e'::('d'::('_'::('u'::('s'::('h'::('r'::[])))))))))))) :: []))))))))
             then Inr (KeelIrAst.TOption KeelIrAst.TInt)
             else if KeelIrAst.str_mem op
                       (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('a'::('d'::('d'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('s'::('u'::('b'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('m'::('u'::('l'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('d'::('i'::('v'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('r'::('e'::('m'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('s'::('h'::('l'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('s'::('h'::('r'::[])))))))))))) :: (('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('u'::('s'::('h'::('r'::[]))))))))))))) :: (('s'::('a'::('t'::('u'::('r'::('a'::('t'::('i'::('n'::('g'::('_'::('a'::('d'::('d'::[])))))))))))))) :: (('s'::('a'::('t'::('u'::('r'::('a'::('t'::('i'::('n'::('g'::('_'::('s'::('u'::('b'::[])))))))))))))) :: (('s'::('a'::('t'::('u'::('r'::('a'::('t'::('i'::('n'::('g'::('_'::('m'::('u'::('l'::[])))))))))))))) :: (('s'::('a'::('t'::('u'::('r'::('a'::('t'::('i'::('n'::('g'::('_'::('d'::('i'::('v'::[])))))))))))))) :: []))))))))))))
                  then Inr KeelIrAst.TInt
                  else Inl
                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
        else Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
      | _ :: _ ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('u'::('m'::('e'::('r'::('i'::('c'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::(' '::('a'::('r'::('i'::('t'::('y'::[])))))))))))))))))))))))))))))))))

(** val check_string_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_string_op op = function
| [] ->
  if KeelIrAst.str_eqb op ('e'::('m'::('p'::('t'::('y'::[])))))
  then Inr KeelIrAst.TBytes
  else Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('u'::('l'::('l'::('a'::('r'::('y'::(' '::('s'::('t'::('r'::('i'::('n'::('g'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
| a :: l ->
  (match l with
   | [] ->
     if KeelIrAst.str_eqb op ('s'::('h'::('o'::('w'::[]))))
     then if showable_ty a
          then Inr KeelIrAst.TString
          else Inl
                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('h'::('o'::('w'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))
     else if KeelIrAst.ir_ty_eqb a KeelIrAst.TString
          then if (||)
                    (KeelIrAst.str_eqb op
                      ('f'::('r'::('o'::('m'::('_'::('s'::('t'::('r'::('i'::('n'::('g'::[]))))))))))))
                    (KeelIrAst.str_eqb op
                      ('b'::('y'::('t'::('e'::('s'::[]))))))
               then Inr KeelIrAst.TBytes
               else if KeelIrAst.str_eqb op
                         ('b'::('y'::('t'::('e'::('_'::('l'::('e'::('n'::[]))))))))
                    then Inr KeelIrAst.TInt
                    else if KeelIrAst.str_eqb op
                              ('r'::('u'::('n'::('e'::('s'::[])))))
                         then Inr (KeelIrAst.TList KeelIrAst.TRune)
                         else if KeelIrAst.str_eqb op
                                   ('r'::('u'::('n'::('e'::('_'::('s'::('p'::('a'::('n'::('s'::[]))))))))))
                              then Inr (KeelIrAst.TList (KeelIrAst.TTuple
                                     (KeelIrAst.TRune :: (KeelIrAst.TInt :: (KeelIrAst.TInt :: [])))))
                              else Inl
                                     ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('t'::('r'::('i'::('n'::('g'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))
          else if KeelIrAst.ir_ty_eqb a KeelIrAst.TBytes
               then if KeelIrAst.str_eqb op
                         ('t'::('o'::('_'::('s'::('t'::('r'::('i'::('n'::('g'::[])))))))))
                    then Inr (KeelIrAst.TResult (KeelIrAst.TString,
                           KeelIrAst.TString))
                    else if KeelIrAst.str_eqb op ('l'::('e'::('n'::[])))
                         then Inr KeelIrAst.TInt
                         else Inl
                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('y'::('t'::('e'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))
               else Inl
                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('t'::('r'::('i'::('n'::('g'::('/'::('b'::('y'::('t'::('e'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))
   | b :: l0 ->
     (match l0 with
      | [] ->
        if (&&)
             (KeelIrAst.str_eqb op
               ('c'::('o'::('n'::('c'::('a'::('t'::[])))))))
             ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TString)
               (KeelIrAst.ir_ty_eqb b KeelIrAst.TString))
        then Inr KeelIrAst.TString
        else if (&&)
                  (KeelIrAst.str_eqb op
                    ('b'::('y'::('t'::('e'::('_'::('a'::('t'::[]))))))))
                  ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TBytes)
                    (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt))
             then Inr KeelIrAst.TInt
             else Inl
                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('s'::('t'::('r'::('i'::('n'::('g'::('/'::('b'::('y'::('t'::('e'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))))))))
      | _ :: _ ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('t'::('r'::('i'::('n'::('g'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::(' '::('a'::('r'::('i'::('t'::('y'::[]))))))))))))))))))))))))))))))))

(** val simd_info :
    char list ->
    ((((KeelIrAst.ir_ty * KeelIrAst.ir_ty) * int) * bool) * bool) option **)

let simd_info prefix =
  if KeelIrAst.str_eqb prefix ('u'::('8'::('x'::('1'::('6'::[])))))
  then Some ((((KeelIrAst.TU8x16, KeelIrAst.TInt), (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         0))))))))))))))))), true), true)
  else if KeelIrAst.str_eqb prefix ('i'::('3'::('2'::('x'::('4'::[])))))
       then Some ((((KeelIrAst.TI32x4, KeelIrAst.TInt), (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))),
              true), true)
       else if KeelIrAst.str_eqb prefix ('i'::('6'::('4'::('x'::('2'::[])))))
            then Some ((((KeelIrAst.TI64x2, KeelIrAst.TInt), (Stdlib.Int.succ
                   (Stdlib.Int.succ 0))), true), false)
            else if KeelIrAst.str_eqb prefix
                      ('f'::('6'::('4'::('x'::('2'::[])))))
                 then Some ((((KeelIrAst.TF64x2, KeelIrAst.TFloat),
                        (Stdlib.Int.succ (Stdlib.Int.succ 0))), false), false)
                 else None

(** val simd_split_aux :
    char list -> char list -> (char list * char list) option **)

let rec simd_split_aux acc = function
| [] -> None
| c::rest ->
  if (=) c '.'
  then Some (acc, rest)
  else simd_split_aux (append acc (c::[])) rest

(** val simd_split : char list -> (char list * char list) option **)

let simd_split op =
  simd_split_aux [] op

(** val check_simd_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_simd_op op args =
  match simd_split op with
  | Some p ->
    let (prefix, method0) = p in
    (match simd_info prefix with
     | Some p0 ->
       let (p1, has_sat) = p0 in
       let (p2, is_int) = p1 in
       let (p3, lanes) = p2 in
       let (vty, lane) = p3 in
       let n = length args in
       if (&&)
            (KeelIrAst.str_eqb method0 ('s'::('p'::('l'::('a'::('t'::[]))))))
            ((&&) ((=) n (Stdlib.Int.succ 0)) (ty_list_eqb args (lane :: [])))
       then Inr vty
       else if (&&)
                 (KeelIrAst.str_eqb method0
                   ('f'::('r'::('o'::('m'::('_'::('l'::('a'::('n'::('e'::('s'::[])))))))))))
                 ((&&) ((=) n lanes)
                   (forallb (KeelIrAst.ir_ty_eqb lane) args))
            then Inr vty
            else if (&&)
                      (KeelIrAst.str_eqb method0
                        ('l'::('o'::('a'::('d'::('_'::('b'::('y'::('t'::('e'::('s'::[])))))))))))
                      (ty_list_eqb args
                        (KeelIrAst.TBytes :: (KeelIrAst.TInt :: [])))
                 then Inr vty
                 else if (&&)
                           (KeelIrAst.str_eqb method0
                             ('l'::('o'::('a'::('d'::('_'::('s'::('l'::('i'::('c'::('e'::[])))))))))))
                           (ty_list_eqb args ((KeelIrAst.TScopedView
                             (('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::[]))))))))),
                             [])) :: (KeelIrAst.TInt :: [])))
                      then Inr vty
                      else if (&&)
                                (KeelIrAst.str_eqb method0
                                  ('f'::('r'::('o'::('m'::('_'::('b'::('i'::('t'::('s'::[]))))))))))
                                ((&&) (negb is_int)
                                  (ty_list_eqb args (KeelIrAst.TI64x2 :: [])))
                           then Inr KeelIrAst.TF64x2
                           else if (&&)
                                     (KeelIrAst.str_eqb method0
                                       ('e'::('x'::('t'::('r'::('a'::('c'::('t'::[]))))))))
                                     (ty_list_eqb args
                                       (vty :: (KeelIrAst.TInt :: [])))
                                then Inr lane
                                else if (&&)
                                          (KeelIrAst.str_eqb method0
                                            ('r'::('e'::('p'::('l'::('a'::('c'::('e'::[]))))))))
                                          (ty_list_eqb args
                                            (vty :: (KeelIrAst.TInt :: (lane :: []))))
                                     then Inr vty
                                     else if (&&)
                                               (KeelIrAst.str_eqb method0
                                                 ('t'::('o'::('_'::('b'::('y'::('t'::('e'::('s'::[])))))))))
                                               (ty_list_eqb args (vty :: []))
                                          then Inr KeelIrAst.TBytes
                                          else if (&&)
                                                    (KeelIrAst.str_eqb
                                                      method0
                                                      ('t'::('o'::('_'::('u'::('8'::('x'::('1'::('6'::[])))))))))
                                                    (ty_list_eqb args
                                                      (vty :: []))
                                               then Inr KeelIrAst.TU8x16
                                               else if (&&)
                                                         (KeelIrAst.str_eqb
                                                           method0
                                                           ('t'::('o'::('_'::('i'::('3'::('2'::('x'::('4'::[])))))))))
                                                         (ty_list_eqb args
                                                           (vty :: []))
                                                    then Inr KeelIrAst.TI32x4
                                                    else if (&&)
                                                              (KeelIrAst.str_eqb
                                                                method0
                                                                ('t'::('o'::('_'::('i'::('6'::('4'::('x'::('2'::[])))))))))
                                                              (ty_list_eqb
                                                                args
                                                                (vty :: []))
                                                         then Inr
                                                                KeelIrAst.TI64x2
                                                         else if (&&)
                                                                   (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('t'::('o'::('_'::('f'::('6'::('4'::('x'::('2'::[])))))))))
                                                                   (ty_list_eqb
                                                                    args
                                                                    (vty :: []))
                                                              then Inr
                                                                    KeelIrAst.TF64x2
                                                              else if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('t'::('o'::('_'::('b'::('i'::('t'::('s'::[]))))))))
                                                                    ((&&)
                                                                    (negb
                                                                    is_int)
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                   then 
                                                                    Inr
                                                                    KeelIrAst.TI64x2
                                                                   else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('n'::('o'::('t'::[]))))
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: []))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('b'::('i'::('t'::('s'::('e'::('l'::('e'::('c'::('t'::[]))))))))))
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: (vty :: (vty :: []))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('n'::('e'::('g'::[]))))
                                                                    ((&&)
                                                                    (negb
                                                                    (KeelIrAst.str_eqb
                                                                    prefix
                                                                    ('u'::('8'::('x'::('1'::('6'::[])))))))
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('w'::('r'::('a'::('p'::('p'::('i'::('n'::('g'::('_'::('s'::('u'::('m'::[])))))))))))))
                                                                    ((&&)
                                                                    is_int
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('u'::('m'::('_'::('u'::('6'::('4'::[]))))))))
                                                                    ((&&)
                                                                    (KeelIrAst.str_eqb
                                                                    prefix
                                                                    ('u'::('8'::('x'::('1'::('6'::[]))))))
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('u'::('m'::('_'::('i'::('6'::('4'::[]))))))))
                                                                    ((&&)
                                                                    (KeelIrAst.str_eqb
                                                                    prefix
                                                                    ('i'::('3'::('2'::('x'::('4'::[]))))))
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('d'::('i'::('v'::[]))))
                                                                    ((&&)
                                                                    (negb
                                                                    is_int)
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: (vty :: []))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('a'::('b'::('s'::[]))))
                                                                    ((&&)
                                                                    (negb
                                                                    is_int)
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('q'::('r'::('t'::[])))))
                                                                    ((&&)
                                                                    (negb
                                                                    is_int)
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('u'::('m'::[]))))
                                                                    ((&&)
                                                                    (negb
                                                                    is_int)
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: [])))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TFloat
                                                                    else 
                                                                    if 
                                                                    ty_list_eqb
                                                                    args
                                                                    (vty :: (vty :: []))
                                                                    then 
                                                                    if 
                                                                    KeelIrAst.str_mem
                                                                    method0
                                                                    (('a'::('n'::('d'::[]))) :: (('o'::('r'::[])) :: (('x'::('o'::('r'::[]))) :: (('a'::('d'::('d'::[]))) :: (('s'::('u'::('b'::[]))) :: (('m'::('u'::('l'::[]))) :: []))))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    has_sat
                                                                    ((||)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('a'::('t'::('_'::('a'::('d'::('d'::[]))))))))
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('a'::('t'::('_'::('s'::('u'::('b'::[])))))))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    ((||)
                                                                    has_sat
                                                                    (negb
                                                                    is_int))
                                                                    ((||)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('m'::('i'::('n'::[]))))
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('m'::('a'::('x'::[])))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    if 
                                                                    KeelIrAst.str_mem
                                                                    method0
                                                                    (('e'::('q'::('_'::('m'::('a'::('s'::('k'::[]))))))) :: (('l'::('t'::('_'::('m'::('a'::('s'::('k'::[]))))))) :: (('l'::('e'::('_'::('m'::('a'::('s'::('k'::[]))))))) :: (('g'::('t'::('_'::('m'::('a'::('s'::('k'::[]))))))) :: (('g'::('e'::('_'::('m'::('a'::('s'::('k'::[]))))))) :: [])))))
                                                                    then 
                                                                    Inr
                                                                    (if is_int
                                                                    then vty
                                                                    else 
                                                                    KeelIrAst.TI64x2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('I'::('M'::('D'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))
                                                                    else 
                                                                    if 
                                                                    (&&)
                                                                    is_int
                                                                    (ty_list_eqb
                                                                    args
                                                                    (vty :: (KeelIrAst.TInt :: [])))
                                                                    then 
                                                                    if 
                                                                    (||)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('h'::('l'::[]))))
                                                                    ((||)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('s'::('h'::('r'::[]))))
                                                                    ((&&)
                                                                    (KeelIrAst.str_eqb
                                                                    method0
                                                                    ('u'::('s'::('h'::('r'::[])))))
                                                                    (negb
                                                                    (KeelIrAst.str_eqb
                                                                    prefix
                                                                    ('u'::('8'::('x'::('1'::('6'::[])))))))))
                                                                    then 
                                                                    Inr vty
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('I'::('M'::('D'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('I'::('M'::('D'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))
     | None ->
       Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('I'::('M'::('D'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))
  | None ->
    Inl
      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('S'::('I'::('M'::('D'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))

(** val check_index_op :
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_index_op = function
| [] ->
  Inl
    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))
| i :: l ->
  (match i with
   | KeelIrAst.TBytes ->
     (match l with
      | [] ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))
      | i0 :: l0 ->
        (match i0 with
         | KeelIrAst.TInt ->
           (match l0 with
            | [] -> Inr KeelIrAst.TInt
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | KeelIrAst.TRange ->
           (match l0 with
            | [] -> Inr KeelIrAst.TBytes
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | _ ->
           Inl
             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))
   | KeelIrAst.TList x ->
     (match l with
      | [] ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))
      | i0 :: l0 ->
        (match i0 with
         | KeelIrAst.TInt ->
           (match l0 with
            | [] -> Inr x
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | KeelIrAst.TRange ->
           (match l0 with
            | [] -> Inr (KeelIrAst.TList x)
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | _ ->
           Inl
             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))
   | KeelIrAst.TMutList x ->
     (match l with
      | [] ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))
      | i0 :: l0 ->
        (match i0 with
         | KeelIrAst.TInt ->
           (match l0 with
            | [] -> Inr x
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | KeelIrAst.TRange ->
           (match l0 with
            | [] -> Inr (KeelIrAst.TMutList x)
            | _ :: _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))
         | _ ->
           Inl
             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))
   | _ ->
     Inl
       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))

(** val check_collection_new :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty)
    sum **)

let check_collection_new schemas fns res args =
  bind_res
    (check_cond ((=) (length args) 0)
      ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))))))))
    (fun _ ->
    match res with
    | KeelIrAst.TBytes -> Inr res
    | KeelIrAst.TList _ -> Inr res
    | KeelIrAst.TSet k ->
      bind_res (require_cap schemas fns CapKey k) (fun _ -> Inr res)
    | KeelIrAst.TMap (k, _) ->
      bind_res (require_cap schemas fns CapKey k) (fun _ -> Inr res)
    | KeelIrAst.TMutList _ -> Inr res
    | KeelIrAst.TMutSet k ->
      bind_res (require_cap schemas fns CapKey k) (fun _ -> Inr res)
    | KeelIrAst.TMutMap (k, _) ->
      bind_res (require_cap schemas fns CapKey k) (fun _ -> Inr res)
    | _ ->
      Inl
        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('t'::('y'::('p'::('e'::(' '::('i'::('n'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::('_'::('n'::('e'::('w'::[]))))))))))))))))))))))))))))))))))))))))))

(** val check_collection_op_on :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> bool -> bool ->
    (char list, KeelIrAst.ir_ty) sum **)

let check_collection_op_on schemas fns op args recv is_mut is_builder =
  match recv with
  | KeelIrAst.TBytes ->
    (match args with
     | [] ->
       Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))
     | _ :: l ->
       (match l with
        | [] ->
          if (&&) is_builder (KeelIrAst.str_eqb op ('l'::('e'::('n'::[]))))
          then Inr KeelIrAst.TInt
          else Inl
                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('y'::('t'::('e'::('s'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('o'::('p'::[]))))))))))))))))))))))))
        | a1 :: l0 ->
          (match l0 with
           | [] ->
             if is_builder
             then if (&&)
                       (KeelIrAst.str_eqb op
                         ('p'::('u'::('s'::('h'::('_'::('b'::('y'::('t'::('e'::[]))))))))))
                       (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TInt)
                  then Inr KeelIrAst.TUnit
                  else if (&&)
                            (KeelIrAst.str_eqb op
                              ('p'::('u'::('s'::('h'::('_'::('s'::('t'::('r'::('i'::('n'::('g'::[]))))))))))))
                            (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TString)
                       then Inr KeelIrAst.TUnit
                       else if (&&)
                                 (KeelIrAst.str_eqb op
                                   ('p'::('u'::('s'::('h'::('_'::('s'::('l'::('i'::('c'::('e'::[])))))))))))
                                 (KeelIrAst.ir_ty_eqb a1
                                   (KeelIrAst.TScopedView
                                   (('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::[]))))))))),
                                   [])))
                            then Inr KeelIrAst.TUnit
                            else Inl
                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('y'::('t'::('e'::('s'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('o'::('p'::[]))))))))))))))))))))))))
             else Inl
                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('y'::('t'::('e'::('s'::(' '::('o'::('p'::[]))))))))))))))))
           | a2 :: l1 ->
             (match l1 with
              | [] ->
                if (&&) is_builder
                     ((&&)
                       (KeelIrAst.str_eqb op
                         ('s'::('e'::('t'::('_'::('b'::('y'::('t'::('e'::[])))))))))
                       ((&&) (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TInt)
                         (KeelIrAst.ir_ty_eqb a2 KeelIrAst.TInt)))
                then Inr KeelIrAst.TUnit
                else Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('y'::('t'::('e'::('s'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('s'::('e'::('t'::('_'::('b'::('y'::('t'::('e'::(' '::('o'::('p'::[])))))))))))))))))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
  | KeelIrAst.TList t ->
    (match args with
     | [] ->
       Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))
     | _ :: l ->
       (match l with
        | [] ->
          if KeelIrAst.str_eqb op ('l'::('e'::('n'::[])))
          then Inr KeelIrAst.TInt
          else if (&&) is_mut (KeelIrAst.str_eqb op ('p'::('o'::('p'::[]))))
               then Inr (KeelIrAst.TOption t)
               else if (&&) is_mut
                         ((&&) (negb is_builder)
                           (KeelIrAst.str_eqb op
                             ('s'::('n'::('a'::('p'::('s'::('h'::('o'::('t'::[]))))))))))
                    then Inr (KeelIrAst.TList t)
                    else Inl
                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('l'::('i'::('s'::('t'::(' '::('o'::('p'::[])))))))))))))))
        | a1 :: l0 ->
          (match l0 with
           | [] ->
             if (&&) (KeelIrAst.str_eqb op ('g'::('e'::('t'::[]))))
                  (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TInt)
             then Inr (KeelIrAst.TOption t)
             else if (&&) is_mut
                       ((&&)
                         (KeelIrAst.str_eqb op ('p'::('u'::('s'::('h'::[])))))
                         (KeelIrAst.ir_ty_fits a1 t))
                  then Inr KeelIrAst.TUnit
                  else if (&&) (negb is_mut)
                            ((&&)
                              (KeelIrAst.str_eqb op
                                ('j'::('o'::('i'::('n'::[])))))
                              ((&&) (KeelIrAst.ir_ty_eqb t KeelIrAst.TString)
                                (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TString)))
                       then Inr KeelIrAst.TString
                       else if (&&) (negb is_mut)
                                 ((||)
                                   (KeelIrAst.str_eqb op
                                     ('m'::('a'::('p'::[]))))
                                   (KeelIrAst.str_eqb op
                                     ('f'::('o'::('r'::('_'::('e'::('a'::('c'::('h'::[]))))))))))
                            then (match callback_sig a1 with
                                  | Some p ->
                                    let (p1, _) = p in
                                    let (l1, ret) = p1 in
                                    (match l1 with
                                     | [] ->
                                       Inl
                                         ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))
                                     | p0 :: l2 ->
                                       (match l2 with
                                        | [] ->
                                          if KeelIrAst.ir_ty_fits t p0
                                          then if KeelIrAst.str_eqb op
                                                    ('m'::('a'::('p'::[])))
                                               then Inr (KeelIrAst.TList ret)
                                               else if KeelIrAst.ir_ty_fits
                                                         ret KeelIrAst.TUnit
                                                    then Inr KeelIrAst.TUnit
                                                    else Inl
                                                           ('f'::('o'::('r'::('_'::('e'::('a'::('c'::('h'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('m'::('u'::('s'::('t'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::(' '::('U'::('n'::('i'::('t'::[]))))))))))))))))))))))))))))))))))
                                          else Inl
                                                 ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('a'::('r'::('g'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))
                                        | _ :: _ ->
                                          Inl
                                            ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))
                                  | None ->
                                    Inl
                                      ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[])))))))))))))))))))))))))))))))))))))
                            else Inl
                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('l'::('i'::('s'::('t'::(' '::('o'::('p'::[])))))))))))))))
           | a2 :: l1 ->
             (match l1 with
              | [] ->
                if (&&) is_mut
                     ((&&) (KeelIrAst.str_eqb op ('s'::('e'::('t'::[]))))
                       ((&&) (KeelIrAst.ir_ty_eqb a1 KeelIrAst.TInt)
                         (KeelIrAst.ir_ty_fits a2 t)))
                then Inr KeelIrAst.TUnit
                else Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('l'::('i'::('s'::('t'::(' '::('s'::('e'::('t'::(' '::('o'::('p'::[])))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
  | KeelIrAst.TSet k ->
    (match args with
     | [] ->
       Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))
     | _ :: l ->
       (match l with
        | [] ->
          bind_res (require_cap schemas fns CapKey k) (fun _ ->
            if KeelIrAst.str_eqb op ('l'::('e'::('n'::[])))
            then Inr KeelIrAst.TInt
            else if (&&) is_mut
                      ((&&) (negb is_builder)
                        (KeelIrAst.str_eqb op
                          ('s'::('n'::('a'::('p'::('s'::('h'::('o'::('t'::[]))))))))))
                 then Inr (KeelIrAst.TSet k)
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('e'::('t'::(' '::('o'::('p'::[])))))))))))))))
        | a1 :: l0 ->
          (match l0 with
           | [] ->
             if (&&) (KeelIrAst.ir_ty_fits a1 k)
                  ((||)
                    (KeelIrAst.str_eqb op
                      ('c'::('o'::('n'::('t'::('a'::('i'::('n'::('s'::[])))))))))
                    ((&&) is_mut
                      ((||)
                        (KeelIrAst.str_eqb op
                          ('i'::('n'::('s'::('e'::('r'::('t'::[])))))))
                        (KeelIrAst.str_eqb op
                          ('r'::('e'::('m'::('o'::('v'::('e'::[]))))))))))
             then bind_res (require_cap schemas fns CapKeyExec k) (fun _ ->
                    Inr KeelIrAst.TBool)
             else Inl
                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('e'::('t'::(' '::('o'::('p'::[]))))))))))))))
           | _ :: _ ->
             Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))
  | KeelIrAst.TMap (k, v) ->
    (match args with
     | [] ->
       Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))
     | _ :: l ->
       (match l with
        | [] ->
          bind_res (require_cap schemas fns CapKey k) (fun _ ->
            if KeelIrAst.str_eqb op ('l'::('e'::('n'::[])))
            then Inr KeelIrAst.TInt
            else if KeelIrAst.str_eqb op
                      ('e'::('n'::('t'::('r'::('i'::('e'::('s'::[])))))))
                 then Inr (KeelIrAst.TList (KeelIrAst.TTuple
                        (k :: (v :: []))))
                 else if (&&) is_mut
                           ((&&) (negb is_builder)
                             (KeelIrAst.str_eqb op
                               ('s'::('n'::('a'::('p'::('s'::('h'::('o'::('t'::[]))))))))))
                      then Inr (KeelIrAst.TMap (k, v))
                      else Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('m'::('a'::('p'::(' '::('o'::('p'::[])))))))))))))))
        | a1 :: l0 ->
          (match l0 with
           | [] ->
             if KeelIrAst.ir_ty_fits a1 k
             then bind_res (require_cap schemas fns CapKeyExec k) (fun _ ->
                    if KeelIrAst.str_eqb op
                         ('c'::('o'::('n'::('t'::('a'::('i'::('n'::('s'::[]))))))))
                    then Inr KeelIrAst.TBool
                    else if (||)
                              (KeelIrAst.str_eqb op ('g'::('e'::('t'::[]))))
                              ((&&) is_mut
                                (KeelIrAst.str_eqb op
                                  ('r'::('e'::('m'::('o'::('v'::('e'::[]))))))))
                         then Inr (KeelIrAst.TOption v)
                         else Inl
                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('m'::('a'::('p'::(' '::('o'::('p'::[])))))))))))))))
             else Inl
                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('m'::('a'::('p'::(' '::('k'::('e'::('y'::(' '::('a'::('r'::('g'::[])))))))))))))))))))
           | a2 :: l1 ->
             (match l1 with
              | [] ->
                if (&&) is_mut
                     ((&&)
                       (KeelIrAst.str_eqb op
                         ('i'::('n'::('s'::('e'::('r'::('t'::[])))))))
                       ((&&) (KeelIrAst.ir_ty_fits a1 k)
                         (KeelIrAst.ir_ty_fits a2 v)))
                then bind_res (require_cap schemas fns CapKeyExec k)
                       (fun _ -> Inr (KeelIrAst.TOption v))
                else Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('m'::('a'::('p'::(' '::('i'::('n'::('s'::('e'::('r'::('t'::(' '::('o'::('p'::[])))))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
  | _ ->
    Inl
      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))

(** val check_collection_op :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_collection_op schemas fns op args = match args with
| [] ->
  Inl
    ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::('_'::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))
| recv :: _ ->
  (match recv with
   | KeelIrAst.TMutList t ->
     check_collection_op_on schemas fns op args (KeelIrAst.TList t) true false
   | KeelIrAst.TMutSet k ->
     check_collection_op_on schemas fns op args (KeelIrAst.TSet k) true false
   | KeelIrAst.TMutMap (k, v) ->
     check_collection_op_on schemas fns op args (KeelIrAst.TMap (k, v)) true
       false
   | _ -> check_collection_op_on schemas fns op args recv false false)

(** val check_builder_op :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_builder_op schemas fns op args = match args with
| [] ->
  Inl
    ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))))))
| i :: _ ->
  (match i with
   | KeelIrAst.TScopedMut t ->
     check_collection_op_on schemas fns op args t true true
   | _ ->
     Inl
       ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[])))))))))))))))))))))))))))))))))))))))))))))))

(** val check_slice_borrow :
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_slice_borrow = function
| [] ->
  Inl
    ('s'::('l'::('i'::('c'::('e'::('_'::('b'::('o'::('r'::('r'::('o'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('a'::('n'::('d'::(' '::('R'::('a'::('n'::('g'::('e'::[])))))))))))))))))))))))))))))))))))))))
| recv :: l ->
  (match l with
   | [] ->
     Inl
       ('s'::('l'::('i'::('c'::('e'::('_'::('b'::('o'::('r'::('r'::('o'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('a'::('n'::('d'::(' '::('R'::('a'::('n'::('g'::('e'::[])))))))))))))))))))))))))))))))))))))))
   | i :: l0 ->
     (match i with
      | KeelIrAst.TRange ->
        (match l0 with
         | [] ->
           if (||) (KeelIrAst.ir_ty_eqb recv KeelIrAst.TBytes)
                (KeelIrAst.ir_ty_eqb recv (KeelIrAst.TScopedMut
                  KeelIrAst.TBytes))
           then Inr (KeelIrAst.TScopedView
                  (('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::[]))))))))),
                  []))
           else Inl
                  ('s'::('l'::('i'::('c'::('e'::('_'::('b'::('o'::('r'::('r'::('o'::('w'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('B'::('y'::('t'::('e'::('s'::(' '::('o'::('r'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('B'::('y'::('t'::('e'::('s'::[])))))))))))))))))))))))))))))))))))))))))))))))
         | _ :: _ ->
           Inl
             ('s'::('l'::('i'::('c'::('e'::('_'::('b'::('o'::('r'::('r'::('o'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('a'::('n'::('d'::(' '::('R'::('a'::('n'::('g'::('e'::[]))))))))))))))))))))))))))))))))))))))))
      | _ ->
        Inl
          ('s'::('l'::('i'::('c'::('e'::('_'::('b'::('o'::('r'::('r'::('o'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('a'::('n'::('d'::(' '::('R'::('a'::('n'::('g'::('e'::[])))))))))))))))))))))))))))))))))))))))))

(** val check_slice_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_slice_op op = function
| [] ->
  Inl
    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
| i :: l ->
  (match i with
   | KeelIrAst.TScopedView (name, args0) ->
     (match name with
      | [] ->
        Inl
          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
      | a::s ->
        (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
          (fun b b0 b1 b2 b3 b4 b5 b6 ->
          if b
          then Inl
                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
          else if b0
               then if b1
                    then Inl
                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                    else if b2
                         then Inl
                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                         else if b3
                              then Inl
                                     ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                              else if b4
                                   then Inl
                                          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                   else if b5
                                        then if b6
                                             then Inl
                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                             else (match s with
                                                   | [] ->
                                                     Inl
                                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                   | a0::s0 ->
                                                     (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                       (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                       if b7
                                                       then if b8
                                                            then Inl
                                                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                            else if b9
                                                                 then 
                                                                   Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                 else 
                                                                   if b10
                                                                   then 
                                                                    if b11
                                                                    then 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    if b33
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    if b36
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    if b43
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b50
                                                                    then 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    if b56
                                                                    then 
                                                                    if b57
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b58
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b59
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    (match args0 with
                                                                    | [] ->
                                                                    (match l with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('l'::('e'::('n'::[])))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | i0 :: l0 ->
                                                                    (match i0 with
                                                                    | KeelIrAst.TInt ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('b'::('y'::('t'::('e'::('_'::('a'::('t'::[])))))))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                       else Inl
                                                              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                       a0)
                                        else Inl
                                               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
               else if b1
                    then Inl
                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                    else if b2
                         then if b3
                              then Inl
                                     ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                              else if b4
                                   then Inl
                                          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                   else if b5
                                        then if b6
                                             then Inl
                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                             else (match s with
                                                   | [] ->
                                                     Inl
                                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                   | a0::s0 ->
                                                     (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                       (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                       if b7
                                                       then if b8
                                                            then Inl
                                                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                            else if b9
                                                                 then 
                                                                   Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                 else 
                                                                   if b10
                                                                   then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                   else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    if b33
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    if b36
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b56
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b57
                                                                    then 
                                                                    if b58
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b59
                                                                    then 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    (match args0 with
                                                                    | [] ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    | i0 :: l0 ->
                                                                    (match i0 with
                                                                    | KeelIrAst.TInt ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('w'::('r'::('i'::('t'::('e'::('_'::('i'::('n'::('t'::[])))))))))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('H'::('a'::('s'::('h'::('S'::('t'::('a'::('t'::('e'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    | KeelIrAst.TBytes ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.str_eqb
                                                                    op
                                                                    ('w'::('r'::('i'::('t'::('e'::('_'::('b'::('y'::('t'::('e'::('s'::[])))))))))))
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('H'::('a'::('s'::('h'::('S'::('t'::('a'::('t'::('e'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                                                       else Inl
                                                              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
                                                       a0)
                                        else Inl
                                               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))
                         else Inl
                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))
          a)
   | _ ->
     Inl
       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('l'::('i'::('c'::('e'::('_'::('o'::('p'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))

(** val check_atomic_op :
    char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list,
    KeelIrAst.ir_ty) sum **)

let check_atomic_op op res args =
  if KeelIrAst.str_eqb op ('n'::('e'::('w'::[])))
  then (match res with
        | KeelIrAst.TAtomic t ->
          (match args with
           | [] ->
             Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::('.'::('n'::('e'::('w'::[]))))))))))))))))))
           | a0 :: l ->
             (match l with
              | [] ->
                if (&&)
                     ((||) (KeelIrAst.ir_ty_eqb t KeelIrAst.TInt)
                       (KeelIrAst.ir_ty_eqb t KeelIrAst.TBool))
                     (KeelIrAst.ir_ty_fits a0 t)
                then Inr res
                else Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::('.'::('n'::('e'::('w'::[]))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::('.'::('n'::('e'::('w'::[]))))))))))))))))))))
        | _ ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::('.'::('n'::('e'::('w'::[])))))))))))))))))))
  else (match op with
        | [] ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
        | a::s ->
          (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
            (fun b b0 b1 b2 b3 b4 b5 b6 ->
            if b
            then if b0
                 then if b1
                      then Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                      else if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                           else if b3
                                then if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                         else if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TAtomic t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | v :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.ir_ty_fits
                                                                    v t
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    else 
                                                                    Inl
                                                                    ('A'::('t'::('o'::('m'::('i'::('c'::('.'::('s'::('t'::('o'::('r'::('e'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                else if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    if b41
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b42
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    if b56
                                                                    then 
                                                                    if b57
                                                                    then 
                                                                    if b58
                                                                    then 
                                                                    if b59
                                                                    then 
                                                                    if b60
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a8::s8 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b71 b72 b73 b74 b75 b76 b77 b78 ->
                                                                    if b71
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b72
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b73
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b74
                                                                    then 
                                                                    if b75
                                                                    then 
                                                                    if b76
                                                                    then 
                                                                    if b77
                                                                    then 
                                                                    if b78
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s8 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a9::s9 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b79 b80 b81 b82 b83 b84 b85 b86 ->
                                                                    if b79
                                                                    then 
                                                                    if b80
                                                                    then 
                                                                    if b81
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b82
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b83
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b84
                                                                    then 
                                                                    if b85
                                                                    then 
                                                                    if b86
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s9 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a10::s10 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b87 b88 b89 b90 b91 b92 b93 b94 ->
                                                                    if b87
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b88
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b89
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b90
                                                                    then 
                                                                    if b91
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b92
                                                                    then 
                                                                    if b93
                                                                    then 
                                                                    if b94
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s10 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a11::s11 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b95 b96 b97 b98 b99 b100 b101 b102 ->
                                                                    if b95
                                                                    then 
                                                                    if b96
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b97
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b98
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b99
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b100
                                                                    then 
                                                                    if b101
                                                                    then 
                                                                    if b102
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s11 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a12::s12 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b103 b104 b105 b106 b107 b108 b109 b110 ->
                                                                    if b103
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b104
                                                                    then 
                                                                    if b105
                                                                    then 
                                                                    if b106
                                                                    then 
                                                                    if b107
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b108
                                                                    then 
                                                                    if b109
                                                                    then 
                                                                    if b110
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s12 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a13::s13 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b111 b112 b113 b114 b115 b116 b117 b118 ->
                                                                    if b111
                                                                    then 
                                                                    if b112
                                                                    then 
                                                                    if b113
                                                                    then 
                                                                    if b114
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b115
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b116
                                                                    then 
                                                                    if b117
                                                                    then 
                                                                    if b118
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s13 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a14::s14 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b119 b120 b121 b122 b123 b124 b125 b126 ->
                                                                    if b119
                                                                    then 
                                                                    if b120
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b121
                                                                    then 
                                                                    if b122
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b123
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b124
                                                                    then 
                                                                    if b125
                                                                    then 
                                                                    if b126
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s14 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TAtomic t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | exp :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | des :: l1 ->
                                                                    (match l1 with
                                                                    | [] ->
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.ir_ty_fits
                                                                    exp t)
                                                                    (KeelIrAst.ir_ty_fits
                                                                    des t)
                                                                    then 
                                                                    Inr
                                                                    (KeelIrAst.TResult
                                                                    (t, t))
                                                                    else 
                                                                    Inl
                                                                    ('A'::('t'::('o'::('m'::('i'::('c'::('.'::('c'::('o'::('m'::('p'::('a'::('r'::('e'::('_'::('e'::('x'::('c'::('h'::('a'::('n'::('g'::('e'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a14)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a13)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a12)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a11)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a10)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a9)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a8)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                              else Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
            else if b0
                 then if b1
                      then if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                           else if b3
                                then Inl
                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                else if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b34
                                                                    then 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    if b40
                                                                    then 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b56
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b57
                                                                    then 
                                                                    if b58
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b59
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b64
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TAtomic t ->
                                                                    (match t with
                                                                    | KeelIrAst.TInt ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | i0 :: l0 ->
                                                                    (match i0 with
                                                                    | KeelIrAst.TInt ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    Inr
                                                                    KeelIrAst.TInt
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                      else Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                 else if b1
                      then if b2
                           then if b3
                                then Inl
                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                else if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TAtomic t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr t
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                              else Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                           else Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[])))))))))))))))))
                      else Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('A'::('t'::('o'::('m'::('i'::('c'::(' '::('o'::('p'::[]))))))))))))))))))
            a)

(** val check_mutex_op :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list list -> char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list ->
    (char list, KeelIrAst.ir_ty) sum **)

let check_mutex_op schemas fns eff_params op res args =
  if KeelIrAst.str_eqb op ('n'::('e'::('w'::[])))
  then (match res with
        | KeelIrAst.TMutex t ->
          (match args with
           | [] ->
             Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::('.'::('n'::('e'::('w'::[])))))))))))))))))
           | a0 :: l ->
             (match l with
              | [] ->
                if KeelIrAst.ir_ty_fits a0 t
                then bind_res (require_cap schemas fns CapSend t) (fun _ ->
                       Inr res)
                else Inl
                       ('M'::('u'::('t'::('e'::('x'::('.'::('n'::('e'::('w'::(' '::('a'::('r'::('g'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::('.'::('n'::('e'::('w'::[])))))))))))))))))))
        | _ ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::('.'::('n'::('e'::('w'::[]))))))))))))))))))
  else (match op with
        | [] ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
        | a::s ->
          (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
            (fun b b0 b1 b2 b3 b4 b5 b6 ->
            if b
            then if b0
                 then if b1
                      then if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                           else if b3
                                then if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                   else 
                                                                    if b10
                                                                    then 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    if b35
                                                                    then 
                                                                    if b36
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    if b43
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    if b49
                                                                    then 
                                                                    if b50
                                                                    then 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    if b56
                                                                    then 
                                                                    if b57
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b58
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b59
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    if b65
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b66
                                                                    then 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TMutex t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | cb :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    (match 
                                                                    callback_sig
                                                                    cb with
                                                                    | Some p ->
                                                                    let (
                                                                    p1, es) =
                                                                    p
                                                                    in
                                                                    let (
                                                                    l1, ret) =
                                                                    p1
                                                                    in
                                                                    (
                                                                    match l1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('M'::('u'::('t'::('e'::('x'::('.'::('w'::('i'::('t'::('h'::('_'::('l'::('o'::('c'::('k'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))
                                                                    | p0 :: l2 ->
                                                                    (match l2 with
                                                                    | [] ->
                                                                    if 
                                                                    (&&)
                                                                    (KeelIrAst.ir_ty_fits
                                                                    (KeelIrAst.TScopedView
                                                                    (('M'::('u'::('t'::('e'::('x'::('G'::('u'::('a'::('r'::('d'::[])))))))))),
                                                                    (t :: [])))
                                                                    p0)
                                                                    (negb
                                                                    (check_may_suspend_effs
                                                                    eff_params
                                                                    es))
                                                                    then 
                                                                    Inr ret
                                                                    else 
                                                                    Inl
                                                                    ('M'::('u'::('t'::('e'::('x'::('.'::('w'::('i'::('t'::('h'::('_'::('l'::('o'::('c'::('k'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('o'::('r'::(' '::('m'::('a'::('y'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('d'::[])))))))))))))))))))))))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('M'::('u'::('t'::('e'::('x'::('.'::('w'::('i'::('t'::('h'::('_'::('l'::('o'::('c'::('k'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    | None ->
                                                                    Inl
                                                                    ('M'::('u'::('t'::('e'::('x'::('.'::('w'::('i'::('t'::('h'::('_'::('l'::('o'::('c'::('k'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::('-'::('a'::('r'::('g'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                else if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TScopedView (
                                                                    name,
                                                                    args0) ->
                                                                    (match name with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b56
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b57
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b58
                                                                    then 
                                                                    if b59
                                                                    then 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a8::s8 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b71 b72 b73 b74 b75 b76 b77 b78 ->
                                                                    if b71
                                                                    then 
                                                                    if b72
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b73
                                                                    then 
                                                                    if b74
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b75
                                                                    then 
                                                                    if b76
                                                                    then 
                                                                    if b77
                                                                    then 
                                                                    if b78
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s8 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a9::s9 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b79 b80 b81 b82 b83 b84 b85 b86 ->
                                                                    if b79
                                                                    then 
                                                                    if b80
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b81
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b82
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b83
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b84
                                                                    then 
                                                                    if b85
                                                                    then 
                                                                    if b86
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s9 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a10::s10 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b87 b88 b89 b90 b91 b92 b93 b94 ->
                                                                    if b87
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b88
                                                                    then 
                                                                    if b89
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b90
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b91
                                                                    then 
                                                                    if b92
                                                                    then 
                                                                    if b93
                                                                    then 
                                                                    if b94
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s10 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a11::s11 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b95 b96 b97 b98 b99 b100 b101 b102 ->
                                                                    if b95
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b96
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b97
                                                                    then 
                                                                    if b98
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b99
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b100
                                                                    then 
                                                                    if b101
                                                                    then 
                                                                    if b102
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s11 with
                                                                    | [] ->
                                                                    (match args0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | t :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr t
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a11)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a10)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a9)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a8)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a2)
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                      else if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                           else if b3
                                then if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TScopedView (
                                                                    name,
                                                                    args0) ->
                                                                    (match name with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b49
                                                                    then 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b56
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b57
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b58
                                                                    then 
                                                                    if b59
                                                                    then 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    if b64
                                                                    then 
                                                                    if b65
                                                                    then 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b68
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a8::s8 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b71 b72 b73 b74 b75 b76 b77 b78 ->
                                                                    if b71
                                                                    then 
                                                                    if b72
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b73
                                                                    then 
                                                                    if b74
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b75
                                                                    then 
                                                                    if b76
                                                                    then 
                                                                    if b77
                                                                    then 
                                                                    if b78
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s8 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a9::s9 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b79 b80 b81 b82 b83 b84 b85 b86 ->
                                                                    if b79
                                                                    then 
                                                                    if b80
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b81
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b82
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b83
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b84
                                                                    then 
                                                                    if b85
                                                                    then 
                                                                    if b86
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s9 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a10::s10 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b87 b88 b89 b90 b91 b92 b93 b94 ->
                                                                    if b87
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b88
                                                                    then 
                                                                    if b89
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b90
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b91
                                                                    then 
                                                                    if b92
                                                                    then 
                                                                    if b93
                                                                    then 
                                                                    if b94
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s10 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | a11::s11 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b95 b96 b97 b98 b99 b100 b101 b102 ->
                                                                    if b95
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b96
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b97
                                                                    then 
                                                                    if b98
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b99
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    if b100
                                                                    then 
                                                                    if b101
                                                                    then 
                                                                    if b102
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    (match s11 with
                                                                    | [] ->
                                                                    (match args0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | t :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | v :: l1 ->
                                                                    (match l1 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.ir_ty_fits
                                                                    v t
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    else 
                                                                    Inl
                                                                    ('M'::('u'::('t'::('e'::('x'::('G'::('u'::('a'::('r'::('d'::('.'::('s'::('e'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a11)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a10)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a9)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a8)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a2)
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                                else Inl
                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[]))))))))))))))))
            else Inl
                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('M'::('u'::('t'::('e'::('x'::(' '::('o'::('p'::[])))))))))))))))))
            a)

(** val check_channel_op :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list,
    KeelIrAst.ir_ty) sum **)

let check_channel_op schemas fns op res args =
  if KeelIrAst.str_eqb op ('n'::('e'::('w'::[])))
  then (match res with
        | KeelIrAst.TChannel t ->
          (match args with
           | [] ->
             bind_res (require_cap schemas fns CapSend t) (fun _ -> Inr res)
           | _ :: _ ->
             Inl
               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::('.'::('n'::('e'::('w'::[]))))))))))))))))))))
        | _ ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::('.'::('n'::('e'::('w'::[]))))))))))))))))))))
  else (match op with
        | [] ->
          Inl
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
        | a::s ->
          (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
            (fun b b0 b1 b2 b3 b4 b5 b6 ->
            if b
            then if b0
                 then if b1
                      then Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                      else if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                           else if b3
                                then if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TChannel t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | v :: l0 ->
                                                                    (match l0 with
                                                                    | [] ->
                                                                    if 
                                                                    KeelIrAst.ir_ty_fits
                                                                    v t
                                                                    then 
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    else 
                                                                    Inl
                                                                    ('C'::('h'::('a'::('n'::('n'::('e'::('l'::('.'::('s'::('e'::('n'::('d'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                else if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         else if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TChannel _ ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
            else if b0
                 then if b1
                      then Inl
                             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                      else if b2
                           then Inl
                                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                           else if b3
                                then if b4
                                     then if b5
                                          then if b6
                                               then Inl
                                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                               else (match s with
                                                     | [] ->
                                                       Inl
                                                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                     | a0::s0 ->
                                                       (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                         (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                         if b7
                                                         then if b8
                                                              then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                              else if b9
                                                                   then 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b18
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TChannel t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr
                                                                    (KeelIrAst.TOption
                                                                    t)
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                                   else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                                         else Inl
                                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
                                                         a0)
                                          else Inl
                                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                     else Inl
                                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                                else Inl
                                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[]))))))))))))))))))
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('h'::('a'::('n'::('n'::('e'::('l'::(' '::('o'::('p'::[])))))))))))))))))))
            a)

(** val check_task_op :
    char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_task_op op args =
  match op with
  | [] ->
    Inl
      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
  | a::s ->
    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
      (fun b b0 b1 b2 b3 b4 b5 b6 ->
      if b
      then if b0
           then if b1
                then Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                else if b2
                     then Inl
                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                     else if b3
                          then Inl
                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                          else if b4
                               then if b5
                                    then if b6
                                         then Inl
                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                         else (match s with
                                               | [] ->
                                                 Inl
                                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                               | a0::s0 ->
                                                 (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                   (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                   if b7
                                                   then if b8
                                                        then Inl
                                                               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                        else if b9
                                                             then Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                             else if b10
                                                                  then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                  else 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b16
                                                                    then 
                                                                    if b17
                                                                    then 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b26
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b33
                                                                    then 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b40
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b41
                                                                    then 
                                                                    if b42
                                                                    then 
                                                                    if b43
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b44
                                                                    then 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TTask _ ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr
                                                                    KeelIrAst.TUnit
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                   else Inl
                                                          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                   a0)
                                    else Inl
                                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                               else Inl
                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
           else Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
      else if b0
           then if b1
                then Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                else if b2
                     then if b3
                          then Inl
                                 ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                          else if b4
                               then if b5
                                    then if b6
                                         then Inl
                                                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                         else (match s with
                                               | [] ->
                                                 Inl
                                                   ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                               | a0::s0 ->
                                                 (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                   (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                   if b7
                                                   then if b8
                                                        then if b9
                                                             then if b10
                                                                  then 
                                                                    if b11
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    (match args with
                                                                    | [] ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    | i :: l ->
                                                                    (match i with
                                                                    | KeelIrAst.TTask t ->
                                                                    (match l with
                                                                    | [] ->
                                                                    Inr
                                                                    (KeelIrAst.TResult
                                                                    (t,
                                                                    KeelIrAst.TFailure))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    | _ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                                  else 
                                                                    Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                             else Inl
                                                                    ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                        else Inl
                                                               ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                                                   else Inl
                                                          ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
                                                   a0)
                                    else Inl
                                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                               else Inl
                                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
                     else Inl
                            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[])))))))))))))))
           else Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('T'::('a'::('s'::('k'::(' '::('o'::('p'::[]))))))))))))))))
      a

(** val check_async_spawn :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_async_spawn schemas fns = function
| [] ->
  Inl
    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('p'::('a'::('w'::('n'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::[]))))))))))))))))))))))))))))))))))))))))
| i :: l ->
  (match i with
   | KeelIrAst.TFn (sendable, params, ret, _) ->
     if sendable
     then (match params with
           | [] ->
             (match l with
              | [] ->
                bind_res (require_cap schemas fns CapSend ret) (fun _ -> Inr
                  (KeelIrAst.TTask ret))
              | _ :: _ ->
                Inl
                  ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('p'::('a'::('w'::('n'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::[])))))))))))))))))))))))))))))))))))))))))
           | _ :: _ ->
             Inl
               ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('p'::('a'::('w'::('n'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::[])))))))))))))))))))))))))))))))))))))))))
     else Inl
            ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('p'::('a'::('w'::('n'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::[]))))))))))))))))))))))))))))))))))))))))
   | _ ->
     Inl
       ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('p'::('a'::('w'::('n'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::[])))))))))))))))))))))))))))))))))))))))))

(** val check_async_scope :
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_async_scope = function
| [] ->
  Inl
    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))
| cb :: l ->
  (match l with
   | [] ->
     (match callback_sig cb with
      | Some p ->
        let (p0, _) = p in
        let (l0, ret) = p0 in
        (match l0 with
         | [] -> Inr ret
         | i :: l1 ->
           (match i with
            | KeelIrAst.TScopedView (name, args0) ->
              (match name with
               | [] ->
                 Inl
                   ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
               | a::s ->
                 (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                   (fun b b0 b1 b2 b3 b4 b5 b6 ->
                   if b
                   then if b0
                        then Inl
                               ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                        else if b1
                             then Inl
                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                             else if b2
                                  then Inl
                                         ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                  else if b3
                                       then Inl
                                              ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                       else if b4
                                            then Inl
                                                   ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                            else if b5
                                                 then if b6
                                                      then Inl
                                                             ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                      else (match s with
                                                            | [] ->
                                                              Inl
                                                                ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                            | a0::s0 ->
                                                              (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                (fun b7 b8 b9 b10 b11 b12 b13 b14 ->
                                                                if b7
                                                                then 
                                                                  if b8
                                                                  then 
                                                                    if b9
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b10
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b11
                                                                    then 
                                                                    if b12
                                                                    then 
                                                                    if b13
                                                                    then 
                                                                    if b14
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s0 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a1::s1 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b15 b16 b17 b18 b19 b20 b21 b22 ->
                                                                    if b15
                                                                    then 
                                                                    if b16
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b17
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b18
                                                                    then 
                                                                    if b19
                                                                    then 
                                                                    if b20
                                                                    then 
                                                                    if b21
                                                                    then 
                                                                    if b22
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s1 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a2::s2 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b23 b24 b25 b26 b27 b28 b29 b30 ->
                                                                    if b23
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b24
                                                                    then 
                                                                    if b25
                                                                    then 
                                                                    if b26
                                                                    then 
                                                                    if b27
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b28
                                                                    then 
                                                                    if b29
                                                                    then 
                                                                    if b30
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s2 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a3::s3 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b31 b32 b33 b34 b35 b36 b37 b38 ->
                                                                    if b31
                                                                    then 
                                                                    if b32
                                                                    then 
                                                                    if b33
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b34
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b35
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b36
                                                                    then 
                                                                    if b37
                                                                    then 
                                                                    if b38
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s3 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a4::s4 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b39 b40 b41 b42 b43 b44 b45 b46 ->
                                                                    if b39
                                                                    then 
                                                                    if b40
                                                                    then 
                                                                    if b41
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b42
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b43
                                                                    then 
                                                                    if b44
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b45
                                                                    then 
                                                                    if b46
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s4 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a5::s5 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b47 b48 b49 b50 b51 b52 b53 b54 ->
                                                                    if b47
                                                                    then 
                                                                    if b48
                                                                    then 
                                                                    if b49
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b50
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b51
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b52
                                                                    then 
                                                                    if b53
                                                                    then 
                                                                    if b54
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s5 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a6::s6 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b55 b56 b57 b58 b59 b60 b61 b62 ->
                                                                    if b55
                                                                    then 
                                                                    if b56
                                                                    then 
                                                                    if b57
                                                                    then 
                                                                    if b58
                                                                    then 
                                                                    if b59
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b60
                                                                    then 
                                                                    if b61
                                                                    then 
                                                                    if b62
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s6 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a7::s7 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b63 b64 b65 b66 b67 b68 b69 b70 ->
                                                                    if b63
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b64
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b65
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b66
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b67
                                                                    then 
                                                                    if b68
                                                                    then 
                                                                    if b69
                                                                    then 
                                                                    if b70
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s7 with
                                                                    | [] ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    | a8::s8 ->
                                                                    (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
                                                                    (fun b71 b72 b73 b74 b75 b76 b77 b78 ->
                                                                    if b71
                                                                    then 
                                                                    if b72
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b73
                                                                    then 
                                                                    if b74
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b75
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    if b76
                                                                    then 
                                                                    if b77
                                                                    then 
                                                                    if b78
                                                                    then 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    (match s8 with
                                                                    | [] ->
                                                                    (match args0 with
                                                                    | [] ->
                                                                    (match l1 with
                                                                    | [] ->
                                                                    Inr ret
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    | _ :: _ ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    | _::_ ->
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a8)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a7)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a6)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a5)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a4)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a3)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a2)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                    a1)
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                    else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                  else 
                                                                    Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                                                                else 
                                                                  Inl
                                                                    ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                                                                a0)
                                                 else Inl
                                                        ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                   else Inl
                          ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
                   a)
            | _ ->
              Inl
                ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))))
      | None ->
        Inl
          ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))
   | _ :: _ ->
     Inl
       ('a'::('s'::('y'::('n'::('c'::('.'::('s'::('c'::('o'::('p'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[])))))))))))))))))))))))))))))))

(** val check_par_map :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_par_map schemas fns = function
| [] ->
  Inl
    ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
| i :: l ->
  (match i with
   | KeelIrAst.TList t ->
     (match l with
      | [] ->
        Inl
          ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
      | i0 :: l0 ->
        (match i0 with
         | KeelIrAst.TFn (sendable, params, ret, effs) ->
           if sendable
           then (match params with
                 | [] ->
                   Inl
                     ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
                 | p0 :: l1 ->
                   (match l1 with
                    | [] ->
                      (match effs with
                       | [] ->
                         (match l0 with
                          | [] ->
                            if KeelIrAst.ir_ty_fits t p0
                            then bind_res (require_cap schemas fns CapData t)
                                   (fun _ ->
                                   bind_res
                                     (require_cap schemas fns CapData ret)
                                     (fun _ -> Inr (KeelIrAst.TList ret)))
                            else Inl
                                   ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('a'::('r'::('g'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))
                          | _ :: _ ->
                            Inl
                              ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))
                       | _ :: _ ->
                         Inl
                           ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))
                    | _ :: _ ->
                      Inl
                        ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))
           else Inl
                  ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
         | _ ->
           Inl
             ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))
   | _ ->
     Inl
       ('p'::('a'::('r'::('.'::('m'::('a'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(')'::(' '::('-'::('>'::(' '::('R'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val check_par_reduce :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum **)

let check_par_reduce schemas fns = function
| [] ->
  Inl
    ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
| i :: l ->
  (match i with
   | KeelIrAst.TList t ->
     (match l with
      | [] ->
        Inl
          ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      | i0 :: l0 ->
        (match i0 with
         | KeelIrAst.TFn (sendable, params, ret, effs) ->
           if sendable
           then (match params with
                 | [] ->
                   Inl
                     ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                 | p0 :: l1 ->
                   (match l1 with
                    | [] ->
                      Inl
                        ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                    | p1 :: l2 ->
                      (match l2 with
                       | [] ->
                         (match effs with
                          | [] ->
                            (match l0 with
                             | [] ->
                               if (&&) (KeelIrAst.ir_ty_fits t p0)
                                    ((&&) (KeelIrAst.ir_ty_fits t p1)
                                      (KeelIrAst.ir_ty_fits ret t))
                               then bind_res
                                      (require_cap schemas fns CapData t)
                                      (fun _ -> Inr (KeelIrAst.TOption t))
                               else Inl
                                      ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))
                             | _ :: _ ->
                               Inl
                                 ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                          | _ :: _ ->
                            Inl
                              ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                       | _ :: _ ->
                         Inl
                           ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
           else Inl
                  ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
         | _ ->
           Inl
             ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
   | _ ->
     Inl
       ('p'::('a'::('r'::('.'::('r'::('e'::('d'::('u'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('L'::('i'::('s'::('t'::('['::('T'::(']'::(' '::('a'::('n'::('d'::(' '::('p'::('u'::('r'::('e'::(' '::('S'::('e'::('n'::('d'::('a'::('b'::('l'::('e'::(' '::('f'::('n'::('('::('T'::(','::(' '::('T'::(')'::(' '::('-'::('>'::(' '::('T'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val check_ref_eq_op :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty list ->
    (char list, KeelIrAst.ir_ty) sum **)

let check_ref_eq_op schemas = function
| [] ->
  Inl
    ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))
| a :: l ->
  (match l with
   | [] ->
     Inl
       ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))
   | b :: l0 ->
     (match l0 with
      | [] ->
        if KeelIrAst.ir_ty_fits a b
        then (match a with
              | KeelIrAst.TMutList _ -> Inr KeelIrAst.TBool
              | KeelIrAst.TMutSet _ -> Inr KeelIrAst.TBool
              | KeelIrAst.TMutMap (_, _) -> Inr KeelIrAst.TBool
              | KeelIrAst.TNominal (_, _) ->
                (match schema_shape schemas a with
                 | Some i ->
                   (match i with
                    | KeelIrAst.SClass _ -> Inr KeelIrAst.TBool
                    | _ ->
                      Inl
                        ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('a'::(' '::('c'::('l'::('a'::('s'::('s'::[]))))))))))))))))))))))))))))))))))))))))
                 | None ->
                   Inl
                     ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('a'::(' '::('c'::('l'::('a'::('s'::('s'::[]))))))))))))))))))))))))))))))))))))))))
              | _ ->
                Inl
                  ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('c'::('l'::('a'::('s'::('s'::(' '::('o'::('r'::(' '::('m'::('u'::('t'::('a'::('b'::('l'::('e'::(' '::('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))))))))))))))
        else Inl
               ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))
      | _ :: _ ->
        Inl
          ('r'::('e'::('f'::('_'::('e'::('q'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))))

(** val is_eff_var : char list -> bool **)

let is_eff_var s =
  negb
    ((||) (KeelIrAst.str_eqb s ('I'::('O'::[])))
      ((||) (KeelIrAst.str_eqb s ('M'::('u'::('t'::[]))))
        (KeelIrAst.str_eqb s ('A'::('s'::('y'::('n'::('c'::[]))))))))

(** val func_declared_row : KeelIrAst.ir_func -> char list list **)

let func_declared_row f =
  match f.KeelIrAst.fn_declared with
  | Some es -> es
  | None -> f.KeelIrAst.fn_effects

(** val norm_effs : char list list -> char list list **)

let norm_effs es =
  fold_right str_add [] es

(** val subst_effs :
    (char list * char list list) list -> char list list -> char list list **)

let subst_effs eenv es =
  norm_effs
    (concat
      (map (fun e ->
        if is_eff_var e
        then (match assoc_str e eenv with
              | Some xs -> xs
              | None -> e :: [])
        else e :: []) es))

(** val subst_ty_eff :
    (char list * KeelIrAst.ir_ty) list -> (char list * char list list) list
    -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty **)

let rec subst_ty_eff tenv eenv t = match t with
| KeelIrAst.TVar n -> (match assoc_str n tenv with
                       | Some x -> x
                       | None -> t)
| KeelIrAst.TOption x -> KeelIrAst.TOption (subst_ty_eff tenv eenv x)
| KeelIrAst.TResult (a, b) ->
  KeelIrAst.TResult ((subst_ty_eff tenv eenv a), (subst_ty_eff tenv eenv b))
| KeelIrAst.TTuple xs ->
  KeelIrAst.TTuple
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty_eff tenv eenv a) :: (go r)
     in go xs)
| KeelIrAst.TList x -> KeelIrAst.TList (subst_ty_eff tenv eenv x)
| KeelIrAst.TSet x -> KeelIrAst.TSet (subst_ty_eff tenv eenv x)
| KeelIrAst.TMap (k, v) ->
  KeelIrAst.TMap ((subst_ty_eff tenv eenv k), (subst_ty_eff tenv eenv v))
| KeelIrAst.TMutList x -> KeelIrAst.TMutList (subst_ty_eff tenv eenv x)
| KeelIrAst.TMutSet x -> KeelIrAst.TMutSet (subst_ty_eff tenv eenv x)
| KeelIrAst.TMutMap (k, v) ->
  KeelIrAst.TMutMap ((subst_ty_eff tenv eenv k), (subst_ty_eff tenv eenv v))
| KeelIrAst.TAtomic x -> KeelIrAst.TAtomic (subst_ty_eff tenv eenv x)
| KeelIrAst.TMutex x -> KeelIrAst.TMutex (subst_ty_eff tenv eenv x)
| KeelIrAst.TChannel x -> KeelIrAst.TChannel (subst_ty_eff tenv eenv x)
| KeelIrAst.TTask x -> KeelIrAst.TTask (subst_ty_eff tenv eenv x)
| KeelIrAst.TNominal (n, xs) ->
  KeelIrAst.TNominal (n,
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty_eff tenv eenv a) :: (go r)
     in go xs))
| KeelIrAst.TFn (s, ps, r, effs) ->
  KeelIrAst.TFn (s,
    (let rec go = function
     | [] -> []
     | a :: r0 -> (subst_ty_eff tenv eenv a) :: (go r0)
     in go ps),
    (subst_ty_eff tenv eenv r), (subst_effs eenv effs))
| KeelIrAst.TScopedMut x -> KeelIrAst.TScopedMut (subst_ty_eff tenv eenv x)
| KeelIrAst.TScopedView (n, xs) ->
  KeelIrAst.TScopedView (n,
    (let rec go = function
     | [] -> []
     | a :: r -> (subst_ty_eff tenv eenv a) :: (go r)
     in go xs))
| KeelIrAst.TScopedFn (ps, r, effs) ->
  KeelIrAst.TScopedFn
    ((let rec go = function
      | [] -> []
      | a :: r0 -> (subst_ty_eff tenv eenv a) :: (go r0)
      in go ps),
    (subst_ty_eff tenv eenv r), (subst_effs eenv effs))
| KeelIrAst.TCell x -> KeelIrAst.TCell (subst_ty_eff tenv eenv x)
| _ -> t

(** val join_ty :
    KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty option **)

let rec join_ty a b =
  if KeelIrAst.ir_ty_eqb a KeelIrAst.TNever
  then Some b
  else if (||) (KeelIrAst.ir_ty_eqb b KeelIrAst.TNever)
            (KeelIrAst.ir_ty_eqb a b)
       then Some a
       else (match a with
             | KeelIrAst.TOption x ->
               (match b with
                | KeelIrAst.TOption y ->
                  (match join_ty x y with
                   | Some j -> Some (KeelIrAst.TOption j)
                   | None -> None)
                | _ -> None)
             | KeelIrAst.TResult (x, u) ->
               (match b with
                | KeelIrAst.TResult (y, v) ->
                  (match join_ty x y with
                   | Some ok ->
                     (match join_ty u v with
                      | Some err -> Some (KeelIrAst.TResult (ok, err))
                      | None -> None)
                   | None -> None)
                | _ -> None)
             | KeelIrAst.TTuple xs ->
               (match b with
                | KeelIrAst.TTuple ys ->
                  if (=) (length xs) (length ys)
                  then let go =
                         let rec go l1 l2 =
                           match l1 with
                           | [] ->
                             (match l2 with
                              | [] -> Some []
                              | _ :: _ -> None)
                           | x :: r1 ->
                             (match l2 with
                              | [] -> None
                              | y :: r2 ->
                                (match join_ty x y with
                                 | Some j ->
                                   (match go r1 r2 with
                                    | Some rest -> Some (j :: rest)
                                    | None -> None)
                                 | None -> None))
                         in go
                       in
                       (match go xs ys with
                        | Some js -> Some (KeelIrAst.TTuple js)
                        | None -> None)
                  else None
                | _ -> None)
             | KeelIrAst.TFn (s, ps, x, es) ->
               (match b with
                | KeelIrAst.TFn (t, qs, y, fs) ->
                  if ty_list_eqb ps qs
                  then (match join_ty x y with
                        | Some ret ->
                          Some (KeelIrAst.TFn (((&&) s t), ps, ret,
                            (norm_effs (app es fs))))
                        | None -> None)
                  else None
                | _ -> None)
             | _ -> None)

(** val ty_eff_vars : KeelIrAst.ir_ty -> char list list **)

let rec ty_eff_vars = function
| KeelIrAst.TOption x -> ty_eff_vars x
| KeelIrAst.TResult (k, v) -> app (ty_eff_vars k) (ty_eff_vars v)
| KeelIrAst.TTuple xs ->
  let rec go = function
  | [] -> []
  | x :: r -> app (ty_eff_vars x) (go r)
  in go xs
| KeelIrAst.TList x -> ty_eff_vars x
| KeelIrAst.TSet x -> ty_eff_vars x
| KeelIrAst.TMap (k, v) -> app (ty_eff_vars k) (ty_eff_vars v)
| KeelIrAst.TMutList x -> ty_eff_vars x
| KeelIrAst.TMutSet x -> ty_eff_vars x
| KeelIrAst.TMutMap (k, v) -> app (ty_eff_vars k) (ty_eff_vars v)
| KeelIrAst.TAtomic x -> ty_eff_vars x
| KeelIrAst.TMutex x -> ty_eff_vars x
| KeelIrAst.TChannel x -> ty_eff_vars x
| KeelIrAst.TTask x -> ty_eff_vars x
| KeelIrAst.TNominal (_, xs) ->
  let rec go = function
  | [] -> []
  | x :: r -> app (ty_eff_vars x) (go r)
  in go xs
| KeelIrAst.TFn (_, ps, r, es) ->
  app (filter is_eff_var es)
    (app (ty_eff_vars r)
      (let rec go = function
       | [] -> []
       | x :: r' -> app (ty_eff_vars x) (go r')
       in go ps))
| KeelIrAst.TScopedMut x -> ty_eff_vars x
| KeelIrAst.TScopedView (_, xs) ->
  let rec go = function
  | [] -> []
  | x :: r -> app (ty_eff_vars x) (go r)
  in go xs
| KeelIrAst.TScopedFn (ps, r, es) ->
  app (filter is_eff_var es)
    (app (ty_eff_vars r)
      (let rec go = function
       | [] -> []
       | x :: r' -> app (ty_eff_vars x) (go r')
       in go ps))
| KeelIrAst.TCell x -> ty_eff_vars x
| _ -> []

(** val func_eff_vars : KeelIrAst.ir_func -> char list list **)

let func_eff_vars f =
  norm_effs
    (app (filter is_eff_var f.KeelIrAst.fn_eff_params)
      (app (concat (map ty_eff_vars f.KeelIrAst.fn_params))
        (app (ty_eff_vars f.KeelIrAst.fn_ret)
          (filter is_eff_var (func_declared_row f)))))

type ir_binding = { bd_types : (char list * KeelIrAst.ir_ty) list;
                    bd_effects : (char list * char list list) list }

type eff_constraint = { ec_names : char list list;
                        ec_needed : char list list;
                        ec_upper : char list list option }

type solve_state = { ss_types : (char list * KeelIrAst.ir_ty) list;
                     ss_invariant : char list list;
                     ss_effects : (char list * char list list) list;
                     ss_rigid : char list list;
                     ss_unions : eff_constraint list;
                     ss_fresh : char list list }

(** val upsert_str :
    char list -> 'a1 -> (char list * 'a1) list -> (char list * 'a1) list **)

let rec upsert_str k v = function
| [] -> (k, v) :: []
| p :: rest ->
  let (k', v') = p in
  if KeelIrAst.str_eqb k k'
  then (k, v) :: rest
  else (k', v') :: (upsert_str k v rest)

(** val add_eff_row :
    (char list * char list list) list -> char list -> char list list ->
    (char list * char list list) list **)

let add_eff_row m k es =
  let old = match assoc_str k m with
            | Some xs -> xs
            | None -> [] in
  upsert_str k (norm_effs (app old es)) m

(** val nat_to_tag : int -> char list **)

let rec nat_to_tag n =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> '0'::[])
    (fun n' -> append ('s'::[]) (nat_to_tag n'))
    n

(** val make_fresh_effs : int -> char list list -> char list list **)

let rec make_fresh_effs idx = function
| [] -> []
| _ :: rest ->
  (append ('$'::('i'::('e'::[]))) (nat_to_tag idx)) :: (make_fresh_effs
                                                         (Stdlib.Int.succ
                                                         idx) rest)

(** val same_ty_head : KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> bool **)

let same_ty_head a b =
  match a with
  | KeelIrAst.TUnit -> (match b with
                        | KeelIrAst.TUnit -> true
                        | _ -> false)
  | KeelIrAst.TBool -> (match b with
                        | KeelIrAst.TBool -> true
                        | _ -> false)
  | KeelIrAst.TInt -> (match b with
                       | KeelIrAst.TInt -> true
                       | _ -> false)
  | KeelIrAst.TFloat -> (match b with
                         | KeelIrAst.TFloat -> true
                         | _ -> false)
  | KeelIrAst.TRune -> (match b with
                        | KeelIrAst.TRune -> true
                        | _ -> false)
  | KeelIrAst.TString -> (match b with
                          | KeelIrAst.TString -> true
                          | _ -> false)
  | KeelIrAst.TBytes -> (match b with
                         | KeelIrAst.TBytes -> true
                         | _ -> false)
  | KeelIrAst.TRange -> (match b with
                         | KeelIrAst.TRange -> true
                         | _ -> false)
  | KeelIrAst.TFailure ->
    (match b with
     | KeelIrAst.TFailure -> true
     | _ -> false)
  | KeelIrAst.TNever -> (match b with
                         | KeelIrAst.TNever -> true
                         | _ -> false)
  | KeelIrAst.TU8x16 -> (match b with
                         | KeelIrAst.TU8x16 -> true
                         | _ -> false)
  | KeelIrAst.TI32x4 -> (match b with
                         | KeelIrAst.TI32x4 -> true
                         | _ -> false)
  | KeelIrAst.TI64x2 -> (match b with
                         | KeelIrAst.TI64x2 -> true
                         | _ -> false)
  | KeelIrAst.TF64x2 -> (match b with
                         | KeelIrAst.TF64x2 -> true
                         | _ -> false)
  | KeelIrAst.TVar x ->
    (match b with
     | KeelIrAst.TVar y -> KeelIrAst.str_eqb x y
     | _ -> false)
  | KeelIrAst.TOption _ ->
    (match b with
     | KeelIrAst.TOption _ -> true
     | _ -> false)
  | KeelIrAst.TResult (_, _) ->
    (match b with
     | KeelIrAst.TResult (_, _) -> true
     | _ -> false)
  | KeelIrAst.TTuple xs ->
    (match b with
     | KeelIrAst.TTuple ys -> (=) (length xs) (length ys)
     | _ -> false)
  | KeelIrAst.TList _ -> (match b with
                          | KeelIrAst.TList _ -> true
                          | _ -> false)
  | KeelIrAst.TSet _ -> (match b with
                         | KeelIrAst.TSet _ -> true
                         | _ -> false)
  | KeelIrAst.TMap (_, _) ->
    (match b with
     | KeelIrAst.TMap (_, _) -> true
     | _ -> false)
  | KeelIrAst.TMutList _ ->
    (match b with
     | KeelIrAst.TMutList _ -> true
     | _ -> false)
  | KeelIrAst.TMutSet _ ->
    (match b with
     | KeelIrAst.TMutSet _ -> true
     | _ -> false)
  | KeelIrAst.TMutMap (_, _) ->
    (match b with
     | KeelIrAst.TMutMap (_, _) -> true
     | _ -> false)
  | KeelIrAst.TAtomic _ ->
    (match b with
     | KeelIrAst.TAtomic _ -> true
     | _ -> false)
  | KeelIrAst.TMutex _ ->
    (match b with
     | KeelIrAst.TMutex _ -> true
     | _ -> false)
  | KeelIrAst.TChannel _ ->
    (match b with
     | KeelIrAst.TChannel _ -> true
     | _ -> false)
  | KeelIrAst.TTask _ -> (match b with
                          | KeelIrAst.TTask _ -> true
                          | _ -> false)
  | KeelIrAst.TNominal (n1, xs) ->
    (match b with
     | KeelIrAst.TNominal (n2, ys) ->
       (&&) (KeelIrAst.str_eqb n1 n2) ((=) (length xs) (length ys))
     | _ -> false)
  | KeelIrAst.TFn (_, ps1, _, _) ->
    (match b with
     | KeelIrAst.TFn (_, ps2, _, _) -> (=) (length ps1) (length ps2)
     | _ -> false)
  | KeelIrAst.TScopedMut _ ->
    (match b with
     | KeelIrAst.TScopedMut _ -> true
     | _ -> false)
  | KeelIrAst.TScopedView (n1, xs) ->
    (match b with
     | KeelIrAst.TScopedView (n2, ys) ->
       (&&) (KeelIrAst.str_eqb n1 n2) ((=) (length xs) (length ys))
     | _ -> false)
  | KeelIrAst.TScopedFn (ps1, _, _) ->
    (match b with
     | KeelIrAst.TScopedFn (ps2, _, _) -> (=) (length ps1) (length ps2)
     | _ -> false)
  | KeelIrAst.TCell _ -> (match b with
                          | KeelIrAst.TCell _ -> true
                          | _ -> false)
  | KeelIrAst.TEvidence x ->
    (match b with
     | KeelIrAst.TEvidence y -> KeelIrAst.str_eqb x y
     | _ -> false)

(** val collect_row_constraint :
    solve_state -> bool -> bool -> char list list -> char list list ->
    solve_state **)

let collect_row_constraint st output cov formal actual =
  let fresh = st.ss_fresh in
  let names = filter (fun e -> KeelIrAst.str_mem e formal) fresh in
  (match names with
   | [] -> st
   | nm :: l ->
     (match l with
      | [] ->
        if (&&) output cov
        then { ss_types = st.ss_types; ss_invariant = st.ss_invariant;
               ss_effects = st.ss_effects; ss_rigid = st.ss_rigid;
               ss_unions =
               (app st.ss_unions ({ ec_names = names; ec_needed = [];
                 ec_upper = (Some actual) } :: []));
               ss_fresh = fresh }
        else let rem =
               filter (fun e ->
                 (||) (negb (KeelIrAst.str_mem e formal))
                   (KeelIrAst.str_mem e fresh))
                 actual
             in
             let rig =
               if (&&) (negb cov) ((=) (length names) (length formal))
               then app st.ss_rigid names
               else st.ss_rigid
             in
             let effs = add_eff_row st.ss_effects nm rem in
             let uns =
               if negb cov
               then app st.ss_unions ({ ec_names = names; ec_needed = [];
                      ec_upper = (Some actual) } :: [])
               else st.ss_unions
             in
             { ss_types = st.ss_types; ss_invariant = st.ss_invariant;
             ss_effects = effs; ss_rigid = rig; ss_unions = uns; ss_fresh =
             fresh }
      | _ :: _ ->
        if (&&) output cov
        then { ss_types = st.ss_types; ss_invariant = st.ss_invariant;
               ss_effects = st.ss_effects; ss_rigid = st.ss_rigid;
               ss_unions =
               (app st.ss_unions ({ ec_names = names; ec_needed = [];
                 ec_upper = (Some actual) } :: []));
               ss_fresh = fresh }
        else let rem =
               filter (fun e ->
                 (||) (negb (KeelIrAst.str_mem e formal))
                   (KeelIrAst.str_mem e fresh))
                 actual
             in
             let rig =
               if (&&) (negb cov)
                    ((&&) ((=) (length names) (length formal))
                      ((=) (length rem) 0))
               then app st.ss_rigid names
               else st.ss_rigid
             in
             let upper = if cov then None else Some actual in
             { ss_types = st.ss_types; ss_invariant = st.ss_invariant;
             ss_effects = st.ss_effects; ss_rigid = rig; ss_unions =
             (app st.ss_unions ({ ec_names = names; ec_needed = rem;
               ec_upper = upper } :: []));
             ss_fresh = fresh }))

(** val collect_constraints :
    int -> solve_state -> bool -> bool -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty
    -> solve_state **)

let rec collect_constraints fuel st output cov formal actual =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> st)
    (fun fuel' ->
    match formal with
    | KeelIrAst.TVar n ->
      if negb (KeelIrAst.storable_ty actual)
      then st
      else let fixed = KeelIrAst.str_mem n st.ss_invariant in
           let inv =
             if (&&) (negb cov) (negb fixed)
             then n :: st.ss_invariant
             else st.ss_invariant
           in
           let ts =
             match assoc_str n st.ss_types with
             | Some prev ->
               if (&&) cov (negb fixed)
               then (match join_ty prev actual with
                     | Some j -> upsert_str n j st.ss_types
                     | None -> st.ss_types)
               else if (&&) (negb cov)
                         ((&&) (negb fixed)
                           ((&&) (KeelIrAst.ir_ty_fits prev actual)
                             (negb (KeelIrAst.ir_ty_fits actual prev))))
                    then upsert_str n actual st.ss_types
                    else st.ss_types
             | None -> upsert_str n actual st.ss_types
           in
           { ss_types = ts; ss_invariant = inv; ss_effects = st.ss_effects;
           ss_rigid = st.ss_rigid; ss_unions = st.ss_unions; ss_fresh =
           st.ss_fresh }
    | _ ->
      (match formal with
       | KeelIrAst.TFn (_, ps, x, es) ->
         (match actual with
          | KeelIrAst.TFn (_, qs, y, fs) ->
            if (=) (length ps) (length qs)
            then let st1 = collect_row_constraint st output cov es fs in
                 let st2 =
                   fold_left (fun acc pat ->
                     let (p, q) = pat in
                     collect_constraints fuel' acc output false p q)
                     (combine ps qs) st1
                 in
                 collect_constraints fuel' st2 output cov x y
            else st
          | KeelIrAst.TScopedFn (qs, y, fs) ->
            if (=) (length ps) (length qs)
            then let st1 = collect_row_constraint st output cov es fs in
                 let st2 =
                   fold_left (fun acc pat ->
                     let (p, q) = pat in
                     collect_constraints fuel' acc output false p q)
                     (combine ps qs) st1
                 in
                 collect_constraints fuel' st2 output cov x y
            else st
          | _ ->
            if same_ty_head formal actual
            then let vary =
                   match formal with
                   | KeelIrAst.TOption _ ->
                     (match actual with
                      | KeelIrAst.TOption _ -> cov
                      | _ -> false)
                   | KeelIrAst.TResult (_, _) ->
                     (match actual with
                      | KeelIrAst.TResult (_, _) -> cov
                      | _ -> false)
                   | KeelIrAst.TTuple _ ->
                     (match actual with
                      | KeelIrAst.TTuple _ -> cov
                      | _ -> false)
                   | _ -> false
                 in
                 fold_left (fun acc pat ->
                   let (p, q) = pat in
                   collect_constraints fuel' acc output vary p q)
                   (combine (ty_children formal) (ty_children actual)) st
            else st)
       | KeelIrAst.TScopedFn (ps, x, es) ->
         (match actual with
          | KeelIrAst.TFn (_, qs, y, fs) ->
            if (=) (length ps) (length qs)
            then let st1 = collect_row_constraint st output cov es fs in
                 let st2 =
                   fold_left (fun acc pat ->
                     let (p, q) = pat in
                     collect_constraints fuel' acc output false p q)
                     (combine ps qs) st1
                 in
                 collect_constraints fuel' st2 output cov x y
            else st
          | KeelIrAst.TScopedFn (qs, y, fs) ->
            if (=) (length ps) (length qs)
            then let st1 = collect_row_constraint st output cov es fs in
                 let st2 =
                   fold_left (fun acc pat ->
                     let (p, q) = pat in
                     collect_constraints fuel' acc output false p q)
                     (combine ps qs) st1
                 in
                 collect_constraints fuel' st2 output cov x y
            else st
          | _ ->
            if same_ty_head formal actual
            then let vary =
                   match formal with
                   | KeelIrAst.TOption _ ->
                     (match actual with
                      | KeelIrAst.TOption _ -> cov
                      | _ -> false)
                   | KeelIrAst.TResult (_, _) ->
                     (match actual with
                      | KeelIrAst.TResult (_, _) -> cov
                      | _ -> false)
                   | KeelIrAst.TTuple _ ->
                     (match actual with
                      | KeelIrAst.TTuple _ -> cov
                      | _ -> false)
                   | _ -> false
                 in
                 fold_left (fun acc pat ->
                   let (p, q) = pat in
                   collect_constraints fuel' acc output vary p q)
                   (combine (ty_children formal) (ty_children actual)) st
            else st)
       | _ ->
         if same_ty_head formal actual
         then let vary =
                match formal with
                | KeelIrAst.TOption _ ->
                  (match actual with
                   | KeelIrAst.TOption _ -> cov
                   | _ -> false)
                | KeelIrAst.TResult (_, _) ->
                  (match actual with
                   | KeelIrAst.TResult (_, _) -> cov
                   | _ -> false)
                | KeelIrAst.TTuple _ ->
                  (match actual with
                   | KeelIrAst.TTuple _ -> cov
                   | _ -> false)
                | _ -> false
              in
              fold_left (fun acc pat ->
                let (p, q) = pat in
                collect_constraints fuel' acc output vary p q)
                (combine (ty_children formal) (ty_children actual)) st
         else st))
    fuel

(** val ty_depth : KeelIrAst.ir_ty -> int **)

let rec ty_depth = function
| KeelIrAst.TOption x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TResult (k, v) ->
  Stdlib.Int.succ (Nat.max (ty_depth k) (ty_depth v))
| KeelIrAst.TTuple xs ->
  Stdlib.Int.succ
    (let rec go = function
     | [] -> 0
     | x :: r -> Nat.max (ty_depth x) (go r)
     in go xs)
| KeelIrAst.TList x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TSet x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TMap (k, v) -> Stdlib.Int.succ (Nat.max (ty_depth k) (ty_depth v))
| KeelIrAst.TMutList x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TMutSet x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TMutMap (k, v) ->
  Stdlib.Int.succ (Nat.max (ty_depth k) (ty_depth v))
| KeelIrAst.TAtomic x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TMutex x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TChannel x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TTask x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TNominal (_, xs) ->
  Stdlib.Int.succ
    (let rec go = function
     | [] -> 0
     | x :: r -> Nat.max (ty_depth x) (go r)
     in go xs)
| KeelIrAst.TFn (_, ps, r, _) ->
  Stdlib.Int.succ
    (Nat.max (ty_depth r)
      (let rec go = function
       | [] -> 0
       | x :: r' -> Nat.max (ty_depth x) (go r')
       in go ps))
| KeelIrAst.TScopedMut x -> Stdlib.Int.succ (ty_depth x)
| KeelIrAst.TScopedView (_, xs) ->
  Stdlib.Int.succ
    (let rec go = function
     | [] -> 0
     | x :: r -> Nat.max (ty_depth x) (go r)
     in go xs)
| KeelIrAst.TScopedFn (ps, r, _) ->
  Stdlib.Int.succ
    (Nat.max (ty_depth r)
      (let rec go = function
       | [] -> 0
       | x :: r' -> Nat.max (ty_depth x) (go r')
       in go ps))
| KeelIrAst.TCell x -> Stdlib.Int.succ (ty_depth x)
| _ -> Stdlib.Int.succ 0

(** val constraint_allows :
    eff_constraint list -> char list -> char list -> bool **)

let constraint_allows cs name eff =
  forallb (fun c ->
    match c.ec_upper with
    | Some ub ->
      if KeelIrAst.str_mem name c.ec_names
      then KeelIrAst.str_mem eff ub
      else true
    | None -> true) cs

(** val choose_eff_var :
    solve_state -> char list list -> char list -> char list **)

let choose_eff_var st names e =
  if (&&) (KeelIrAst.str_mem e names) (constraint_allows st.ss_unions e e)
  then e
  else let score = fun v ->
         add
           (if KeelIrAst.str_mem v st.ss_rigid
            then 0
            else Stdlib.Int.succ (Stdlib.Int.succ 0))
           (if constraint_allows st.ss_unions v e
            then Stdlib.Int.succ 0
            else 0)
       in
       (match names with
        | [] -> e
        | hd :: tl ->
          fst
            (fold_left (fun pat v ->
              let (best, bsc) = pat in
              let sc = score v in
              if Nat.ltb bsc sc then (v, sc) else (best, bsc)) tl (hd,
              (score hd))))

(** val expand_eff_env :
    int -> (char list * char list list) list -> (char list * char list list)
    list **)

let rec expand_eff_env fuel env =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> env)
    (fun fuel' ->
    let next =
      map (fun pat ->
        let (k, es) = pat in (k, (norm_effs (app es (subst_effs env es)))))
        env
    in
    let changed =
      existsb (fun pat ->
        let (k, es) = pat in
        (match assoc_str k env with
         | Some old -> negb (str_set_eqb es old)
         | None -> true))
        next
    in
    if changed then expand_eff_env fuel' next else next)
    fuel

(** val resolve_eff_bindings :
    solve_state -> char list list -> (char list * char list list) list **)

let resolve_eff_bindings st orig =
  let env0 =
    fold_left (fun acc c ->
      let covered = subst_effs acc c.ec_names in
      fold_left (fun acc2 e ->
        if KeelIrAst.str_mem e covered
        then acc2
        else add_eff_row acc2 (choose_eff_var st c.ec_names e) (e :: []))
        c.ec_needed acc)
      st.ss_unions st.ss_effects
  in
  let env1 =
    fold_left (fun acc v ->
      match assoc_str v acc with
      | Some _ -> acc
      | None -> upsert_str v [] acc) st.ss_fresh env0
  in
  let env2 = expand_eff_env (Stdlib.Int.succ (length st.ss_fresh)) env1 in
  map (fun pat ->
    let (o, fr) = pat in
    let es = match assoc_str fr env2 with
             | Some xs -> xs
             | None -> [] in
    let fixed =
      filter (fun e ->
        (||) (KeelIrAst.str_eqb e fr)
          (match assoc_str e env2 with
           | Some _ -> false
           | None -> true))
        es
    in
    (o, fixed)) (combine orig st.ss_fresh)

(** val inst_signature :
    KeelIrAst.ir_func -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty ->
    (char list, ir_binding) sum **)

let inst_signature f args output =
  if negb ((=) (length f.KeelIrAst.fn_params) (length args))
  then Inl
         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('a'::('l'::('l'::(' '::('a'::('r'::('i'::('t'::('y'::[]))))))))))))))))))
  else let orig = func_eff_vars f in
       let fresh = make_fresh_effs 0 orig in
       let rename =
         map (fun pat -> let (o, fr) = pat in (o, (fr :: [])))
           (combine orig fresh)
       in
       let fuel = Stdlib.Int.succ
         (fold_right Nat.max 0
           (map ty_depth (f.KeelIrAst.fn_ret :: f.KeelIrAst.fn_params)))
       in
       let st0 = { ss_types = []; ss_invariant = []; ss_effects = [];
         ss_rigid = []; ss_unions = []; ss_fresh = fresh }
       in
       let st1 =
         fold_left (fun acc pat ->
           let (p, a) = pat in
           collect_constraints fuel acc false true (subst_ty_eff [] rename p)
             a)
           (combine f.KeelIrAst.fn_params args) st0
       in
       let st2 =
         collect_constraints fuel st1 true true
           (subst_ty_eff [] rename f.KeelIrAst.fn_ret) output
       in
       let es = resolve_eff_bindings st2 orig in
       let ps = map (subst_ty_eff st2.ss_types es) f.KeelIrAst.fn_params in
       let ret' = subst_ty_eff st2.ss_types es f.KeelIrAst.fn_ret in
       if (&&) (ty_list_fits args ps) (KeelIrAst.ir_ty_fits ret' output)
       then Inr { bd_types = st2.ss_types; bd_effects = es }
       else Inl
              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('g'::('e'::('n'::('e'::('r'::('i'::('c'::(' '::('i'::('n'::('s'::('t'::('a'::('n'::('t'::('i'::('a'::('t'::('i'::('o'::('n'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::[])))))))))))))))))))))))))))))))))))))))

type ev_token =
| EvSite of char list * KeelIrAst.value_id
| EvParam of char list * int
| EvCall of char list * KeelIrAst.value_id
| EvUnknown

(** val ev_token_eqb : ev_token -> ev_token -> bool **)

let ev_token_eqb a b =
  match a with
  | EvSite (f1, i1) ->
    (match b with
     | EvSite (f2, i2) -> (&&) (KeelIrAst.str_eqb f1 f2) ((=) i1 i2)
     | _ -> false)
  | EvParam (o1, i1) ->
    (match b with
     | EvParam (o2, i2) -> (&&) (KeelIrAst.str_eqb o1 o2) ((=) i1 i2)
     | _ -> false)
  | EvCall (f1, i1) ->
    (match b with
     | EvCall (f2, i2) -> (&&) (KeelIrAst.str_eqb f1 f2) ((=) i1 i2)
     | _ -> false)
  | EvUnknown -> (match b with
                  | EvUnknown -> true
                  | _ -> false)

(** val ev_token_add : ev_token -> ev_token list -> ev_token list **)

let ev_token_add t xs =
  if existsb (ev_token_eqb t) xs then xs else t :: xs

(** val ev_token_union : ev_token list -> ev_token list -> ev_token list **)

let ev_token_union xs ys =
  fold_right ev_token_add ys xs

(** val ev_token_set_eqb : ev_token list -> ev_token list -> bool **)

let ev_token_set_eqb xs ys =
  (&&) (forallb (fun t -> existsb (ev_token_eqb t) ys) xs)
    (forallb (fun t -> existsb (ev_token_eqb t) xs) ys)

(** val lookup_site_tokens :
    KeelIrAst.value_id -> (KeelIrAst.value_id * ev_token list) list ->
    ev_token list **)

let lookup_site_tokens id m =
  match assoc_nat id m with
  | Some xs -> xs
  | None -> []

type site_key = char list * KeelIrAst.value_id

(** val site_key_eqb : site_key -> site_key -> bool **)

let site_key_eqb a b =
  (&&) (KeelIrAst.str_eqb (fst a) (fst b)) ((=) (snd a) (snd b))

(** val assoc_site : site_key -> (site_key * 'a1) list -> 'a1 option **)

let rec assoc_site k = function
| [] -> None
| p :: rest ->
  let (k', v) = p in if site_key_eqb k k' then Some v else assoc_site k rest

type ev_site_def = { esd_owner : char list; esd_deps : KeelIrAst.ir_ty list;
                     esd_origins : ev_token list list }

type ev_call_result = { ecr_callee : char list; ecr_args : ev_token list list }

type ev_graph_env = { ege_sites : (site_key * ev_site_def) list;
                      ege_results : (site_key * ev_call_result) list;
                      ege_returns : (char list * ev_token list) list }

(** val ev_expand :
    int -> ev_graph_env -> site_key list -> ev_token list -> (char list,
    ev_token list) sum **)

let rec ev_expand fuel env seen ts =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Inl
    ('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('r'::('o'::('v'::('e'::('n'::('a'::('n'::('c'::('e'::(' '::('e'::('x'::('p'::('a'::('n'::('s'::('i'::('o'::('n'::(' '::('f'::('u'::('e'::('l'::(' '::('e'::('x'::('h'::('a'::('u'::('s'::('t'::('e'::('d'::[])))))))))))))))))))))))))))))))))))))))))))))
    (fun fuel' ->
    fold_left (fun acc tok ->
      bind_res acc (fun found ->
        match tok with
        | EvCall (fn_nm, cid) ->
          let sk = (fn_nm, cid) in
          if existsb (site_key_eqb sk) seen
          then Inl
                 ('c'::('y'::('c'::('l'::('i'::('c'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[]))))))))))))))))))))))
          else (match assoc_site sk env.ege_results with
                | Some res ->
                  (match assoc_str res.ecr_callee env.ege_returns with
                   | Some ret ->
                     (match ret with
                      | [] ->
                        Inl
                          ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[])))))))))))))))))))))))
                      | _ :: _ ->
                        bind_res (ev_expand fuel' env (sk :: seen) ret)
                          (fun vals ->
                          fold_left (fun acc2 v ->
                            bind_res acc2 (fun f2 ->
                              match v with
                              | EvParam (_, idx) ->
                                (match nth_error res.ecr_args idx with
                                 | Some arg_toks ->
                                   (match arg_toks with
                                    | [] ->
                                      Inl
                                        ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::[])))))))))))))))))))))))))
                                    | _ :: _ ->
                                      bind_res
                                        (ev_expand fuel' env (sk :: seen)
                                          arg_toks)
                                        (fun rv -> Inr (ev_token_union rv f2)))
                                 | None -> Inr (ev_token_add v f2))
                              | _ -> Inr (ev_token_add v f2)))
                            vals (Inr found)))
                   | None ->
                     Inl
                       ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[]))))))))))))))))))))))))
                | None ->
                  Inl
                    ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[]))))))))))))))))))))))))
        | EvUnknown ->
          Inl
            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('r'::('o'::('v'::('e'::('n'::('a'::('n'::('c'::('e'::[])))))))))))))))))))))))))))
        | _ -> Inr (ev_token_add tok found)))
      ts (Inr []))
    fuel

(** val compute_func_tokens :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    (KeelIrAst.value_id * ev_token list) list **)

let compute_func_tokens f edge_xfers defs =
  let entry_seed =
    match filter (fun b -> (=) b.KeelIrAst.b_label f.KeelIrAst.fn_entry)
            f.KeelIrAst.fn_blocks with
    | [] -> []
    | eb :: _ ->
      snd
        (fold_left (fun pat pat0 ->
          let (idx, acc) = pat in
          let (v, t) = pat0 in
          let acc' =
            match t with
            | KeelIrAst.TEvidence _ ->
              (v, ((EvParam (f.KeelIrAst.fn_name, idx)) :: [])) :: acc
            | _ -> acc
          in
          ((Stdlib.Int.succ idx), acc')) eb.KeelIrAst.b_params (0, []))
  in
  let instr_seed =
    concat
      (map (fun b ->
        concat
          (map (fun i ->
            match i.KeelIrAst.i_op with
            | KeelIrAst.OpLiteral _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TUnit -> []
               | KeelIrAst.TBool -> []
               | KeelIrAst.TInt -> []
               | KeelIrAst.TFloat -> []
               | KeelIrAst.TRune -> []
               | KeelIrAst.TString -> []
               | KeelIrAst.TBytes -> []
               | KeelIrAst.TRange -> []
               | KeelIrAst.TFailure -> []
               | KeelIrAst.TNever -> []
               | KeelIrAst.TU8x16 -> []
               | KeelIrAst.TI32x4 -> []
               | KeelIrAst.TI64x2 -> []
               | KeelIrAst.TF64x2 -> []
               | KeelIrAst.TVar _ -> []
               | KeelIrAst.TOption _ -> []
               | KeelIrAst.TResult (_, _) -> []
               | KeelIrAst.TTuple _ -> []
               | KeelIrAst.TList _ -> []
               | KeelIrAst.TSet _ -> []
               | KeelIrAst.TMap (_, _) -> []
               | KeelIrAst.TMutList _ -> []
               | KeelIrAst.TMutSet _ -> []
               | KeelIrAst.TMutMap (_, _) -> []
               | KeelIrAst.TAtomic _ -> []
               | KeelIrAst.TMutex _ -> []
               | KeelIrAst.TChannel _ -> []
               | KeelIrAst.TTask _ -> []
               | KeelIrAst.TNominal (_, _) -> []
               | KeelIrAst.TFn (_, _, _, _) -> []
               | KeelIrAst.TScopedMut _ -> []
               | KeelIrAst.TScopedView (_, _) -> []
               | KeelIrAst.TScopedFn (_, _, _) -> []
               | KeelIrAst.TCell _ -> []
               | KeelIrAst.TEvidence _ ->
                 (i.KeelIrAst.i_dst, (EvUnknown :: [])) :: [])
            | KeelIrAst.OpCallDirect _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TEvidence _ ->
                 (i.KeelIrAst.i_dst, ((EvCall (f.KeelIrAst.fn_name,
                   i.KeelIrAst.i_dst)) :: [])) :: []
               | _ -> [])
            | KeelIrAst.OpEvidenceMake _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TEvidence _ ->
                 (i.KeelIrAst.i_dst, ((EvSite (f.KeelIrAst.fn_name,
                   i.KeelIrAst.i_dst)) :: [])) :: []
               | _ -> [])
            | _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TEvidence _ ->
                 (i.KeelIrAst.i_dst, (EvUnknown :: [])) :: []
               | _ -> []))
            b.KeelIrAst.b_code))
        f.KeelIrAst.fn_blocks)
  in
  let seed = app entry_seed instr_seed in
  let rec loop fuel m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun fuel' ->
      let (m', ch) =
        fold_left (fun pat pat0 ->
          let (cur, changed) = pat in
          let (src, dst) = pat0 in
          let stoks = lookup_site_tokens src cur in
          (match stoks with
           | [] -> (cur, changed)
           | _ :: _ ->
             let prev = lookup_site_tokens dst cur in
             let next = ev_token_union prev stoks in
             if ev_token_set_eqb prev next
             then (cur, changed)
             else (((dst,
                    next) :: (filter (fun p -> negb ((=) (fst p) dst)) cur)),
                    true)))
          edge_xfers (m, false)
      in
      if ch then loop fuel' m' else m')
      fuel
  in loop (Stdlib.Int.succ
       (mul (length defs) (Stdlib.Int.succ (Stdlib.Int.succ 0)))) seed

(** val witness_site_coherent :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    ev_graph_env -> char list list -> char list -> char list ->
    KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> site_key -> (char list, unit)
    sum **)

let witness_site_coherent schemas fns env caller_effs iface method0 req_args req_res sk =
  match assoc_site sk env.ege_sites with
  | Some sdef ->
    let target = append sdef.esd_owner (append ('.'::[]) method0) in
    let is_show =
      (&&) (KeelIrAst.str_eqb iface ('S'::('h'::('o'::('w'::[])))))
        (KeelIrAst.str_eqb method0 ('s'::('h'::('o'::('w'::[])))))
    in
    let is_eq =
      (&&) (KeelIrAst.str_eqb iface ('E'::('q'::[])))
        (KeelIrAst.str_eqb method0 ('e'::('q'::[])))
    in
    let is_hash =
      (&&)
        (KeelIrAst.str_eqb iface
          ('H'::('a'::('s'::('h'::('a'::('b'::('l'::('e'::[])))))))))
        (KeelIrAst.str_eqb method0 ('h'::('a'::('s'::('h'::[])))))
    in
    (match lookup_func target fns with
     | Some tf ->
       bind_res (inst_signature tf (app sdef.esd_deps req_args) req_res)
         (fun bd ->
         let row = subst_effs bd.bd_effects (func_declared_row tf) in
         bind_res
           (if (||) is_eq ((||) is_hash is_show)
            then check_cond ((=) (length row) 0)
                   ('p'::('r'::('e'::('l'::('u'::('d'::('e'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('p'::('u'::('r'::('e'::[])))))))))))))))))))))))))))))))))))
            else Inr ())
           (fun _ ->
           check_cond (KeelIrAst.eff_subb row caller_effs)
             ('c'::('a'::('l'::('l'::('e'::('r'::(' '::('i'::('s'::(' '::('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('f'::('o'::('r'::(' '::('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::[])))))))))))))))))))))))))))))))))))))))))))
     | None ->
       (match req_args with
        | [] ->
          Inl
            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[]))))))))))))))))))))))
        | a0 :: l ->
          (match l with
           | [] ->
             if (&&) is_show (KeelIrAst.ir_ty_fits KeelIrAst.TString req_res)
             then require_cap schemas fns CapShow a0
             else Inl
                    ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[]))))))))))))))))))))))
           | a1 :: l0 ->
             (match l0 with
              | [] ->
                if (&&) is_eq
                     ((&&) (KeelIrAst.ir_ty_eqb a0 a1)
                       (KeelIrAst.ir_ty_fits KeelIrAst.TBool req_res))
                then require_cap schemas fns CapEqOnly a0
                else if (&&) is_hash
                          ((&&)
                            (KeelIrAst.ir_ty_eqb a1 (KeelIrAst.TScopedView
                              (('H'::('a'::('s'::('h'::('S'::('t'::('a'::('t'::('e'::[]))))))))),
                              [])))
                            (KeelIrAst.ir_ty_fits KeelIrAst.TUnit req_res))
                     then require_cap schemas fns CapHashOnly a0
                     else Inl
                            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[]))))))))))))))))))))))
              | _ :: _ ->
                Inl
                  ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('m'::('e'::('t'::('h'::('o'::('d'::[]))))))))))))))))))))))))))
  | None ->
    Inl
      ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('s'::('i'::('t'::('e'::[])))))))))))))))))))))

(** val lookup_block :
    int -> KeelIrAst.ir_block list -> KeelIrAst.ir_block option **)

let rec lookup_block lbl = function
| [] -> None
| b :: rest ->
  if (=) lbl b.KeelIrAst.b_label then Some b else lookup_block lbl rest

(** val func_defs :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list **)

let func_defs f =
  concat
    (map (fun b ->
      app b.KeelIrAst.b_params
        (map (fun i -> (i.KeelIrAst.i_dst, i.KeelIrAst.i_ty))
          b.KeelIrAst.b_code))
      f.KeelIrAst.fn_blocks)

(** val callback_effects : KeelIrAst.ir_ty -> char list list **)

let callback_effects = function
| KeelIrAst.TFn (_, _, _, es) -> es
| KeelIrAst.TScopedFn (_, _, es) -> es
| _ -> []

(** val may_suspend_eff : char list list -> char list -> bool **)

let may_suspend_eff eff_params e =
  (||) (KeelIrAst.str_eqb e ('A'::('s'::('y'::('n'::('c'::[]))))))
    (KeelIrAst.str_mem e eff_params)

(** val collect_eff_bindings :
    char list list -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list ->
    (char list * char list list) list **)

let rec collect_eff_bindings eparams ps args =
  match ps with
  | [] -> []
  | i :: pr ->
    (match i with
     | KeelIrAst.TFn (_, _, _, pes) ->
       (match args with
        | [] -> []
        | i0 :: ar ->
          (match i0 with
           | KeelIrAst.TFn (_, _, _, aes) ->
             let here =
               concat
                 (map (fun pe ->
                   if KeelIrAst.str_mem pe eparams
                   then (pe, aes) :: []
                   else []) pes)
             in
             app here (collect_eff_bindings eparams pr ar)
           | KeelIrAst.TScopedFn (_, _, aes) ->
             let here =
               concat
                 (map (fun pe ->
                   if KeelIrAst.str_mem pe eparams
                   then (pe, aes) :: []
                   else []) pes)
             in
             app here (collect_eff_bindings eparams pr ar)
           | _ -> collect_eff_bindings eparams pr ar))
     | KeelIrAst.TScopedFn (_, _, pes) ->
       (match args with
        | [] -> []
        | i0 :: ar ->
          (match i0 with
           | KeelIrAst.TFn (_, _, _, aes) ->
             let here =
               concat
                 (map (fun pe ->
                   if KeelIrAst.str_mem pe eparams
                   then (pe, aes) :: []
                   else []) pes)
             in
             app here (collect_eff_bindings eparams pr ar)
           | KeelIrAst.TScopedFn (_, _, aes) ->
             let here =
               concat
                 (map (fun pe ->
                   if KeelIrAst.str_mem pe eparams
                   then (pe, aes) :: []
                   else []) pes)
             in
             app here (collect_eff_bindings eparams pr ar)
           | _ -> collect_eff_bindings eparams pr ar))
     | _ ->
       (match args with
        | [] -> []
        | _ :: ar -> collect_eff_bindings eparams pr ar))

(** val subst_eff_row :
    (char list * char list list) list -> char list list -> char list list **)

let subst_eff_row binds effs =
  concat
    (map (fun e ->
      let matches =
        concat
          (map (fun p -> if KeelIrAst.str_eqb (fst p) e then snd p else [])
            binds)
      in
      (match matches with
       | [] -> e :: []
       | _ :: _ -> matches))
      effs)

(** val call_direct_effs :
    KeelIrAst.ir_func -> KeelIrAst.ir_ty list -> char list list **)

let call_direct_effs callee arg_tys =
  let raw =
    match callee.KeelIrAst.fn_declared with
    | Some d -> d
    | None -> callee.KeelIrAst.fn_effects
  in
  let binds =
    collect_eff_bindings callee.KeelIrAst.fn_eff_params
      callee.KeelIrAst.fn_params arg_tys
  in
  subst_eff_row binds raw

(** val instr_may_suspend :
    KeelIrAst.ir_func list -> char list list ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.ir_instr -> bool **)

let instr_may_suspend fns caller_eparams defs i =
  if KeelIrAst.intrinsic_may_suspend i.KeelIrAst.i_op
  then true
  else (match i.KeelIrAst.i_op with
        | KeelIrAst.OpCollectionOp op ->
          (match i.KeelIrAst.i_args with
           | [] -> false
           | _ :: l ->
             (match l with
              | [] -> false
              | cb :: l0 ->
                (match l0 with
                 | [] ->
                   if (||) (KeelIrAst.str_eqb op ('m'::('a'::('p'::[]))))
                        (KeelIrAst.str_eqb op
                          ('f'::('o'::('r'::('_'::('e'::('a'::('c'::('h'::[])))))))))
                   then (match assoc_nat cb defs with
                         | Some ty ->
                           existsb (may_suspend_eff caller_eparams)
                             (callback_effects ty)
                         | None -> false)
                   else false
                 | _ :: _ -> false)))
        | KeelIrAst.OpCallDirect name ->
          (match lookup_func name fns with
           | Some callee ->
             let arg_tys =
               map (fun v ->
                 match assoc_nat v defs with
                 | Some t -> t
                 | None -> KeelIrAst.TUnit) i.KeelIrAst.i_args
             in
             let effs =
               match inst_signature callee arg_tys i.KeelIrAst.i_ty with
               | Inl _ -> call_direct_effs callee arg_tys
               | Inr bd -> subst_effs bd.bd_effects (func_declared_row callee)
             in
             existsb (may_suspend_eff caller_eparams) effs
           | None -> false)
        | KeelIrAst.OpCallIndirect ->
          (match i.KeelIrAst.i_args with
           | [] -> false
           | cb :: _ ->
             (match assoc_nat cb defs with
              | Some ty ->
                existsb (may_suspend_eff caller_eparams) (callback_effects ty)
              | None -> false))
        | KeelIrAst.OpDeferPush ->
          (match i.KeelIrAst.i_args with
           | [] -> false
           | cb :: _ ->
             (match assoc_nat cb defs with
              | Some ty ->
                existsb (may_suspend_eff caller_eparams) (callback_effects ty)
              | None -> false))
        | _ -> false)

(** val is_scoped_handle_ty : KeelIrAst.ir_ty -> bool **)

let is_scoped_handle_ty = function
| KeelIrAst.TScopedMut _ -> true
| KeelIrAst.TScopedView (_, _) -> true
| _ -> false

(** val is_cell_ty : KeelIrAst.ir_ty -> bool **)

let is_cell_ty = function
| KeelIrAst.TCell _ -> true
| _ -> false

(** val func_edge_transfers :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list **)

let func_edge_transfers f =
  let add_edge = fun e ->
    match lookup_block (fst e) f.KeelIrAst.fn_blocks with
    | Some b -> combine (snd e) (map fst b.KeelIrAst.b_params)
    | None -> []
  in
  concat
    (map (fun b ->
      match b.KeelIrAst.b_term with
      | KeelIrAst.TGoto e -> add_edge e
      | KeelIrAst.TBranch (_, e1, e2) -> app (add_edge e1) (add_edge e2)
      | KeelIrAst.TSwitchTag (_, cs, d) ->
        app (concat (map (fun p -> add_edge (snd p)) cs)) (add_edge d)
      | KeelIrAst.TTailSelf vs -> add_edge (f.KeelIrAst.fn_entry, vs)
      | _ -> []) f.KeelIrAst.fn_blocks)

(** val func_closure_transfers :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list **)

let func_closure_transfers f =
  concat
    (map (fun b ->
      concat
        (map (fun i ->
          match i.KeelIrAst.i_op with
          | KeelIrAst.OpClosureMake _ ->
            map (fun src -> (src, i.KeelIrAst.i_dst)) i.KeelIrAst.i_args
          | _ -> []) b.KeelIrAst.b_code))
      f.KeelIrAst.fn_blocks)

(** val propagate_nat_set :
    int -> (KeelIrAst.value_id * KeelIrAst.value_id) list ->
    KeelIrAst.value_id list -> KeelIrAst.value_id list **)

let rec propagate_nat_set fuel edges s =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> s)
    (fun fuel' ->
    let (s', changed) =
      fold_left (fun pat pat0 ->
        let (cur, ch) = pat in
        let (src, dst) = pat0 in
        if (&&) (nat_mem src cur) (negb (nat_mem dst cur))
        then ((dst :: cur), true)
        else (cur, ch)) edges (s, false)
    in
    if changed then propagate_nat_set fuel' edges s' else s')
    fuel

(** val compute_scoped_origins :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    KeelIrAst.value_id list **)

let compute_scoped_origins f defs =
  let edge_xfers = func_edge_transfers f in
  let clos_xfers = func_closure_transfers f in
  let cell_seed =
    concat
      (map (fun pat ->
        let (v, t) = pat in if is_cell_ty t then v :: [] else []) defs)
  in
  let cells =
    propagate_nat_set (Stdlib.Int.succ (length defs)) edge_xfers cell_seed
  in
  let entry_scoped_seed =
    match lookup_block f.KeelIrAst.fn_entry f.KeelIrAst.fn_blocks with
    | Some eb ->
      concat
        (map (fun pat ->
          let (v, t) = pat in
          if (||) (KeelIrAst.is_scoped_ty t) (is_cell_ty t)
          then v :: []
          else []) eb.KeelIrAst.b_params)
    | None -> []
  in
  let handle_seed =
    concat
      (map (fun pat ->
        let (v, t) = pat in if is_scoped_handle_ty t then v :: [] else [])
        defs)
  in
  let cap_from_cells =
    concat
      (map (fun pat ->
        let (src, dst) = pat in if nat_mem src cells then dst :: [] else [])
        clos_xfers)
  in
  let seed =
    nat_union entry_scoped_seed (nat_union handle_seed cap_from_cells)
  in
  propagate_nat_set (Stdlib.Int.succ (length defs))
    (app edge_xfers clos_xfers) seed

(** val compute_evidence_origins :
    KeelIrAst.ir_func -> KeelIrAst.value_id list **)

let compute_evidence_origins f =
  let entry_seed =
    match lookup_block f.KeelIrAst.fn_entry f.KeelIrAst.fn_blocks with
    | Some eb ->
      concat
        (map (fun pat ->
          let (v, t) = pat in
          (match t with
           | KeelIrAst.TUnit -> []
           | KeelIrAst.TBool -> []
           | KeelIrAst.TInt -> []
           | KeelIrAst.TFloat -> []
           | KeelIrAst.TRune -> []
           | KeelIrAst.TString -> []
           | KeelIrAst.TBytes -> []
           | KeelIrAst.TRange -> []
           | KeelIrAst.TFailure -> []
           | KeelIrAst.TNever -> []
           | KeelIrAst.TU8x16 -> []
           | KeelIrAst.TI32x4 -> []
           | KeelIrAst.TI64x2 -> []
           | KeelIrAst.TF64x2 -> []
           | KeelIrAst.TVar _ -> []
           | KeelIrAst.TOption _ -> []
           | KeelIrAst.TResult (_, _) -> []
           | KeelIrAst.TTuple _ -> []
           | KeelIrAst.TList _ -> []
           | KeelIrAst.TSet _ -> []
           | KeelIrAst.TMap (_, _) -> []
           | KeelIrAst.TMutList _ -> []
           | KeelIrAst.TMutSet _ -> []
           | KeelIrAst.TMutMap (_, _) -> []
           | KeelIrAst.TAtomic _ -> []
           | KeelIrAst.TMutex _ -> []
           | KeelIrAst.TChannel _ -> []
           | KeelIrAst.TTask _ -> []
           | KeelIrAst.TNominal (_, _) -> []
           | KeelIrAst.TFn (_, _, _, _) -> []
           | KeelIrAst.TScopedMut _ -> []
           | KeelIrAst.TScopedView (_, _) -> []
           | KeelIrAst.TScopedFn (_, _, _) -> []
           | KeelIrAst.TCell _ -> []
           | KeelIrAst.TEvidence _ -> v :: []))
          eb.KeelIrAst.b_params)
    | None -> []
  in
  let instr_seed =
    concat
      (map (fun b ->
        concat
          (map (fun i ->
            match i.KeelIrAst.i_op with
            | KeelIrAst.OpLiteral _ -> []
            | KeelIrAst.OpConstGet _ -> []
            | KeelIrAst.OpUnary _ -> []
            | KeelIrAst.OpBinary _ -> []
            | KeelIrAst.OpIo _ -> []
            | KeelIrAst.OpAsyncIo _ -> []
            | KeelIrAst.OpInt _ -> []
            | KeelIrAst.OpString _ -> []
            | KeelIrAst.OpTupleMake -> []
            | KeelIrAst.OpTupleGet _ -> []
            | KeelIrAst.OpConstruct _ -> []
            | KeelIrAst.OpFieldGet _ -> []
            | KeelIrAst.OpFieldSet _ -> []
            | KeelIrAst.OpCopy _ -> []
            | KeelIrAst.OpVariant (_, _) -> []
            | KeelIrAst.OpTagIs _ -> []
            | KeelIrAst.OpPayload _ -> []
            | KeelIrAst.OpListMake -> []
            | KeelIrAst.OpIndex -> []
            | KeelIrAst.OpCollectionNew -> []
            | KeelIrAst.OpCollectionOp _ -> []
            | KeelIrAst.OpBuilderNew -> []
            | KeelIrAst.OpBuilderOp _ -> []
            | KeelIrAst.OpBuilderFreeze -> []
            | KeelIrAst.OpSliceBorrow -> []
            | KeelIrAst.OpSliceOp _ -> []
            | KeelIrAst.OpCellNew -> []
            | KeelIrAst.OpCellGet -> []
            | KeelIrAst.OpCellSet -> []
            | KeelIrAst.OpClosureMake _ -> []
            | KeelIrAst.OpCallDirect _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TUnit -> []
               | KeelIrAst.TBool -> []
               | KeelIrAst.TInt -> []
               | KeelIrAst.TFloat -> []
               | KeelIrAst.TRune -> []
               | KeelIrAst.TString -> []
               | KeelIrAst.TBytes -> []
               | KeelIrAst.TRange -> []
               | KeelIrAst.TFailure -> []
               | KeelIrAst.TNever -> []
               | KeelIrAst.TU8x16 -> []
               | KeelIrAst.TI32x4 -> []
               | KeelIrAst.TI64x2 -> []
               | KeelIrAst.TF64x2 -> []
               | KeelIrAst.TVar _ -> []
               | KeelIrAst.TOption _ -> []
               | KeelIrAst.TResult (_, _) -> []
               | KeelIrAst.TTuple _ -> []
               | KeelIrAst.TList _ -> []
               | KeelIrAst.TSet _ -> []
               | KeelIrAst.TMap (_, _) -> []
               | KeelIrAst.TMutList _ -> []
               | KeelIrAst.TMutSet _ -> []
               | KeelIrAst.TMutMap (_, _) -> []
               | KeelIrAst.TAtomic _ -> []
               | KeelIrAst.TMutex _ -> []
               | KeelIrAst.TChannel _ -> []
               | KeelIrAst.TTask _ -> []
               | KeelIrAst.TNominal (_, _) -> []
               | KeelIrAst.TFn (_, _, _, _) -> []
               | KeelIrAst.TScopedMut _ -> []
               | KeelIrAst.TScopedView (_, _) -> []
               | KeelIrAst.TScopedFn (_, _, _) -> []
               | KeelIrAst.TCell _ -> []
               | KeelIrAst.TEvidence _ -> i.KeelIrAst.i_dst :: [])
            | KeelIrAst.OpEvidenceMake _ ->
              (match i.KeelIrAst.i_ty with
               | KeelIrAst.TEvidence _ -> i.KeelIrAst.i_dst :: []
               | _ -> [])
            | _ -> []) b.KeelIrAst.b_code))
        f.KeelIrAst.fn_blocks)
  in
  let seed = nat_union entry_seed instr_seed in
  propagate_nat_set (Stdlib.Int.succ (length (func_defs f)))
    (func_edge_transfers f) seed

(** val compute_tag_predicates :
    KeelIrAst.ir_func ->
    (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list **)

let compute_tag_predicates f =
  concat
    (map (fun b ->
      concat
        (map (fun i ->
          match i.KeelIrAst.i_op with
          | KeelIrAst.OpTagIs tag ->
            (match i.KeelIrAst.i_args with
             | [] -> []
             | scrut :: l ->
               (match l with
                | [] -> (i.KeelIrAst.i_dst, (scrut, tag)) :: []
                | _ :: _ -> []))
          | _ -> []) b.KeelIrAst.b_code))
      f.KeelIrAst.fn_blocks)

(** val func_invokes_file_unlock : KeelIrAst.ir_func -> bool **)

let func_invokes_file_unlock f =
  match lookup_block f.KeelIrAst.fn_entry f.KeelIrAst.fn_blocks with
  | Some eb ->
    (match eb.KeelIrAst.b_params with
     | [] -> false
     | i :: l ->
       let (p0, i0) = i in
       (match i0 with
        | KeelIrAst.TInt ->
          (match l with
           | [] ->
             existsb (fun b ->
               existsb (fun i1 ->
                 match i1.KeelIrAst.i_op with
                 | KeelIrAst.OpIo op ->
                   (match i1.KeelIrAst.i_args with
                    | [] -> false
                    | a0 :: l0 ->
                      (match l0 with
                       | [] ->
                         (&&)
                           (KeelIrAst.str_eqb op
                             ('f'::('i'::('l'::('e'::('_'::('u'::('n'::('l'::('o'::('c'::('k'::[]))))))))))))
                           ((=) a0 p0)
                       | _ :: _ -> false))
                 | _ -> false) b.KeelIrAst.b_code)
               f.KeelIrAst.fn_blocks
           | _ :: _ -> false)
        | _ -> false))
  | None -> false

(** val compute_unlock_guards :
    KeelIrAst.ir_func list -> KeelIrAst.ir_func ->
    (KeelIrAst.value_id * KeelIrAst.value_id) list **)

let compute_unlock_guards fns f =
  let payload_src =
    concat
      (map (fun b ->
        concat
          (map (fun i ->
            match i.KeelIrAst.i_op with
            | KeelIrAst.OpLiteral _ -> []
            | KeelIrAst.OpConstGet _ -> []
            | KeelIrAst.OpUnary _ -> []
            | KeelIrAst.OpBinary _ -> []
            | KeelIrAst.OpIo _ -> []
            | KeelIrAst.OpAsyncIo _ -> []
            | KeelIrAst.OpInt _ -> []
            | KeelIrAst.OpString _ -> []
            | KeelIrAst.OpTupleMake -> []
            | KeelIrAst.OpTupleGet _ -> []
            | KeelIrAst.OpConstruct _ -> []
            | KeelIrAst.OpFieldGet _ -> []
            | KeelIrAst.OpFieldSet _ -> []
            | KeelIrAst.OpCopy _ -> []
            | KeelIrAst.OpVariant (_, _) -> []
            | KeelIrAst.OpTagIs _ -> []
            | KeelIrAst.OpPayload idx ->
              ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                 (fun _ ->
                 match i.KeelIrAst.i_args with
                 | [] -> []
                 | lock_id :: l ->
                   (match l with
                    | [] -> (i.KeelIrAst.i_dst, lock_id) :: []
                    | _ :: _ -> []))
                 (fun _ -> [])
                 idx)
            | _ -> []) b.KeelIrAst.b_code))
        f.KeelIrAst.fn_blocks)
  in
  concat
    (map (fun b ->
      concat
        (map (fun i ->
          match i.KeelIrAst.i_op with
          | KeelIrAst.OpClosureMake target ->
            (match i.KeelIrAst.i_args with
             | [] -> []
             | tok :: l ->
               (match l with
                | [] ->
                  (match lookup_func target fns with
                   | Some tf ->
                     if func_invokes_file_unlock tf
                     then (match assoc_nat tok payload_src with
                           | Some lock_id ->
                             (i.KeelIrAst.i_dst, lock_id) :: []
                           | None -> (i.KeelIrAst.i_dst, tok) :: [])
                     else []
                   | None -> [])
                | _ :: _ -> []))
          | _ -> []) b.KeelIrAst.b_code))
      f.KeelIrAst.fn_blocks)

(** val mark_scoped_stale :
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> KeelIrAst.value_id list -> KeelIrAst.value_id
    list **)

let mark_scoped_stale defs scoped_ids defined stale =
  fold_right (fun v acc ->
    let ty_scoped =
      match assoc_nat v defs with
      | Some t -> KeelIrAst.is_scoped_ty t
      | None -> false
    in
    if (||) ty_scoped (nat_mem v scoped_ids) then nat_add v acc else acc)
    stale defined

type ir_guard =
| GCleanup of bool
| GHandler of int

(** val guard_is_scoped_cleanup : ir_guard -> bool **)

let guard_is_scoped_cleanup = function
| GCleanup scoped_cap -> scoped_cap
| GHandler _ -> false

(** val guard_eqb : ir_guard -> ir_guard -> bool **)

let guard_eqb a b =
  match a with
  | GCleanup x -> (match b with
                   | GCleanup y -> eqb x y
                   | GHandler _ -> false)
  | GHandler x -> (match b with
                   | GCleanup _ -> false
                   | GHandler y -> (=) x y)

(** val guards_eqb : ir_guard list -> ir_guard list -> bool **)

let rec guards_eqb xs ys =
  match xs with
  | [] -> (match ys with
           | [] -> true
           | _ :: _ -> false)
  | a :: r1 ->
    (match ys with
     | [] -> false
     | b :: r2 -> (&&) (guard_eqb a b) (guards_eqb r1 r2))

(** val merge_guards :
    ir_guard list -> ir_guard list -> ir_guard list option **)

let rec merge_guards xs ys =
  match xs with
  | [] -> (match ys with
           | [] -> Some []
           | _ :: _ -> None)
  | i :: r1 ->
    (match i with
     | GCleanup a ->
       (match ys with
        | [] -> None
        | i0 :: r2 ->
          (match i0 with
           | GCleanup b ->
             (match merge_guards r1 r2 with
              | Some r -> Some ((GCleanup ((||) a b)) :: r)
              | None -> None)
           | GHandler _ -> None))
     | GHandler a ->
       (match ys with
        | [] -> None
        | i0 :: r2 ->
          (match i0 with
           | GCleanup _ -> None
           | GHandler b ->
             if (=) a b
             then (match merge_guards r1 r2 with
                   | Some r -> Some ((GHandler a) :: r)
                   | None -> None)
             else None)))

type block_in = { bi_def : KeelIrAst.value_id list;
                  bi_stale : KeelIrAst.value_id list;
                  bi_guards : ir_guard list; bi_tags : tag_facts;
                  bi_locks : KeelIrAst.value_id list }

type incoming_map = (int * block_in) list

(** val upsert_incoming : int -> block_in -> incoming_map -> incoming_map **)

let rec upsert_incoming lbl bi = function
| [] -> (lbl, bi) :: []
| p :: rest ->
  let (k, v) = p in
  if (=) k lbl
  then (k, bi) :: rest
  else (k, v) :: (upsert_incoming lbl bi rest)

(** val arrive_edge :
    KeelIrAst.ir_func -> int -> KeelIrAst.value_id list -> KeelIrAst.value_id
    list -> ir_guard list -> tag_facts -> KeelIrAst.value_id list ->
    incoming_map -> incoming_map * bool **)

let arrive_edge f lbl def_out stale_out guards_out tags_out locks_out inc =
  match lookup_block lbl f.KeelIrAst.fn_blocks with
  | Some b ->
    let def_b =
      fold_right (fun p acc -> nat_add (fst p) acc) def_out
        b.KeelIrAst.b_params
    in
    let stale_b =
      fold_right (fun p acc -> nat_remove (fst p) acc) stale_out
        b.KeelIrAst.b_params
    in
    (match assoc_nat lbl inc with
     | Some prev ->
       let common = nat_inter def_b prev.bi_def in
       let merged_stale = nat_inter common (nat_union prev.bi_stale stale_b)
       in
       let merged_guards =
         match merge_guards prev.bi_guards guards_out with
         | Some gs -> gs
         | None -> prev.bi_guards
       in
       let merged_tags = tag_merge prev.bi_tags tags_out in
       let merged_locks = nat_inter common (nat_union prev.bi_locks locks_out)
       in
       let changed =
         (||)
           ((||) (negb (nat_set_eqb common prev.bi_def))
             (negb (nat_set_eqb merged_stale prev.bi_stale)))
           ((||) (negb (guards_eqb merged_guards prev.bi_guards))
             ((||) (negb (tag_facts_eqb merged_tags prev.bi_tags))
               (negb (nat_set_eqb merged_locks prev.bi_locks))))
       in
       if changed
       then ((upsert_incoming lbl { bi_def = common; bi_stale = merged_stale;
               bi_guards = merged_guards; bi_tags = merged_tags; bi_locks =
               merged_locks } inc),
              true)
       else (inc, false)
     | None ->
       let bi = { bi_def = def_b; bi_stale = (nat_inter def_b stale_b);
         bi_guards = guards_out; bi_tags = tags_out; bi_locks =
         (nat_inter def_b locks_out) }
       in
       ((upsert_incoming lbl bi inc), true))
  | None -> (inc, false)

(** val step_guards :
    KeelIrAst.value_id list -> ir_guard list -> KeelIrAst.ir_instr ->
    ir_guard list **)

let step_guards scoped_ids guards i =
  match i.KeelIrAst.i_op with
  | KeelIrAst.OpDeferPush ->
    (match i.KeelIrAst.i_args with
     | [] -> guards
     | cb_id :: l ->
       (match l with
        | [] -> (GCleanup (nat_mem cb_id scoped_ids)) :: guards
        | _ :: _ -> guards))
  | KeelIrAst.OpDeferRun ->
    (match i.KeelIrAst.i_args with
     | [] ->
       (match guards with
        | [] -> guards
        | i0 :: rest ->
          (match i0 with
           | GCleanup _ -> rest
           | GHandler _ -> guards))
     | _ :: _ -> guards)
  | KeelIrAst.OpRecoverEnter hlbl ->
    (match i.KeelIrAst.i_args with
     | [] -> (GHandler hlbl) :: guards
     | _ :: _ -> guards)
  | KeelIrAst.OpRecoverExit ->
    (match i.KeelIrAst.i_args with
     | [] ->
       (match guards with
        | [] -> guards
        | i0 :: rest ->
          (match i0 with
           | GCleanup _ -> guards
           | GHandler _ -> rest))
     | _ :: _ -> guards)
  | _ -> guards

(** val step_tags : tag_facts -> KeelIrAst.ir_instr -> tag_facts **)

let step_tags facts i =
  match i.KeelIrAst.i_op with
  | KeelIrAst.OpVariant (_, tag) ->
    tag_assign facts i.KeelIrAst.i_dst (Some (tag :: []))
  | _ -> tag_assign facts i.KeelIrAst.i_dst None

(** val step_locks :
    (KeelIrAst.value_id * KeelIrAst.value_id) list -> KeelIrAst.value_id list
    -> KeelIrAst.ir_instr -> KeelIrAst.value_id list **)

let step_locks unlock_map locks i =
  match i.KeelIrAst.i_op with
  | KeelIrAst.OpIo op ->
    if KeelIrAst.str_eqb op
         ('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::[])))))))))
    then nat_add i.KeelIrAst.i_dst locks
    else locks
  | KeelIrAst.OpDeferPush ->
    (match i.KeelIrAst.i_args with
     | [] -> locks
     | cb_id :: l ->
       (match l with
        | [] ->
          (match assoc_nat cb_id unlock_map with
           | Some lock_id -> nat_remove lock_id locks
           | None -> locks)
        | _ :: _ -> locks))
  | _ -> locks

(** val step_instr_state :
    KeelIrAst.ir_func list -> char list list ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    ((KeelIrAst.value_id list * KeelIrAst.value_id list) * ir_guard list) ->
    KeelIrAst.ir_instr -> (KeelIrAst.value_id list * KeelIrAst.value_id
    list) * ir_guard list **)

let step_instr_state fns caller_eparams defs scoped_ids st i =
  let (p, guards) = st in
  let (d, stale) = p in
  let guards1 = step_guards scoped_ids guards i in
  let stale1 =
    if instr_may_suspend fns caller_eparams defs i
    then mark_scoped_stale defs scoped_ids d stale
    else stale
  in
  let stale2 = nat_remove i.KeelIrAst.i_dst stale1 in
  let d1 = nat_add i.KeelIrAst.i_dst d in ((d1, stale2), guards1)

(** val step_instr_full :
    KeelIrAst.ir_func list -> char list list ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    (KeelIrAst.value_id * KeelIrAst.value_id) list -> ((((KeelIrAst.value_id
    list * KeelIrAst.value_id list) * ir_guard
    list) * tag_facts) * KeelIrAst.value_id list) -> KeelIrAst.ir_instr ->
    (((KeelIrAst.value_id list * KeelIrAst.value_id list) * ir_guard
    list) * tag_facts) * KeelIrAst.value_id list **)

let step_instr_full fns caller_eparams defs scoped_ids unlock_map st i =
  let (p, locks) = st in
  let (p0, facts) = p in
  (((step_instr_state fns caller_eparams defs scoped_ids p0 i),
  (step_tags facts i)), (step_locks unlock_map locks i))

(** val edge_tags_for :
    KeelIrAst.ir_func -> int -> KeelIrAst.value_id list -> tag_facts ->
    tag_facts **)

let edge_tags_for f lbl args facts =
  match lookup_block lbl f.KeelIrAst.fn_blocks with
  | Some dest -> tag_edge facts dest.KeelIrAst.b_params args
  | None -> facts

(** val step_block_flow :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    KeelIrAst.value_id list ->
    (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list ->
    (KeelIrAst.value_id * KeelIrAst.value_id) list -> KeelIrAst.ir_block ->
    incoming_map -> incoming_map * bool **)

let step_block_flow schemas fns f defs scoped_ids preds unlock_map b inc =
  match assoc_nat b.KeelIrAst.b_label inc with
  | Some bi ->
    let (p, ch_rec) =
      fold_left (fun pat i ->
        let (y, ch_cur) = pat in
        let (y0, inc_cur) = y in
        let (y1, lks) = y0 in
        let (y2, tgs) = y1 in
        let (y3, gs) = y2 in
        let (d, st) = y3 in
        (match i.KeelIrAst.i_op with
         | KeelIrAst.OpRecoverEnter hlbl ->
           let (inc2, ch2) = arrive_edge f hlbl d st gs tgs lks inc_cur in
           let ch1 = (||) ch_cur ch2 in
           (((step_instr_full fns f.KeelIrAst.fn_eff_params defs scoped_ids
               unlock_map ((((d, st), gs), tgs), lks) i),
           inc2), ch1)
         | _ ->
           (((step_instr_full fns f.KeelIrAst.fn_eff_params defs scoped_ids
               unlock_map ((((d, st), gs), tgs), lks) i),
             inc_cur), ch_cur)))
        b.KeelIrAst.b_code ((((((bi.bi_def, bi.bi_stale), bi.bi_guards),
        bi.bi_tags), bi.bi_locks), inc), false)
    in
    let (p0, inc_rec) = p in
    let (p1, locks_end) = p0 in
    let (p2, tags_end) = p1 in
    let (p3, guards_end) = p2 in
    let (def_end, stale_end) = p3 in
    let push_edge = fun acc e tgs lks ->
      let (m, ch) = acc in
      let (m', ch') =
        arrive_edge f (fst e) def_end stale_end guards_end
          (edge_tags_for f (fst e) (snd e) tgs) lks m
      in
      (m', ((||) ch ch'))
    in
    (match b.KeelIrAst.b_term with
     | KeelIrAst.TGoto e -> push_edge (inc_rec, ch_rec) e tags_end locks_end
     | KeelIrAst.TBranch (cond, e1, e2) ->
       (match assoc_nat cond preds with
        | Some p4 ->
          let (scrut, tag) = p4 in
          (match assoc_nat scrut defs with
           | Some sty ->
             (match tag_cases schemas sty with
              | Some all ->
                let t_yes = tag_restrict tags_end scrut (tag :: []) in
                let t_no =
                  tag_restrict tags_end scrut (tag_except all (tag :: []))
                in
                let l_no =
                  if KeelIrAst.str_eqb tag ('O'::('k'::[]))
                  then nat_remove scrut locks_end
                  else locks_end
                in
                let r1 = push_edge (inc_rec, ch_rec) e1 t_yes locks_end in
                push_edge r1 e2 t_no l_no
              | None ->
                push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end)
                  e2 tags_end locks_end)
           | None ->
             push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end) e2
               tags_end locks_end)
        | None ->
          push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end) e2
            tags_end locks_end)
     | KeelIrAst.TSwitchTag (scrut, cs, d) ->
       (match assoc_nat scrut defs with
        | Some sty ->
          (match tag_cases schemas sty with
           | Some all ->
             let r1 =
               fold_left (fun acc pat ->
                 let (tag, e) = pat in
                 push_edge acc e (tag_restrict tags_end scrut (tag :: []))
                   locks_end)
                 cs (inc_rec, ch_rec)
             in
             push_edge r1 d
               (tag_restrict tags_end scrut (tag_except all (map fst cs)))
               locks_end
           | None ->
             let r1 =
               fold_left (fun acc pat ->
                 let (_, e) = pat in push_edge acc e tags_end locks_end) cs
                 (inc_rec, ch_rec)
             in
             push_edge r1 d tags_end locks_end)
        | None ->
          let r1 =
            fold_left (fun acc pat ->
              let (_, e) = pat in push_edge acc e tags_end locks_end) cs
              (inc_rec, ch_rec)
          in
          push_edge r1 d tags_end locks_end)
     | _ -> (inc_rec, ch_rec))
  | None -> (inc, false)

(** val compute_flow_loop :
    int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list
    -> KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    KeelIrAst.value_id list ->
    (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list ->
    (KeelIrAst.value_id * KeelIrAst.value_id) list -> incoming_map ->
    incoming_map **)

let rec compute_flow_loop fuel schemas fns f defs scoped_ids preds unlock_map inc =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> inc)
    (fun fuel' ->
    let (inc', changed) =
      fold_left (fun pat b ->
        let (m, ch) = pat in
        let (m1, ch1) =
          step_block_flow schemas fns f defs scoped_ids preds unlock_map b m
        in
        (m1, ((||) ch ch1))) f.KeelIrAst.fn_blocks (inc, false)
    in
    if changed
    then compute_flow_loop fuel' schemas fns f defs scoped_ids preds
           unlock_map inc'
    else inc')
    fuel

(** val compute_incoming_full :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    KeelIrAst.value_id list -> incoming_map **)

let compute_incoming_full schemas fns f defs scoped_ids =
  let preds = compute_tag_predicates f in
  let unlock_map = compute_unlock_guards fns f in
  let (inc0, _) = arrive_edge f f.KeelIrAst.fn_entry [] [] [] [] [] [] in
  let fuel = Stdlib.Int.succ
    (mul (length f.KeelIrAst.fn_blocks) (Stdlib.Int.succ
      (add (length defs) (length preds))))
  in
  compute_flow_loop fuel schemas fns f defs scoped_ids preds unlock_map inc0

(** val compute_incoming :
    KeelIrAst.ir_program -> KeelIrAst.ir_func ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    incoming_map **)

let compute_incoming p f defs scoped_ids =
  compute_incoming_full p.KeelIrAst.p_schemas p.KeelIrAst.p_functions f defs
    scoped_ids

(** val check_operand :
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> KeelIrAst.value_id -> (char list,
    KeelIrAst.ir_ty) sum **)

let check_operand defs defined stale v =
  bind_res
    (check_cond (nat_mem v defined)
      ('u'::('n'::('d'::('e'::('f'::('i'::('n'::('e'::('d'::(' '::('o'::('r'::(' '::('n'::('o'::('n'::('-'::('d'::('o'::('m'::('i'::('n'::('a'::('t'::('i'::('n'::('g'::(' '::('S'::('S'::('A'::(' '::('v'::('a'::('l'::('u'::('e'::[]))))))))))))))))))))))))))))))))))))))
    (fun _ ->
    bind_res
      (check_cond (negb (nat_mem v stale))
        ('s'::('c'::('o'::('p'::('e'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('u'::('s'::('e'::('d'::(' '::('a'::('f'::('t'::('e'::('r'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('s'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))))))
      (fun _ ->
      match assoc_nat v defs with
      | Some ty -> Inr ty
      | None ->
        Inl
          ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('S'::('S'::('A'::(' '::('d'::('e'::('f'::('i'::('n'::('i'::('t'::('i'::('o'::('n'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))))))))))

(** val check_operands :
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> KeelIrAst.value_id list -> (char list,
    KeelIrAst.ir_ty list) sum **)

let rec check_operands defs defined stale = function
| [] -> Inr []
| v :: rest ->
  bind_res (check_operand defs defined stale v) (fun t ->
    bind_res (check_operands defs defined stale rest) (fun ts -> Inr
      (t :: ts)))

(** val check_edge :
    KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
    KeelIrAst.value_id list -> KeelIrAst.value_id list -> KeelIrAst.ir_edge
    -> (char list, unit) sum **)

let check_edge f defs defined stale = function
| (lbl, args) ->
  (match lookup_block lbl f.KeelIrAst.fn_blocks with
   | Some b ->
     bind_res (check_operands defs defined stale args) (fun arg_tys ->
       check_cond (ty_list_fits arg_tys (map snd b.KeelIrAst.b_params))
         ('b'::('l'::('o'::('c'::('k'::(' '::('e'::('d'::('g'::('e'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::(' '::('a'::('r'::('i'::('t'::('y'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))))))
   | None ->
     Inl
       ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('e'::('d'::('g'::('e'::(' '::('t'::('a'::('r'::('g'::('e'::('t'::(' '::('b'::('l'::('o'::('c'::('k'::[]))))))))))))))))))))))))))

(** val non_poly_effs : char list list -> char list list -> char list list **)

let non_poly_effs eff_params effs =
  filter (fun e -> negb (KeelIrAst.str_mem e eff_params)) effs

(** val check_unary_ty :
    char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> bool **)

let check_unary_ty op arg res =
  if KeelIrAst.str_eqb op ('-'::[])
  then (||)
         ((&&) (KeelIrAst.ir_ty_eqb arg KeelIrAst.TInt)
           (KeelIrAst.ir_ty_eqb res KeelIrAst.TInt))
         ((&&) (KeelIrAst.ir_ty_eqb arg KeelIrAst.TFloat)
           (KeelIrAst.ir_ty_eqb res KeelIrAst.TFloat))
  else if KeelIrAst.str_eqb op ('~'::[])
       then (&&) (KeelIrAst.ir_ty_eqb arg KeelIrAst.TInt)
              (KeelIrAst.ir_ty_eqb res KeelIrAst.TInt)
       else if KeelIrAst.str_eqb op ('!'::[])
            then (&&) (KeelIrAst.ir_ty_eqb arg KeelIrAst.TBool)
                   (KeelIrAst.ir_ty_eqb res KeelIrAst.TBool)
            else false

(** val check_binary_ty :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
    char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty ->
    (char list, unit) sum **)

let check_binary_ty schemas fns op a b res =
  if (||) (KeelIrAst.str_eqb op ('='::('='::[])))
       (KeelIrAst.str_eqb op ('!'::('='::[])))
  then bind_res
         (check_cond
           ((&&) ((||) (KeelIrAst.ir_ty_fits a b) (KeelIrAst.ir_ty_fits b a))
             (KeelIrAst.ir_ty_eqb res KeelIrAst.TBool))
           ('e'::('q'::('u'::('a'::('l'::('i'::('t'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))
         (fun _ ->
         bind_res (require_cap schemas fns CapData a) (fun _ ->
           eq_keys_ok schemas fns a))
  else if (||) (KeelIrAst.str_eqb op ('&'::('&'::[])))
            (KeelIrAst.str_eqb op ('|'::('|'::[])))
       then check_cond
              ((&&)
                ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TBool)
                  (KeelIrAst.ir_ty_eqb b KeelIrAst.TBool))
                (KeelIrAst.ir_ty_eqb res KeelIrAst.TBool))
              ('b'::('o'::('o'::('l'::('e'::('a'::('n'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))))
       else if (||) (KeelIrAst.str_eqb op ('+'::[]))
                 ((||) (KeelIrAst.str_eqb op ('-'::[]))
                   ((||) (KeelIrAst.str_eqb op ('*'::[]))
                     (KeelIrAst.str_eqb op ('/'::[]))))
            then check_cond
                   ((||)
                     ((&&)
                       ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TInt)
                         (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt))
                       (KeelIrAst.ir_ty_eqb res KeelIrAst.TInt))
                     ((&&)
                       ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TFloat)
                         (KeelIrAst.ir_ty_eqb b KeelIrAst.TFloat))
                       (KeelIrAst.ir_ty_eqb res KeelIrAst.TFloat)))
                   ('a'::('r'::('i'::('t'::('h'::('m'::('e'::('t'::('i'::('c'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))
            else if (||) (KeelIrAst.str_eqb op ('%'::[]))
                      ((||) (KeelIrAst.str_eqb op ('|'::[]))
                        ((||) (KeelIrAst.str_eqb op ('&'::[]))
                          ((||) (KeelIrAst.str_eqb op ('^'::[]))
                            ((||) (KeelIrAst.str_eqb op ('<'::('<'::[])))
                              ((||) (KeelIrAst.str_eqb op ('>'::('>'::[])))
                                (KeelIrAst.str_eqb op ('>'::('>'::('>'::[])))))))))
                 then check_cond
                        ((&&)
                          ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TInt)
                            (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt))
                          (KeelIrAst.ir_ty_eqb res KeelIrAst.TInt))
                        ('b'::('i'::('t'::('w'::('i'::('s'::('e'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))))
                 else if (||) (KeelIrAst.str_eqb op ('.'::('.'::[])))
                           (KeelIrAst.str_eqb op ('.'::('.'::('<'::[]))))
                      then check_cond
                             ((&&)
                               ((&&) (KeelIrAst.ir_ty_eqb a KeelIrAst.TInt)
                                 (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt))
                               (KeelIrAst.ir_ty_eqb res KeelIrAst.TRange))
                             ('r'::('a'::('n'::('g'::('e'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))
                      else if (||) (KeelIrAst.str_eqb op ('<'::[]))
                                ((||) (KeelIrAst.str_eqb op ('<'::('='::[])))
                                  ((||) (KeelIrAst.str_eqb op ('>'::[]))
                                    (KeelIrAst.str_eqb op ('>'::('='::[])))))
                           then check_cond
                                  ((&&)
                                    (KeelIrAst.ir_ty_eqb res KeelIrAst.TBool)
                                    ((||)
                                      ((&&)
                                        (KeelIrAst.ir_ty_eqb a KeelIrAst.TInt)
                                        (KeelIrAst.ir_ty_eqb b KeelIrAst.TInt))
                                      ((||)
                                        ((&&)
                                          (KeelIrAst.ir_ty_eqb a
                                            KeelIrAst.TFloat)
                                          (KeelIrAst.ir_ty_eqb b
                                            KeelIrAst.TFloat))
                                        ((||)
                                          ((&&)
                                            (KeelIrAst.ir_ty_eqb a
                                              KeelIrAst.TRune)
                                            (KeelIrAst.ir_ty_eqb b
                                              KeelIrAst.TRune))
                                          ((&&)
                                            (KeelIrAst.ir_ty_eqb a
                                              KeelIrAst.TString)
                                            (KeelIrAst.ir_ty_eqb b
                                              KeelIrAst.TString))))))
                                  ('o'::('r'::('d'::('e'::('r'::('i'::('n'::('g'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))
                           else Inl
                                  ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('b'::('i'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('t'::('o'::('r'::[])))))))))))))))))))))))

(** val has_len_field_ty : KeelIrAst.ir_ty -> bool **)

let has_len_field_ty = function
| KeelIrAst.TBytes -> true
| KeelIrAst.TList _ -> true
| KeelIrAst.TSet _ -> true
| KeelIrAst.TMap (_, _) -> true
| KeelIrAst.TMutList _ -> true
| KeelIrAst.TMutSet _ -> true
| KeelIrAst.TMutMap (_, _) -> true
| KeelIrAst.TScopedMut t0 ->
  (match t0 with
   | KeelIrAst.TBytes -> true
   | KeelIrAst.TList _ -> true
   | KeelIrAst.TSet _ -> true
   | KeelIrAst.TMap (_, _) -> true
   | _ -> false)
| KeelIrAst.TScopedView (name, args) ->
  (match args with
   | [] ->
     KeelIrAst.str_eqb name
       ('B'::('y'::('t'::('e'::('S'::('l'::('i'::('c'::('e'::[])))))))))
   | _ :: _ -> false)
| _ -> false

(** val check_copy_fields :
    KeelIrAst.ir_field list -> char list list -> KeelIrAst.ir_ty list ->
    (char list, unit) sum **)

let rec check_copy_fields fs ks vs =
  match ks with
  | [] ->
    (match vs with
     | [] -> Inr ()
     | _ :: _ ->
       Inl
         ('c'::('o'::('p'::('y'::(' '::('a'::('r'::('g'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))
  | k :: kr ->
    (match vs with
     | [] ->
       Inl
         ('c'::('o'::('p'::('y'::(' '::('a'::('r'::('g'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))
     | v :: vr ->
       (match find_field k fs with
        | Some fld ->
          bind_res
            (check_cond (KeelIrAst.ir_ty_fits v fld.KeelIrAst.fld_ty)
              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('c'::('o'::('p'::('y'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))
            (fun _ -> check_copy_fields fs kr vr)
        | None ->
          Inl
            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('c'::('o'::('p'::('y'::(' '::('f'::('i'::('e'::('l'::('d'::[]))))))))))))))))))))

(** val check_builtin_result :
    (char list, KeelIrAst.ir_ty) sum -> KeelIrAst.ir_ty -> (char list, unit)
    sum **)

let check_builtin_result r target =
  bind_res r (fun actual ->
    check_cond (KeelIrAst.ir_ty_fits actual target)
      ('b'::('u'::('i'::('l'::('t'::('i'::('n'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))

(** val check_instr_effects_and_typing :
    KeelIrAst.ir_program -> KeelIrAst.ir_func -> KeelIrAst.value_id list ->
    tag_facts -> KeelIrAst.ir_instr -> KeelIrAst.ir_ty list -> (char list,
    unit) sum **)

let check_instr_effects_and_typing p f ev_origins facts i arg_tys =
  bind_res
    (check_cond
      (KeelIrAst.eff_subb
        (KeelIrAst.intrinsic_op_effects i.KeelIrAst.i_op arg_tys)
        f.KeelIrAst.fn_effects)
      ('I'::('N'::('V'::('-'::('0'::('1'::('9'::(':'::(' '::('i'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::('i'::('o'::('n'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('e'::('x'::('c'::('e'::('e'::('d'::('s'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('r'::('o'::('w'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (fun _ ->
    bind_res
      (check_cond
        (implb (KeelIrAst.is_mut_store_op i.KeelIrAst.i_op)
          (KeelIrAst.runtime_helper_has_write_barrier i.KeelIrAst.i_op))
        ('F'::('V'::('-'::('3'::('a'::(':'::(' '::('u'::('n'::('b'::('a'::('r'::('r'::('i'::('e'::('r'::('e'::('d'::(' '::('m'::('u'::('t'::('a'::('b'::('l'::('e'::(' '::('h'::('e'::('a'::('p'::(' '::('s'::('t'::('o'::('r'::('e'::[]))))))))))))))))))))))))))))))))))))))
      (fun _ ->
      match i.KeelIrAst.i_op with
      | KeelIrAst.OpLiteral lit ->
        (match lit with
         | KeelIrAst.LUnit ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TUnit))
             ('b'::('a'::('d'::(' '::('L'::('U'::('n'::('i'::('t'::[])))))))))
         | KeelIrAst.LBool _ ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TBool))
             ('b'::('a'::('d'::(' '::('L'::('B'::('o'::('o'::('l'::[])))))))))
         | KeelIrAst.LInt _ ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TInt))
             ('b'::('a'::('d'::(' '::('L'::('I'::('n'::('t'::[]))))))))
         | KeelIrAst.LFloat _ ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TFloat))
             ('b'::('a'::('d'::(' '::('L'::('F'::('l'::('o'::('a'::('t'::[]))))))))))
         | KeelIrAst.LRune cp ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               ((&&) (is_valid_rune_cp cp)
                 (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TRune)))
             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('L'::('R'::('u'::('n'::('e'::(' '::('s'::('c'::('a'::('l'::('a'::('r'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))))))))))))
         | KeelIrAst.LString _ ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TString))
             ('b'::('a'::('d'::(' '::('L'::('S'::('t'::('r'::('i'::('n'::('g'::[])))))))))))
         | KeelIrAst.LBytes _ ->
           check_cond
             ((&&) ((=) (length arg_tys) 0)
               (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TBytes))
             ('b'::('a'::('d'::(' '::('L'::('B'::('y'::('t'::('e'::('s'::[])))))))))))
      | KeelIrAst.OpConstGet name ->
        bind_res
          (check_cond ((=) (length arg_tys) 0)
            ('c'::('o'::('n'::('s'::('t'::('_'::('g'::('e'::('t'::(' '::('t'::('a'::('k'::('e'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))))
          (fun _ ->
          match assoc_str name p.KeelIrAst.p_consts with
          | Some init_fn ->
            (match lookup_func init_fn p.KeelIrAst.p_functions with
             | Some fc ->
               check_cond
                 (KeelIrAst.ir_ty_fits fc.KeelIrAst.fn_ret i.KeelIrAst.i_ty)
                 ('c'::('o'::('n'::('s'::('t'::('_'::('g'::('e'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))
             | None ->
               Inl
                 ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('c'::('o'::('n'::('s'::('t'::('a'::('n'::('t'::(' '::('i'::('n'::('i'::('t'::('i'::('a'::('l'::('i'::('z'::('e'::('r'::[])))))))))))))))))))))))))))))
          | None ->
            Inl
              ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('c'::('o'::('n'::('s'::('t'::('a'::('n'::('t'::[])))))))))))))))))
      | KeelIrAst.OpUnary op ->
        (match arg_tys with
         | [] ->
           Inl
             ('u'::('n'::('a'::('r'::('y'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))
         | a :: l ->
           (match l with
            | [] ->
              check_cond (check_unary_ty op a i.KeelIrAst.i_ty)
                ('u'::('n'::('a'::('r'::('y'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('u'::('n'::('a'::('r'::('y'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))
      | KeelIrAst.OpBinary op ->
        (match arg_tys with
         | [] ->
           Inl
             ('b'::('i'::('n'::('a'::('r'::('y'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))
         | a :: l ->
           (match l with
            | [] ->
              Inl
                ('b'::('i'::('n'::('a'::('r'::('y'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))
            | b :: l0 ->
              (match l0 with
               | [] ->
                 check_binary_ty p.KeelIrAst.p_schemas
                   p.KeelIrAst.p_functions op a b i.KeelIrAst.i_ty
               | _ :: _ ->
                 Inl
                   ('b'::('i'::('n'::('a'::('r'::('y'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))
      | KeelIrAst.OpIo op ->
        check_builtin_result (check_sync_io_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpAsyncIo op ->
        check_builtin_result (check_async_io_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpInt op ->
        check_builtin_result (check_int_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpString op ->
        check_builtin_result (check_string_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpTupleMake ->
        check_cond
          ((&&) ((<=) (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length arg_tys))
            (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty (KeelIrAst.TTuple arg_tys)))
          ('t'::('u'::('p'::('l'::('e'::('_'::('m'::('a'::('k'::('e'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))
      | KeelIrAst.OpTupleGet idx ->
        (match arg_tys with
         | [] ->
           Inl
             ('t'::('u'::('p'::('l'::('e'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('t'::('u'::('p'::('l'::('e'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[])))))))))))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TTuple ts ->
              (match l with
               | [] ->
                 (match nth_error ts idx with
                  | Some et ->
                    check_cond (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty et)
                      ('t'::('u'::('p'::('l'::('e'::('_'::('g'::('e'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))
                  | None ->
                    Inl
                      ('t'::('u'::('p'::('l'::('e'::('_'::('g'::('e'::('t'::(' '::('i'::('n'::('d'::('e'::('x'::(' '::('o'::('u'::('t'::(' '::('o'::('f'::(' '::('b'::('o'::('u'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('t'::('u'::('p'::('l'::('e'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('t'::('u'::('p'::('l'::('e'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('t'::('u'::('p'::('l'::('e'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('t'::('u'::('p'::('l'::('e'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[])))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpConstruct name ->
        bind_res
          (check_cond (forallb KeelIrAst.storable_ty arg_tys)
            ('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('i'::('r'::('s'::('t'::('-'::('c'::('l'::('a'::('s'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))))))))))))
          (fun _ ->
          match i.KeelIrAst.i_ty with
          | KeelIrAst.TNominal (m, ts) ->
            bind_res
              (check_cond (KeelIrAst.str_eqb name m)
                ('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))
              (fun _ ->
              match instantiate_schema p.KeelIrAst.p_schemas name ts with
              | Some i0 ->
                (match i0 with
                 | KeelIrAst.SRecord fs ->
                   check_cond
                     (ty_list_fits arg_tys
                       (map (fun i1 -> i1.KeelIrAst.fld_ty) fs))
                     ('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))
                 | KeelIrAst.SClass fs ->
                   check_cond
                     (ty_list_fits arg_tys
                       (map (fun i1 -> i1.KeelIrAst.fld_ty) fs))
                     ('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))
                 | KeelIrAst.SEnum _ ->
                   Inl
                     ('c'::('a'::('n'::('n'::('o'::('t'::(' '::('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('e'::('n'::('u'::('m'::(' '::('a'::('s'::(' '::('a'::(' '::('r'::('e'::('c'::('o'::('r'::('d'::[])))))))))))))))))))))))))))))))))
                 | KeelIrAst.SPoly (_, _) ->
                   Inl
                     ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('o'::('r'::(' '::('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('i'::('n'::(' '::('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::[])))))))))))))))))))))))))))))))))))))))
              | None ->
                Inl
                  ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('o'::('r'::(' '::('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('i'::('n'::(' '::('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::[])))))))))))))))))))))))))))))))))))))))
          | _ ->
            Inl
              ('c'::('o'::('n'::('s'::('t'::('r'::('u'::('c'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('N'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpFieldGet k ->
        (match arg_tys with
         | [] ->
           Inl
             ('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))
         | recv :: l ->
           (match l with
            | [] ->
              (match recv with
               | KeelIrAst.TRange ->
                 if (||)
                      (KeelIrAst.str_eqb k
                        ('s'::('t'::('a'::('r'::('t'::[]))))))
                      ((||)
                        (KeelIrAst.str_eqb k ('s'::('t'::('o'::('p'::[])))))
                        (KeelIrAst.str_eqb k ('l'::('e'::('n'::[])))))
                 then check_cond
                        (KeelIrAst.ir_ty_fits KeelIrAst.TInt i.KeelIrAst.i_ty)
                        ('r'::('a'::('n'::('g'::('e'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))
                 else if KeelIrAst.str_eqb k
                           ('i'::('n'::('c'::('l'::('u'::('s'::('i'::('v'::('e'::[])))))))))
                      then check_cond
                             (KeelIrAst.ir_ty_fits KeelIrAst.TBool
                               i.KeelIrAst.i_ty)
                             ('r'::('a'::('n'::('g'::('e'::(' '::('i'::('n'::('c'::('l'::('u'::('s'::('i'::('v'::('e'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))))
                      else Inl
                             ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('R'::('a'::('n'::('g'::('e'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[]))))))))))))))))))))))))))))))))
               | KeelIrAst.TFailure ->
                 if KeelIrAst.str_eqb k
                      ('p'::('r'::('i'::('m'::('a'::('r'::('y'::[])))))))
                 then check_cond
                        (KeelIrAst.ir_ty_fits KeelIrAst.TString
                          i.KeelIrAst.i_ty)
                        ('f'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('p'::('r'::('i'::('m'::('a'::('r'::('y'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))))
                 else if KeelIrAst.str_eqb k
                           ('s'::('u'::('p'::('p'::('r'::('e'::('s'::('s'::('e'::('d'::[]))))))))))
                      then check_cond
                             (KeelIrAst.ir_ty_fits (KeelIrAst.TList
                               KeelIrAst.TString) i.KeelIrAst.i_ty)
                             ('f'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('s'::('u'::('p'::('p'::('r'::('e'::('s'::('s'::('e'::('d'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))))))))))))))
                      else Inl
                             ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('F'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[]))))))))))))))))))))))))))))))))))
               | KeelIrAst.TNominal (_, _) ->
                 (match schema_shape p.KeelIrAst.p_schemas recv with
                  | Some s ->
                    (match lookup_schema_field s k with
                     | Some fld ->
                       check_cond
                         (KeelIrAst.ir_ty_fits fld.KeelIrAst.fld_ty
                           i.KeelIrAst.i_ty)
                         ('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))
                     | None ->
                       Inl
                         ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[])))))))))))))))))))))))))))
                  | None ->
                    Inl
                      ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[]))))))))))))))))))))))))))))))))))))))
               | KeelIrAst.TScopedMut t ->
                 (match t with
                  | KeelIrAst.TNominal (_, _) ->
                    (match schema_shape p.KeelIrAst.p_schemas recv with
                     | Some s ->
                       (match lookup_schema_field s k with
                        | Some fld ->
                          check_cond
                            (KeelIrAst.ir_ty_fits fld.KeelIrAst.fld_ty
                              i.KeelIrAst.i_ty)
                            ('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))
                        | None ->
                          Inl
                            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[])))))))))))))))))))))))))))
                     | None ->
                       Inl
                         ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::[]))))))))))))))))))))))))))))))))))))))
                  | _ ->
                    if (&&) (KeelIrAst.str_eqb k ('l'::('e'::('n'::[]))))
                         (has_len_field_ty recv)
                    then check_cond
                           (KeelIrAst.ir_ty_fits KeelIrAst.TInt
                             i.KeelIrAst.i_ty)
                           ('l'::('e'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))
                    else Inl
                           ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('o'::('r'::(' '::('f'::('i'::('e'::('l'::('d'::[]))))))))))))))))))))))))))))))))))))
               | _ ->
                 if (&&) (KeelIrAst.str_eqb k ('l'::('e'::('n'::[]))))
                      (has_len_field_ty recv)
                 then check_cond
                        (KeelIrAst.ir_ty_fits KeelIrAst.TInt i.KeelIrAst.i_ty)
                        ('l'::('e'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))
                 else Inl
                        ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('o'::('r'::(' '::('f'::('i'::('e'::('l'::('d'::[]))))))))))))))))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('f'::('i'::('e'::('l'::('d'::('_'::('g'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))
      | KeelIrAst.OpFieldSet k ->
        (match arg_tys with
         | [] ->
           Inl
             ('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))
         | recv :: l ->
           (match l with
            | [] ->
              Inl
                ('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))
            | vty :: l0 ->
              (match l0 with
               | [] ->
                 bind_res
                   (check_cond (KeelIrAst.storable_ty vty)
                     ('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('s'::('t'::('o'::('r'::('a'::('b'::('l'::('e'::[])))))))))))))))))))))))))))))))))
                   (fun _ ->
                   match schema_shape p.KeelIrAst.p_schemas recv with
                   | Some s ->
                     (match lookup_schema_field s k with
                      | Some fld ->
                        let writable =
                          match recv with
                          | KeelIrAst.TNominal (_, _) ->
                            (match s with
                             | KeelIrAst.SClass _ -> fld.KeelIrAst.fld_mut
                             | _ -> false)
                          | KeelIrAst.TScopedMut t ->
                            (match t with
                             | KeelIrAst.TNominal (_, _) ->
                               (match s with
                                | KeelIrAst.SRecord _ -> true
                                | _ -> false)
                             | _ -> false)
                          | _ -> false
                        in
                        check_cond
                          ((&&) writable
                            ((&&)
                              (KeelIrAst.ir_ty_fits vty fld.KeelIrAst.fld_ty)
                              (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty
                                KeelIrAst.TUnit)))
                          ('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::(' '::('t'::('a'::('r'::('g'::('e'::('t'::(' '::('n'::('o'::('t'::(' '::('w'::('r'::('i'::('t'::('a'::('b'::('l'::('e'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))))
                      | None ->
                        Inl
                          ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::[])))))))))))))))))))))))))))
                   | None ->
                     Inl
                       ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('n'::('o'::('m'::('i'::('n'::('a'::('l'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('i'::('n'::(' '::('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::[]))))))))))))))))))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('f'::('i'::('e'::('l'::('d'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('2'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))))))))
      | KeelIrAst.OpCopy flds ->
        bind_res
          (check_cond (forallb KeelIrAst.storable_ty arg_tys)
            ('c'::('o'::('p'::('y'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('i'::('r'::('s'::('t'::('-'::('c'::('l'::('a'::('s'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[])))))))))))))))))))))))))))))))))))
          (fun _ ->
          match arg_tys with
          | [] ->
            Inl
              ('c'::('o'::('p'::('y'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))))))))))))
          | recv :: vals ->
            bind_res
              (check_cond ((=) (length vals) (length flds))
                ('c'::('o'::('p'::('y'::(' '::('a'::('r'::('g'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))
              (fun _ ->
              bind_res
                (check_cond (nodup_str flds)
                  ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('c'::('o'::('p'::('y'::(' '::('f'::('i'::('e'::('l'::('d'::[])))))))))))))))))))))
                (fun _ ->
                match schema_shape p.KeelIrAst.p_schemas recv with
                | Some i0 ->
                  (match i0 with
                   | KeelIrAst.SRecord fs ->
                     bind_res (check_copy_fields fs flds vals) (fun _ ->
                       check_cond
                         (KeelIrAst.ir_ty_fits recv i.KeelIrAst.i_ty)
                         ('c'::('o'::('p'::('y'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))
                   | _ ->
                     Inl
                       ('e'::('x'::('p'::('e'::('c'::('t'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('r'::('d'::(' '::('f'::('o'::('r'::(' '::('c'::('o'::('p'::('y'::[])))))))))))))))))))))))))
                | None ->
                  Inl
                    ('e'::('x'::('p'::('e'::('c'::('t'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('r'::('d'::(' '::('f'::('o'::('r'::(' '::('c'::('o'::('p'::('y'::[])))))))))))))))))))))))))))
      | KeelIrAst.OpVariant (name, tag) ->
        bind_res
          (check_cond (forallb KeelIrAst.storable_ty arg_tys)
            ('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('i'::('r'::('s'::('t'::('-'::('c'::('l'::('a'::('s'::('s'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::('s'::[]))))))))))))))))))))))))))))))))))))))
          (fun _ ->
          match variant_owner i.KeelIrAst.i_ty with
          | Some owner ->
            bind_res
              (check_cond (KeelIrAst.str_eqb owner name)
                ('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('o'::('w'::('n'::('e'::('r'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))
              (fun _ ->
              match variants_of_ty p.KeelIrAst.p_schemas i.KeelIrAst.i_ty with
              | Some vs ->
                (match assoc_str tag vs with
                 | Some expected ->
                   check_cond (ty_list_fits arg_tys expected)
                     ('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('c'::('o'::('u'::('n'::('t'::(' '::('o'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))
                 | None ->
                   Inl
                     ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('t'::('a'::('g'::[]))))))))))))))))))))
              | None ->
                Inl
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))
          | None ->
            Inl
              ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))
      | KeelIrAst.OpTagIs tag ->
        (match arg_tys with
         | [] ->
           Inl
             ('t'::('a'::('g'::('_'::('i'::('s'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[]))))))))))))))))))))
         | recv :: l ->
           (match l with
            | [] ->
              (match variants_of_ty p.KeelIrAst.p_schemas recv with
               | Some vs ->
                 check_cond
                   ((&&) (KeelIrAst.str_mem tag (map fst vs))
                     (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TBool))
                   ('t'::('a'::('g'::('_'::('i'::('s'::(' '::('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('t'::('a'::('g'::(' '::('o'::('r'::(' '::('n'::('o'::('n'::('-'::('B'::('o'::('o'::('l'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[])))))))))))))))))))))))))))))))))))))
               | None ->
                 Inl
                   ('t'::('a'::('g'::('_'::('i'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[])))))))))))))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('t'::('a'::('g'::('_'::('i'::('s'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[]))))))))))))))))))))))
      | KeelIrAst.OpPayload idx ->
        (match i.KeelIrAst.i_args with
         | [] ->
           Inl
             ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))
         | scrut :: l ->
           (match l with
            | [] ->
              (match arg_tys with
               | [] ->
                 Inl
                   ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))
               | sty :: l0 ->
                 (match l0 with
                  | [] ->
                    check_payload_refined p.KeelIrAst.p_schemas sty facts
                      scrut idx i.KeelIrAst.i_ty
                  | _ :: _ ->
                    Inl
                      ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('p'::('a'::('y'::('l'::('o'::('a'::('d'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))
      | KeelIrAst.OpListMake ->
        (match i.KeelIrAst.i_ty with
         | KeelIrAst.TList elem ->
           check_cond
             (forallb (fun a -> KeelIrAst.ir_ty_fits a elem) arg_tys)
             ('l'::('i'::('s'::('t'::('_'::('m'::('a'::('k'::('e'::(' '::('e'::('l'::('e'::('m'::('e'::('n'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))
         | _ ->
           Inl
             ('l'::('i'::('s'::('t'::('_'::('m'::('a'::('k'::('e'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('L'::('i'::('s'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpIndex ->
        check_builtin_result (check_index_op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpCollectionNew ->
        check_builtin_result
          (check_collection_new p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            i.KeelIrAst.i_ty arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpCollectionOp op ->
        check_builtin_result
          (check_collection_op p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            op arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpBuilderNew ->
        (match i.KeelIrAst.i_ty with
         | KeelIrAst.TScopedMut inner ->
           (match inner with
            | KeelIrAst.TBytes ->
              check_cond ((=) (length arg_tys) 0)
                ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))))))))))))))))))
            | KeelIrAst.TList _ ->
              check_cond ((=) (length arg_tys) 0)
                ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[])))))))))))))))))))))))))))))))))))))
            | KeelIrAst.TSet k ->
              bind_res
                (check_cond ((=) (length arg_tys) 0)
                  ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))))))))))))))))
                (fun _ ->
                require_cap p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
                  CapKey k)
            | KeelIrAst.TMap (k, _) ->
              bind_res
                (check_cond ((=) (length arg_tys) 0)
                  ('c'::('o'::('l'::('l'::('e'::('c'::('t'::('i'::('o'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::[]))))))))))))))))))))))))))))))))))))))
                (fun _ ->
                require_cap p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
                  CapKey k)
            | KeelIrAst.TNominal (_, _) ->
              (match arg_tys with
               | [] ->
                 Inl
                   ('r'::('e'::('c'::('o'::('r'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('s'::('e'::('e'::('d'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))))))))))))))
               | a0 :: l ->
                 (match l with
                  | [] ->
                    (match schema_shape p.KeelIrAst.p_schemas inner with
                     | Some i0 ->
                       (match i0 with
                        | KeelIrAst.SRecord _ ->
                          check_cond (KeelIrAst.ir_ty_fits a0 inner)
                            ('r'::('e'::('c'::('o'::('r'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('s'::('e'::('e'::('d'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))))
                        | _ ->
                          Inl
                            ('e'::('x'::('p'::('e'::('c'::('t'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('r'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::[]))))))))))))))))))))))))
                     | None ->
                       Inl
                         ('e'::('x'::('p'::('e'::('c'::('t'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('r'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::[]))))))))))))))))))))))))
                  | _ :: _ ->
                    Inl
                      ('r'::('e'::('c'::('o'::('r'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('s'::('e'::('e'::('d'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('i'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::[]))))))))))))))))))))))))))))))))))))
         | _ ->
           Inl
             ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::(' '::('t'::('y'::('p'::('e'::(' '::('i'::('n'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('n'::('e'::('w'::[]))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpBuilderOp op ->
        check_builtin_result
          (check_builder_op p.KeelIrAst.p_schemas p.KeelIrAst.p_functions op
            arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpBuilderFreeze ->
        (match arg_tys with
         | [] ->
           Inl
             ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('f'::('r'::('e'::('e'::('z'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::[])))))))))))))))))))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TScopedMut inner ->
              (match l with
               | [] ->
                 check_cond (KeelIrAst.ir_ty_fits inner i.KeelIrAst.i_ty)
                   ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('f'::('r'::('e'::('e'::('z'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('f'::('r'::('e'::('e'::('z'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('b'::('u'::('i'::('l'::('d'::('e'::('r'::('_'::('f'::('r'::('e'::('e'::('z'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('m'::('u'::('t'::(' '::('b'::('u'::('i'::('l'::('d'::('e'::('r'::[])))))))))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpSliceBorrow ->
        check_builtin_result (check_slice_borrow arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpSliceOp op ->
        check_builtin_result (check_slice_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpCellNew ->
        (match arg_tys with
         | [] ->
           Inl
             ('c'::('e'::('l'::('l'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[]))))))))))))))))))))))
         | t :: l ->
           (match l with
            | [] ->
              check_cond
                ((&&) (KeelIrAst.storable_ty t)
                  (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty (KeelIrAst.TCell t)))
                ('c'::('e'::('l'::('l'::('_'::('n'::('e'::('w'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('c'::('e'::('l'::('l'::('_'::('n'::('e'::('w'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[]))))))))))))))))))))))))
      | KeelIrAst.OpCellGet ->
        (match arg_tys with
         | [] ->
           Inl
             ('c'::('e'::('l'::('l'::('_'::('g'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TCell t ->
              (match l with
               | [] ->
                 check_cond (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty t)
                   ('c'::('e'::('l'::('l'::('_'::('g'::('e'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('c'::('e'::('l'::('l'::('_'::('g'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('r'::('g'::[]))))))))))))))))))))))))))
            | _ ->
              Inl
                ('c'::('e'::('l'::('l'::('_'::('g'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))))
      | KeelIrAst.OpCellSet ->
        (match arg_tys with
         | [] ->
           Inl
             ('c'::('e'::('l'::('l'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('n'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::[])))))))))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TCell t ->
              (match l with
               | [] ->
                 Inl
                   ('c'::('e'::('l'::('l'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('n'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::[])))))))))))))))))))))))))))))))
               | v :: l0 ->
                 (match l0 with
                  | [] ->
                    check_cond
                      ((&&) (KeelIrAst.storable_ty v)
                        ((&&) (KeelIrAst.ir_ty_fits v t)
                          (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty
                            KeelIrAst.TUnit)))
                      ('c'::('e'::('l'::('l'::('_'::('s'::('e'::('t'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))
                  | _ :: _ ->
                    Inl
                      ('c'::('e'::('l'::('l'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('n'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::[])))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('c'::('e'::('l'::('l'::('_'::('s'::('e'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('C'::('e'::('l'::('l'::(' '::('a'::('n'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::[])))))))))))))))))))))))))))))))))
      | KeelIrAst.OpClosureMake fn_name0 ->
        (match lookup_func fn_name0 p.KeelIrAst.p_functions with
         | Some target ->
           (match callback_sig i.KeelIrAst.i_ty with
            | Some p0 ->
              let (p1, cb_effs) = p0 in
              let (cb_ps, cb_ret) = p1 in
              bind_res
                (check_cond (negb (existsb is_evidence_ty cb_ps))
                  ('c'::('l'::('o'::('s'::('u'::('r'::('e'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('a'::('c'::('c'::('e'::('p'::('t'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[])))))))))))))))))))))))))))))))))))))))))
                (fun _ ->
                bind_res
                  (match i.KeelIrAst.i_ty with
                   | KeelIrAst.TFn (send, _, _, _) ->
                     bind_res
                       (check_cond (forallb KeelIrAst.storable_ty arg_tys)
                         ('s'::('c'::('o'::('p'::('e'::('d'::(' '::('c'::('l'::('o'::('s'::('u'::('r'::('e'::(' '::('c'::('a'::('p'::('t'::('u'::('r'::('e'::[])))))))))))))))))))))))
                       (fun _ ->
                       if send
                       then check_all
                              (require_cap p.KeelIrAst.p_schemas
                                p.KeelIrAst.p_functions CapSend)
                              arg_tys
                       else Inr ())
                   | _ -> Inr ())
                  (fun _ ->
                  bind_res (inst_signature target (app arg_tys cb_ps) cb_ret)
                    (fun bd ->
                    let effs =
                      subst_effs bd.bd_effects (func_declared_row target)
                    in
                    check_cond
                      (KeelIrAst.eff_subb
                        (non_poly_effs f.KeelIrAst.fn_eff_params effs)
                        cb_effs)
                      ('c'::('l'::('o'::('s'::('u'::('r'::('e'::(' '::('t'::('y'::('p'::('e'::(' '::('o'::('m'::('i'::('t'::('s'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::('s'::(' '::('o'::('f'::(' '::('t'::('a'::('r'::('g'::('e'::('t'::[])))))))))))))))))))))))))))))))))))))))
            | None ->
              Inl
                ('c'::('l'::('o'::('s'::('u'::('r'::('e'::('_'::('m'::('a'::('k'::('e'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))))))))))))))))))))))))
         | None ->
           Inl
             ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('c'::('l'::('o'::('s'::('u'::('r'::('e'::(' '::('t'::('a'::('r'::('g'::('e'::('t'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))
      | KeelIrAst.OpCallDirect fn_name0 ->
        (match lookup_func fn_name0 p.KeelIrAst.p_functions with
         | Some callee ->
           bind_res
             (check_cond
               ((=) (length arg_tys) (length callee.KeelIrAst.fn_params))
               ('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('a'::('r'::('i'::('t'::('y'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))
             (fun _ ->
             bind_res (inst_signature callee arg_tys i.KeelIrAst.i_ty)
               (fun bd ->
               let subst_effs_row =
                 subst_effs bd.bd_effects (func_declared_row callee)
               in
               let req_effs =
                 non_poly_effs
                   (app callee.KeelIrAst.fn_eff_params
                     f.KeelIrAst.fn_eff_params)
                   subst_effs_row
               in
               check_cond
                 (KeelIrAst.eff_subb req_effs f.KeelIrAst.fn_effects)
                 ('I'::('N'::('V'::('-'::('0'::('1'::('9'::(':'::(' '::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('e'::('x'::('c'::('e'::('e'::('d'::('s'::(' '::('c'::('a'::('l'::('l'::('e'::('r'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('r'::('o'::('w'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))
         | None ->
           Inl
             ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('t'::('a'::('r'::('g'::('e'::('t'::[])))))))))))))))))))))))))))
      | KeelIrAst.OpCallIndirect ->
        (match arg_tys with
         | [] ->
           Inl
             ('c'::('a'::('l'::('l'::('_'::('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))
         | i0 :: rest ->
           (match i0 with
            | KeelIrAst.TFn (_, ps, ret, es) ->
              bind_res
                (check_cond (negb (existsb is_evidence_ty rest))
                  ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('p'::('a'::('s'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::[]))))))))))))))))))))))))))))))))))))))))))))
                (fun _ ->
                bind_res
                  (check_cond (ty_list_fits rest ps)
                    ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('a'::('r'::('g'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))
                  (fun _ ->
                  bind_res
                    (check_cond (KeelIrAst.ir_ty_fits ret i.KeelIrAst.i_ty)
                      ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))
                    (fun _ ->
                    check_cond
                      (KeelIrAst.eff_subb
                        (non_poly_effs f.KeelIrAst.fn_eff_params es)
                        f.KeelIrAst.fn_effects)
                      ('I'::('N'::('V'::('-'::('0'::('1'::('9'::(':'::(' '::('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('e'::('x'::('c'::('e'::('e'::('d'::('s'::(' '::('c'::('a'::('l'::('l'::('e'::('r'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('r'::('o'::('w'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            | KeelIrAst.TScopedFn (ps, ret, es) ->
              bind_res
                (check_cond (negb (existsb is_evidence_ty rest))
                  ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('p'::('a'::('s'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::[]))))))))))))))))))))))))))))))))))))))))))))
                (fun _ ->
                bind_res
                  (check_cond (ty_list_fits rest ps)
                    ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('a'::('r'::('g'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))
                  (fun _ ->
                  bind_res
                    (check_cond (KeelIrAst.ir_ty_fits ret i.KeelIrAst.i_ty)
                      ('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))
                    (fun _ ->
                    check_cond
                      (KeelIrAst.eff_subb
                        (non_poly_effs f.KeelIrAst.fn_eff_params es)
                        f.KeelIrAst.fn_effects)
                      ('I'::('N'::('V'::('-'::('0'::('1'::('9'::(':'::(' '::('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('c'::('a'::('l'::('l'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('e'::('x'::('c'::('e'::('e'::('d'::('s'::(' '::('c'::('a'::('l'::('l'::('e'::('r'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('r'::('o'::('w'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('c'::('a'::('l'::('l'::('_'::('i'::('n'::('d'::('i'::('r'::('e'::('c'::('t'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('r'::('e'::('c'::('e'::('i'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpEvidenceMake _ ->
        bind_res
          (check_cond (is_evidence_ty i.KeelIrAst.i_ty)
            ('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::('_'::('m'::('a'::('k'::('e'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[])))))))))))))))))))))))))))))))))))))))
          (fun _ ->
          check_cond (forallb is_evidence_ty arg_tys)
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('d'::('e'::('p'::('e'::('n'::('d'::('e'::('n'::('c'::('y'::[]))))))))))))))))))))))))))))
      | KeelIrAst.OpCallWitness _ ->
        (match i.KeelIrAst.i_args with
         | [] ->
           Inl
             ('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('f'::('i'::('r'::('s'::('t'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))))))))))))))))))))))))))
         | ev_id :: _ ->
           (match arg_tys with
            | [] ->
              Inl
                ('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('f'::('i'::('r'::('s'::('t'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))))))))))))))))))))))))))
            | i0 :: _ ->
              (match i0 with
               | KeelIrAst.TEvidence _ ->
                 check_cond (nat_mem ev_id ev_origins)
                   ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('r'::('o'::('v'::('e'::('n'::('a'::('n'::('c'::('e'::(' '::('i'::('n'::(' '::('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::[])))))))))))))))))))))))))))))))))))))))))))
               | _ ->
                 Inl
                   ('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('f'::('i'::('r'::('s'::('t'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[])))))))))))))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpDeferPush ->
        (match arg_tys with
         | [] ->
           Inl
             ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[])))))))))))))))))))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TFn (_, params, ret, es) ->
              (match params with
               | [] ->
                 (match ret with
                  | KeelIrAst.TUnit ->
                    (match l with
                     | [] ->
                       bind_res
                         (check_cond
                           (negb
                             (existsb
                               (may_suspend_eff f.KeelIrAst.fn_eff_params) es))
                           ('L'::('a'::('w'::(' '::('3'::(':'::(' '::('d'::('e'::('f'::('e'::('r'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('d'::[])))))))))))))))))))))))))))))))))))))
                         (fun _ ->
                         check_cond
                           ((&&)
                             (KeelIrAst.eff_subb
                               (non_poly_effs f.KeelIrAst.fn_eff_params es)
                               f.KeelIrAst.fn_effects)
                             (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty
                               KeelIrAst.TUnit))
                           ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))))
                     | _ :: _ ->
                       Inl
                         ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
                  | _ ->
                    Inl
                      ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
            | KeelIrAst.TScopedFn (params, ret, es) ->
              (match params with
               | [] ->
                 (match ret with
                  | KeelIrAst.TUnit ->
                    (match l with
                     | [] ->
                       bind_res
                         (check_cond
                           (negb
                             (existsb
                               (may_suspend_eff f.KeelIrAst.fn_eff_params) es))
                           ('L'::('a'::('w'::(' '::('3'::(':'::(' '::('d'::('e'::('f'::('e'::('r'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('d'::[])))))))))))))))))))))))))))))))))))))
                         (fun _ ->
                         check_cond
                           ((&&)
                             (KeelIrAst.eff_subb
                               (non_poly_effs f.KeelIrAst.fn_eff_params es)
                               f.KeelIrAst.fn_effects)
                             (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty
                               KeelIrAst.TUnit))
                           ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('o'::('r'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))))))))))))))))))
                     | _ :: _ ->
                       Inl
                         ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
                  | _ ->
                    Inl
                      ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[]))))))))))))))))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('d'::('e'::('f'::('e'::('r'::('_'::('p'::('u'::('s'::('h'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('z'::('e'::('r'::('o'::('-'::('a'::('r'::('g'::(' '::('U'::('n'::('i'::('t'::(' '::('c'::('a'::('l'::('l'::('b'::('a'::('c'::('k'::[])))))))))))))))))))))))))))))))))))))))))))
      | KeelIrAst.OpRecoverEnter hlbl ->
        (match lookup_block hlbl f.KeelIrAst.fn_blocks with
         | Some hb ->
           (match hb.KeelIrAst.b_params with
            | [] ->
              Inl
                ('r'::('e'::('c'::('o'::('v'::('e'::('r'::(' '::('h'::('a'::('n'::('d'::('l'::('e'::('r'::(' '::('b'::('l'::('o'::('c'::('k'::(' '::('m'::('u'::('s'::('t'::(' '::('t'::('a'::('k'::('e'::(' '::('s'::('i'::('n'::('g'::('l'::('e'::(' '::('F'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            | i0 :: l ->
              let (_, i1) = i0 in
              (match i1 with
               | KeelIrAst.TFailure ->
                 (match l with
                  | [] ->
                    check_cond
                      (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TUnit)
                      ('r'::('e'::('c'::('o'::('v'::('e'::('r'::('_'::('e'::('n'::('t'::('e'::('r'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::('s'::(' '::('U'::('n'::('i'::('t'::[]))))))))))))))))))))))))))
                  | _ :: _ ->
                    Inl
                      ('r'::('e'::('c'::('o'::('v'::('e'::('r'::(' '::('h'::('a'::('n'::('d'::('l'::('e'::('r'::(' '::('b'::('l'::('o'::('c'::('k'::(' '::('m'::('u'::('s'::('t'::(' '::('t'::('a'::('k'::('e'::(' '::('s'::('i'::('n'::('g'::('l'::('e'::(' '::('F'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
               | _ ->
                 Inl
                   ('r'::('e'::('c'::('o'::('v'::('e'::('r'::(' '::('h'::('a'::('n'::('d'::('l'::('e'::('r'::(' '::('b'::('l'::('o'::('c'::('k'::(' '::('m'::('u'::('s'::('t'::(' '::('t'::('a'::('k'::('e'::(' '::('s'::('i'::('n'::('g'::('l'::('e'::(' '::('F'::('a'::('i'::('l'::('u'::('r'::('e'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
         | None ->
           Inl
             ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('r'::('e'::('c'::('o'::('v'::('e'::('r'::(' '::('h'::('a'::('n'::('d'::('l'::('e'::('r'::(' '::('b'::('l'::('o'::('c'::('k'::[]))))))))))))))))))))))))))))))
      | KeelIrAst.OpPanic ->
        (match arg_tys with
         | [] ->
           Inl
             ('p'::('a'::('n'::('i'::('c'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('S'::('t'::('r'::('i'::('n'::('g'::(' '::('m'::('e'::('s'::('s'::('a'::('g'::('e'::[]))))))))))))))))))))))))))))
         | i0 :: l ->
           (match i0 with
            | KeelIrAst.TString ->
              (match l with
               | [] ->
                 check_cond
                   (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TNever)
                   ('p'::('a'::('n'::('i'::('c'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::('s'::(' '::('N'::('e'::('v'::('e'::('r'::[])))))))))))))))))))
               | _ :: _ ->
                 Inl
                   ('p'::('a'::('n'::('i'::('c'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('S'::('t'::('r'::('i'::('n'::('g'::(' '::('m'::('e'::('s'::('s'::('a'::('g'::('e'::[])))))))))))))))))))))))))))))
            | _ ->
              Inl
                ('p'::('a'::('n'::('i'::('c'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('S'::('t'::('r'::('i'::('n'::('g'::(' '::('m'::('e'::('s'::('s'::('a'::('g'::('e'::[]))))))))))))))))))))))))))))))
      | KeelIrAst.OpTrace ->
        (match arg_tys with
         | [] ->
           Inl
             ('t'::('r'::('a'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))
         | a :: l ->
           (match l with
            | [] ->
              check_cond
                ((&&) (KeelIrAst.ir_ty_fits a KeelIrAst.TString)
                  (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TUnit))
                ('t'::('r'::('a'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('S'::('t'::('r'::('i'::('n'::('g'::(' '::('a'::('n'::('d'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::('s'::(' '::('U'::('n'::('i'::('t'::[])))))))))))))))))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('t'::('r'::('a'::('c'::('e'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))
      | KeelIrAst.OpRefEq ->
        check_builtin_result (check_ref_eq_op p.KeelIrAst.p_schemas arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpAtomicOp op ->
        check_builtin_result (check_atomic_op op i.KeelIrAst.i_ty arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpMutexOp op ->
        check_builtin_result
          (check_mutex_op p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            f.KeelIrAst.fn_eff_params op i.KeelIrAst.i_ty arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpChannelOp op ->
        check_builtin_result
          (check_channel_op p.KeelIrAst.p_schemas p.KeelIrAst.p_functions op
            i.KeelIrAst.i_ty arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpTaskOp op ->
        check_builtin_result (check_task_op op arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpAsyncSpawn ->
        check_builtin_result
          (check_async_spawn p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpAsyncAwait ->
        (match arg_tys with
         | [] ->
           Inl
             ('a'::('s'::('y'::('n'::('c'::('_'::('a'::('w'::('a'::('i'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))
         | t :: l ->
           (match l with
            | [] ->
              check_cond
                ((&&) (KeelIrAst.storable_ty t)
                  (KeelIrAst.ir_ty_fits t i.KeelIrAst.i_ty))
                ('a'::('s'::('y'::('n'::('c'::('_'::('a'::('w'::('a'::('i'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('s'::('t'::('o'::('r'::('a'::('b'::('l'::('e'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::(' '::('m'::('a'::('t'::('c'::('h'::('i'::('n'::('g'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::(' '::('t'::('y'::('p'::('e'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            | _ :: _ ->
              Inl
                ('a'::('s'::('y'::('n'::('c'::('_'::('a'::('w'::('a'::('i'::('t'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('1'::(' '::('a'::('r'::('g'::[])))))))))))))))))))))))))))
      | KeelIrAst.OpAsyncScope ->
        check_builtin_result (check_async_scope arg_tys) i.KeelIrAst.i_ty
      | KeelIrAst.OpParMap ->
        check_builtin_result
          (check_par_map p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpParReduce ->
        check_builtin_result
          (check_par_reduce p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
            arg_tys)
          i.KeelIrAst.i_ty
      | KeelIrAst.OpSimd op ->
        check_builtin_result (check_simd_op op arg_tys) i.KeelIrAst.i_ty
      | _ ->
        check_cond
          ((&&) ((=) (length arg_tys) 0)
            (KeelIrAst.ir_ty_eqb i.KeelIrAst.i_ty KeelIrAst.TUnit))
          ('g'::('u'::('a'::('r'::('d'::(' '::('o'::('p'::(' '::('e'::('x'::('p'::('e'::('c'::('t'::('s'::(' '::('0'::(' '::('a'::('r'::('g'::('s'::(' '::('a'::('n'::('d'::(' '::('U'::('n'::('i'::('t'::(' '::('r'::('e'::('s'::('u'::('l'::('t'::[])))))))))))))))))))))))))))))))))))))))))

(** val check_guard_transition :
    ir_guard list -> KeelIrAst.ir_instr -> (char list, unit) sum **)

let check_guard_transition guards i =
  match i.KeelIrAst.i_op with
  | KeelIrAst.OpDeferRun ->
    (match guards with
     | [] ->
       Inl
         ('u'::('n'::('b'::('a'::('l'::('a'::('n'::('c'::('e'::('d'::(' '::('d'::('e'::('f'::('e'::('r'::('.'::('r'::('u'::('n'::[]))))))))))))))))))))
     | i0 :: _ ->
       (match i0 with
        | GCleanup _ -> Inr ()
        | GHandler _ ->
          Inl
            ('u'::('n'::('b'::('a'::('l'::('a'::('n'::('c'::('e'::('d'::(' '::('d'::('e'::('f'::('e'::('r'::('.'::('r'::('u'::('n'::[]))))))))))))))))))))))
  | KeelIrAst.OpRecoverExit ->
    (match guards with
     | [] ->
       Inl
         ('u'::('n'::('b'::('a'::('l'::('a'::('n'::('c'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('v'::('e'::('r'::('.'::('e'::('x'::('i'::('t'::[])))))))))))))))))))))))
     | i0 :: _ ->
       (match i0 with
        | GCleanup _ ->
          Inl
            ('u'::('n'::('b'::('a'::('l'::('a'::('n'::('c'::('e'::('d'::(' '::('r'::('e'::('c'::('o'::('v'::('e'::('r'::('.'::('e'::('x'::('i'::('t'::[])))))))))))))))))))))))
        | GHandler _ -> Inr ()))
  | _ -> Inr ()

(** val check_block_code_full :
    KeelIrAst.ir_program -> KeelIrAst.ir_func ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> (KeelIrAst.value_id * KeelIrAst.value_id) list
    -> KeelIrAst.value_id list -> KeelIrAst.value_id list -> ir_guard list ->
    tag_facts -> KeelIrAst.value_id list -> KeelIrAst.ir_instr list ->
    (char list, (((KeelIrAst.value_id list * KeelIrAst.value_id
    list) * ir_guard list) * tag_facts) * KeelIrAst.value_id list) sum **)

let rec check_block_code_full p f defs scoped_ids ev_origins unlock_map defined stale guards facts locks = function
| [] -> Inr ((((defined, stale), guards), facts), locks)
| i :: rest ->
  bind_res (check_operands defs defined stale i.KeelIrAst.i_args)
    (fun arg_tys ->
    bind_res (check_instr_effects_and_typing p f ev_origins facts i arg_tys)
      (fun _ ->
      bind_res (check_guard_transition guards i) (fun _ ->
        let susp =
          instr_may_suspend p.KeelIrAst.p_functions f.KeelIrAst.fn_eff_params
            defs i
        in
        let guards1 = step_guards scoped_ids guards i in
        bind_res
          (check_cond
            (implb susp (negb (existsb guard_is_scoped_cleanup guards1)))
            ('L'::('a'::('w'::(' '::('3'::(':'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('d'::(' '::('w'::('h'::('i'::('l'::('e'::(' '::('a'::(' '::('d'::('e'::('f'::('e'::('r'::(' '::('c'::('l'::('e'::('a'::('n'::('u'::('p'::(' '::('h'::('o'::('l'::('d'::('s'::(' '::('a'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('h'::('a'::('n'::('d'::('l'::('e'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          (fun _ ->
          bind_res
            (check_cond (implb susp ((=) (length locks) 0))
              ('r'::('a'::('w'::(' '::('f'::('i'::('l'::('e'::('_'::('l'::('o'::('c'::('k'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('c'::('r'::('o'::('s'::('s'::(' '::('s'::('u'::('s'::('p'::('e'::('n'::('s'::('i'::('o'::('n'::(' '::('p'::('o'::('i'::('n'::('t'::(' '::('u'::('n'::('g'::('u'::('a'::('r'::('d'::('e'::('d'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))
            (fun _ ->
            let (p0, locks1) =
              step_instr_full p.KeelIrAst.p_functions
                f.KeelIrAst.fn_eff_params defs scoped_ids unlock_map
                ((((defined, stale), guards), facts), locks) i
            in
            let (p1, facts1) = p0 in
            let (p2, guards_next) = p1 in
            let (def1, stale1) = p2 in
            check_block_code_full p f defs scoped_ids ev_origins unlock_map
              def1 stale1 guards_next facts1 locks1 rest)))))

(** val is_unreachable_stub : KeelIrAst.ir_func -> int -> bool **)

let is_unreachable_stub f lbl =
  match lookup_block lbl f.KeelIrAst.fn_blocks with
  | Some b ->
    (match b.KeelIrAst.b_code with
     | [] ->
       (match b.KeelIrAst.b_term with
        | KeelIrAst.TUnreachable -> true
        | _ -> false)
     | _ :: _ -> false)
  | None -> false

(** val check_term_in :
    (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> ir_guard list -> KeelIrAst.ir_term ->
    (char list, unit) sum **)

let check_term_in schemas f defs defined stale guards = function
| KeelIrAst.TGoto e -> check_edge f defs defined stale e
| KeelIrAst.TBranch (c, e1, e2) ->
  bind_res (check_operand defs defined stale c) (fun ct ->
    bind_res
      (check_cond (KeelIrAst.ir_ty_eqb ct KeelIrAst.TBool)
        ('b'::('r'::('a'::('n'::('c'::('h'::(' '::('c'::('o'::('n'::('d'::('i'::('t'::('i'::('o'::('n'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('B'::('o'::('o'::('l'::[]))))))))))))))))))))))))))))))
      (fun _ ->
      bind_res (check_edge f defs defined stale e1) (fun _ ->
        check_edge f defs defined stale e2)))
| KeelIrAst.TSwitchTag (s, cs, d) ->
  bind_res (check_operand defs defined stale s) (fun sty ->
    match tag_cases schemas sty with
    | Some all ->
      let names = map fst cs in
      bind_res
        (check_cond (nodup_str names)
          ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('s'::('w'::('i'::('t'::('c'::('h'::('_'::('t'::('a'::('g'::(' '::('c'::('a'::('s'::('e'::[]))))))))))))))))))))))))))
        (fun _ ->
        bind_res
          (check_cond (str_subb names all)
            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('s'::('w'::('i'::('t'::('c'::('h'::('_'::('t'::('a'::('g'::(' '::('c'::('a'::('s'::('e'::[]))))))))))))))))))))))))
          (fun _ ->
          bind_res
            (check_cond
              (implb (is_unreachable_stub f (fst d))
                (switch_tags_exhaustive schemas sty names))
              ('n'::('o'::('n'::('-'::('e'::('x'::('h'::('a'::('u'::('s'::('t'::('i'::('v'::('e'::(' '::('s'::('w'::('i'::('t'::('c'::('h'::('_'::('t'::('a'::('g'::(' '::('w'::('i'::('t'::('h'::(' '::('u'::('n'::('r'::('e'::('a'::('c'::('h'::('a'::('b'::('l'::('e'::(' '::('d'::('e'::('f'::('a'::('u'::('l'::('t'::[])))))))))))))))))))))))))))))))))))))))))))))))))))
            (fun _ ->
            bind_res
              (check_all (fun p -> check_edge f defs defined stale (snd p))
                cs)
              (fun _ -> check_edge f defs defined stale d))))
    | None ->
      Inl
        ('s'::('w'::('i'::('t'::('c'::('h'::('_'::('t'::('a'::('g'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('v'::('a'::('r'::('i'::('a'::('n'::('t'::(' '::('s'::('c'::('r'::('u'::('t'::('i'::('n'::('e'::('e'::[]))))))))))))))))))))))))))))))))))))))
| KeelIrAst.TReturn v ->
  bind_res (check_operand defs defined stale v) (fun vt ->
    bind_res
      (check_cond (KeelIrAst.storable_ty vt)
        ('L'::('a'::('w'::(' '::('1'::(':'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('b'::('e'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::('e'::('d'::[])))))))))))))))))))))))))))))))))))))))
      (fun _ ->
      bind_res
        (check_cond (match guards with
                     | [] -> true
                     | _ :: _ -> false)
          ('r'::('e'::('t'::('u'::('r'::('n'::(' '::('c'::('r'::('o'::('s'::('s'::('e'::('s'::(' '::('a'::('c'::('t'::('i'::('v'::('e'::(' '::('d'::('e'::('f'::('e'::('r'::('/'::('r'::('e'::('c'::('o'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))
        (fun _ ->
        check_cond (KeelIrAst.ir_ty_fits vt f.KeelIrAst.fn_ret)
          ('r'::('e'::('t'::('u'::('r'::('n'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('t'::('y'::('p'::('e'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[])))))))))))))))))))))))))))))
| KeelIrAst.TTailSelf vs ->
  bind_res
    (check_cond (match guards with
                 | [] -> true
                 | _ :: _ -> false)
      ('s'::('e'::('l'::('f'::('-'::('t'::('a'::('i'::('l'::(' '::('c'::('a'::('l'::('l'::(' '::('c'::('r'::('o'::('s'::('s'::('e'::('s'::(' '::('a'::('c'::('t'::('i'::('v'::('e'::(' '::('d'::('e'::('f'::('e'::('r'::('/'::('r'::('e'::('c'::('o'::('v'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))))))
    (fun _ ->
    bind_res
      (check_cond
        (negb (existsb KeelIrAst.is_scoped_ty f.KeelIrAst.fn_params))
        ('s'::('e'::('l'::('f'::('-'::('t'::('a'::('i'::('l'::(' '::('c'::('a'::('l'::('l'::(' '::('c'::('r'::('o'::('s'::('s'::('e'::('s'::(' '::('s'::('c'::('o'::('p'::('e'::('d'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::[]))))))))))))))))))))))))))))))))))))))))
      (fun _ ->
      bind_res (check_operands defs defined stale vs) (fun vtys ->
        check_cond (ty_list_fits vtys f.KeelIrAst.fn_params)
          ('t'::('a'::('i'::('l'::('_'::('s'::('e'::('l'::('f'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::(' '::('m'::('i'::('s'::('m'::('a'::('t'::('c'::('h'::[]))))))))))))))))))))))))))))))
| KeelIrAst.TUnreachable -> Inr ()

(** val check_block :
    KeelIrAst.ir_program -> KeelIrAst.ir_func ->
    (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
    KeelIrAst.value_id list -> incoming_map -> KeelIrAst.ir_block ->
    (char list, unit) sum **)

let check_block p f defs scoped_ids ev_origins inc b =
  let unlock_map = compute_unlock_guards p.KeelIrAst.p_functions f in
  (match assoc_nat b.KeelIrAst.b_label inc with
   | Some bi ->
     bind_res
       (check_block_code_full p f defs scoped_ids ev_origins unlock_map
         bi.bi_def bi.bi_stale bi.bi_guards bi.bi_tags bi.bi_locks
         b.KeelIrAst.b_code)
       (fun pat ->
       let (p0, _) = pat in
       let (p1, _) = p0 in
       let (p2, guards_end) = p1 in
       let (def_end, stale_end) = p2 in
       check_term_in p.KeelIrAst.p_schemas f defs def_end stale_end
         guards_end b.KeelIrAst.b_term)
   | None ->
     Inl
       ('u'::('n'::('r'::('e'::('a'::('c'::('h'::('a'::('b'::('l'::('e'::(' '::('b'::('l'::('o'::('c'::('k'::[]))))))))))))))))))

(** val validate_func :
    KeelIrAst.ir_program -> KeelIrAst.ir_func -> (char list, unit) sum **)

let validate_func p f =
  bind_res
    (check_cond
      (nodup_nat (map (fun i -> i.KeelIrAst.b_label) f.KeelIrAst.fn_blocks))
      ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('b'::('l'::('o'::('c'::('k'::(' '::('l'::('a'::('b'::('e'::('l'::[]))))))))))))))))))))))
    (fun _ ->
    let defs = func_defs f in
    bind_res
      (check_cond (nodup_nat (map fst defs))
        ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('S'::('S'::('A'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('d'::('e'::('f'::('i'::('n'::('i'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))))))
      (fun _ ->
      bind_res
        (check_cond
          ((&&) (KeelIrAst.storable_ty f.KeelIrAst.fn_ret)
            (wf_ty_in p.KeelIrAst.p_schemas false f.KeelIrAst.fn_ret))
          ('L'::('a'::('w'::(' '::('1'::(':'::(' '::('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('o'::('r'::(' '::('n'::('o'::('n'::('-'::('s'::('t'::('o'::('r'::('a'::('b'::('l'::('e'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
        (fun _ ->
        bind_res
          (check_cond
            (forallb (fun t ->
              (&&) (KeelIrAst.param_ty t)
                (wf_ty_in p.KeelIrAst.p_schemas true t))
              f.KeelIrAst.fn_params)
            ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))))))))))
          (fun _ ->
          bind_res
            (check_cond
              (forallb (fun d -> wf_ty_in p.KeelIrAst.p_schemas true (snd d))
                defs)
              ('i'::('l'::('l'::('-'::('f'::('o'::('r'::('m'::('e'::('d'::(' '::('S'::('S'::('A'::(' '::('v'::('a'::('l'::('u'::('e'::(' '::('t'::('y'::('p'::('e'::[]))))))))))))))))))))))))))
            (fun _ ->
            bind_res
              (wf_ty_caps p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
                f.KeelIrAst.fn_ret)
              (fun _ ->
              bind_res
                (check_all
                  (wf_ty_caps p.KeelIrAst.p_schemas p.KeelIrAst.p_functions)
                  f.KeelIrAst.fn_params)
                (fun _ ->
                bind_res
                  (check_all (fun d ->
                    wf_ty_caps p.KeelIrAst.p_schemas p.KeelIrAst.p_functions
                      (snd d))
                    defs)
                  (fun _ ->
                  match lookup_block f.KeelIrAst.fn_entry
                          f.KeelIrAst.fn_blocks with
                  | Some eb ->
                    bind_res
                      (check_cond
                        (ty_list_eqb (map snd eb.KeelIrAst.b_params)
                          f.KeelIrAst.fn_params)
                        ('e'::('n'::('t'::('r'::('y'::(' '::('b'::('l'::('o'::('c'::('k'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::('s'::(' '::('d'::('i'::('f'::('f'::('e'::('r'::(' '::('f'::('r'::('o'::('m'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('s'::('i'::('g'::('n'::('a'::('t'::('u'::('r'::('e'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      (fun _ ->
                      let scoped_ids = compute_scoped_origins f defs in
                      let ev_origins = compute_evidence_origins f in
                      let inc = compute_incoming p f defs scoped_ids in
                      check_all
                        (check_block p f defs scoped_ids ev_origins inc)
                        f.KeelIrAst.fn_blocks)
                  | None ->
                    Inl
                      ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('b'::('l'::('o'::('c'::('k'::[])))))))))))))))))))))))))))

(** val build_ev_graph_env : KeelIrAst.ir_program -> ev_graph_env **)

let build_ev_graph_env p =
  fold_left (fun env f ->
    let defs = func_defs f in
    let xfers = func_edge_transfers f in
    let toks = compute_func_tokens f xfers defs in
    fold_left (fun env_b b ->
      let env_i =
        fold_left (fun cur i ->
          let sk = (f.KeelIrAst.fn_name, i.KeelIrAst.i_dst) in
          (match i.KeelIrAst.i_op with
           | KeelIrAst.OpCallDirect callee ->
             if is_evidence_ty i.KeelIrAst.i_ty
             then let srcs =
                    map (fun id -> lookup_site_tokens id toks)
                      i.KeelIrAst.i_args
                  in
                  { ege_sites = cur.ege_sites; ege_results = ((sk,
                  { ecr_callee = callee; ecr_args =
                  srcs }) :: cur.ege_results); ege_returns = cur.ege_returns }
             else cur
           | KeelIrAst.OpEvidenceMake owner ->
             let deps =
               map (fun id ->
                 match assoc_nat id defs with
                 | Some t -> t
                 | None -> KeelIrAst.TUnit) i.KeelIrAst.i_args
             in
             let origins =
               map (fun id -> lookup_site_tokens id toks) i.KeelIrAst.i_args
             in
             { ege_sites = ((sk, { esd_owner = owner; esd_deps = deps;
             esd_origins = origins }) :: cur.ege_sites); ege_results =
             cur.ege_results; ege_returns = cur.ege_returns }
           | _ -> cur))
          b.KeelIrAst.b_code env_b
      in
      (match b.KeelIrAst.b_term with
       | KeelIrAst.TReturn rv ->
         (match assoc_nat rv defs with
          | Some i ->
            (match i with
             | KeelIrAst.TEvidence _ ->
               let prev =
                 match assoc_str f.KeelIrAst.fn_name env_i.ege_returns with
                 | Some xs -> xs
                 | None -> []
               in
               let next = ev_token_union prev (lookup_site_tokens rv toks) in
               { ege_sites = env_i.ege_sites; ege_results =
               env_i.ege_results; ege_returns =
               (upsert_str f.KeelIrAst.fn_name next env_i.ege_returns) }
             | _ -> env_i)
          | None -> env_i)
       | _ -> env_i))
      f.KeelIrAst.fn_blocks env)
    p.KeelIrAst.p_functions { ege_sites = []; ege_results = []; ege_returns =
    [] }

(** val check_witness_coherence :
    KeelIrAst.ir_program -> (char list, unit) sum **)

let check_witness_coherence p =
  let env = build_ev_graph_env p in
  let fuel = Stdlib.Int.succ
    (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))
      (add (add (length env.ege_sites) (length env.ege_results))
        (length p.KeelIrAst.p_functions)))
  in
  check_all (fun f ->
    let defs = func_defs f in
    let toks = compute_func_tokens f (func_edge_transfers f) defs in
    check_all (fun b ->
      check_all (fun i ->
        match i.KeelIrAst.i_op with
        | KeelIrAst.OpCallWitness meth ->
          (match i.KeelIrAst.i_args with
           | [] -> Inr ()
           | ev_id :: rest ->
             (match assoc_nat ev_id defs with
              | Some i0 ->
                (match i0 with
                 | KeelIrAst.TEvidence iface ->
                   let raw = lookup_site_tokens ev_id toks in
                   bind_res
                     (check_cond (negb ((=) (length raw) 0))
                       ('m'::('i'::('s'::('s'::('i'::('n'::('g'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('r'::('o'::('v'::('e'::('n'::('a'::('n'::('c'::('e'::(' '::('i'::('n'::(' '::('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::[]))))))))))))))))))))))))))))))))))))))))))))
                     (fun _ ->
                     bind_res (ev_expand fuel env [] raw) (fun resolved ->
                       let arg_tys =
                         map (fun id ->
                           match assoc_nat id defs with
                           | Some t -> t
                           | None -> KeelIrAst.TUnit) rest
                       in
                       check_all (fun tok ->
                         match tok with
                         | EvSite (sfn, sid) ->
                           witness_site_coherent p.KeelIrAst.p_schemas
                             p.KeelIrAst.p_functions env
                             f.KeelIrAst.fn_effects iface meth arg_tys
                             i.KeelIrAst.i_ty (sfn, sid)
                         | EvParam (_, _) -> Inr ()
                         | _ ->
                           Inl
                             ('u'::('n'::('r'::('e'::('s'::('o'::('l'::('v'::('e'::('d'::(' '::('e'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('p'::('r'::('o'::('v'::('e'::('n'::('a'::('n'::('c'::('e'::(' '::('i'::('n'::(' '::('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::[])))))))))))))))))))))))))))))))))))))))))))))))
                         resolved))
                 | _ ->
                   Inl
                     ('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('f'::('i'::('r'::('s'::('t'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[])))))))))))))))))))))))))))))))))))))))))))))
              | None ->
                Inl
                  ('c'::('a'::('l'::('l'::('.'::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('E'::('v'::('i'::('d'::('e'::('n'::('c'::('e'::(' '::('f'::('i'::('r'::('s'::('t'::(' '::('o'::('p'::('e'::('r'::('a'::('n'::('d'::[]))))))))))))))))))))))))))))))))))))))))))))))
        | _ -> Inr ()) b.KeelIrAst.b_code)
      f.KeelIrAst.fn_blocks)
    p.KeelIrAst.p_functions

(** val func_param_tvars : KeelIrAst.ir_func -> char list list **)

let func_param_tvars f =
  concat (map ty_vars_of f.KeelIrAst.fn_params)

(** val str_ends_with_dot : char list -> char list -> bool **)

let rec str_ends_with_dot s suffix =
  match s with
  | [] -> false
  | c::rest ->
    if (&&) ((=) c '.') (KeelIrAst.str_eqb rest suffix)
    then true
    else str_ends_with_dot rest suffix

(** val func_direct_callees : KeelIrAst.ir_func -> char list list **)

let func_direct_callees f =
  concat
    (map (fun b ->
      concat
        (map (fun i ->
          match i.KeelIrAst.i_op with
          | KeelIrAst.OpCallDirect callee -> callee :: []
          | _ -> []) b.KeelIrAst.b_code))
      f.KeelIrAst.fn_blocks)

(** val func_wraps_evidence_param : KeelIrAst.ir_func -> bool **)

let func_wraps_evidence_param f =
  let defs = func_defs f in
  let has_ev_param = existsb is_evidence_ty f.KeelIrAst.fn_params in
  (&&) has_ev_param
    (existsb (fun b ->
      existsb (fun i ->
        match i.KeelIrAst.i_op with
        | KeelIrAst.OpEvidenceMake _ ->
          existsb (fun a ->
            match assoc_nat a defs with
            | Some i0 ->
              (match i0 with
               | KeelIrAst.TEvidence _ -> true
               | _ -> false)
            | None -> false) i.KeelIrAst.i_args
        | _ -> false) b.KeelIrAst.b_code)
      f.KeelIrAst.fn_blocks)

(** val func_has_expanding_witness_self_call : KeelIrAst.ir_func -> bool **)

let func_has_expanding_witness_self_call f =
  let defs = func_defs f in
  let tvars = func_param_tvars f in
  existsb (fun b ->
    existsb (fun i ->
      match i.KeelIrAst.i_op with
      | KeelIrAst.OpCallWitness meth ->
        (&&) (str_ends_with_dot f.KeelIrAst.fn_name meth)
          (existsb (fun a ->
            match assoc_nat a defs with
            | Some aty ->
              existsb (fun v ->
                (&&) (ty_contains_var v aty)
                  (negb (KeelIrAst.ir_ty_eqb aty (KeelIrAst.TVar v))))
                tvars
            | None -> false) i.KeelIrAst.i_args)
      | _ -> false) b.KeelIrAst.b_code)
    f.KeelIrAst.fn_blocks

(** val can_reach_fn :
    int -> KeelIrAst.ir_func list -> char list list -> char list -> char list
    -> bool **)

let rec can_reach_fn fuel fns visited cur target =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> false)
    (fun fuel' ->
    match lookup_func cur fns with
    | Some f ->
      let callees = func_direct_callees f in
      if KeelIrAst.str_mem target callees
      then true
      else existsb (fun next ->
             if KeelIrAst.str_mem next visited
             then false
             else can_reach_fn fuel' fns (next :: visited) next target)
             callees
    | None -> false)
    fuel

(** val check_inv036_witness_graph : KeelIrAst.ir_program -> bool **)

let check_inv036_witness_graph p =
  let n = Stdlib.Int.succ (length p.KeelIrAst.p_functions) in
  forallb (fun f ->
    (&&) (negb (func_has_expanding_witness_self_call f))
      (if func_wraps_evidence_param f
       then negb
              (can_reach_fn n p.KeelIrAst.p_functions
                (f.KeelIrAst.fn_name :: []) f.KeelIrAst.fn_name
                f.KeelIrAst.fn_name)
       else true))
    p.KeelIrAst.p_functions

(** val check_const_init :
    KeelIrAst.ir_func list -> (char list * char list) -> (char list, unit) sum **)

let check_const_init fns = function
| (_, init_fn) ->
  (match lookup_func init_fn fns with
   | Some f ->
     check_cond
       ((&&) ((=) (length f.KeelIrAst.fn_params) 0)
         ((=) (length f.KeelIrAst.fn_effects) 0))
       ('I'::('N'::('V'::('-'::('0'::('1'::('9'::(':'::(' '::('c'::('o'::('n'::('s'::('t'::('a'::('n'::('t'::(' '::('i'::('n'::('i'::('t'::('i'::('a'::('l'::('i'::('z'::('e'::('r'::(' '::('m'::('u'::('s'::('t'::(' '::('b'::('e'::(' '::('p'::('u'::('r'::('e'::(' '::('w'::('i'::('t'::('h'::(' '::('z'::('e'::('r'::('o'::(' '::('a'::('r'::('g'::('u'::('m'::('e'::('n'::('t'::('s'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
   | None ->
     Inl
       ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('c'::('o'::('n'::('s'::('t'::('a'::('n'::('t'::(' '::('i'::('n'::('i'::('t'::('i'::('a'::('l'::('i'::('z'::('e'::('r'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))))))))))))))))

(** val check_entry : KeelIrAst.ir_program -> (char list, unit) sum **)

let check_entry p =
  match p.KeelIrAst.p_entry_mode with
  | KeelIrAst.EvalMode ->
    (match p.KeelIrAst.p_cli_ret with
     | Some _ ->
       Inl
         ('E'::('v'::('a'::('l'::('_'::('m'::('o'::('d'::('e'::(' '::('p'::('r'::('o'::('g'::('r'::('a'::('m'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('s'::('p'::('e'::('c'::('i'::('f'::('y'::(' '::('c'::('l'::('i'::('_'::('r'::('e'::('t'::[]))))))))))))))))))))))))))))))))))))))))
     | None ->
       if (||) (KeelIrAst.str_eqb p.KeelIrAst.p_entry_name [])
            (KeelIrAst.str_eqb p.KeelIrAst.p_entry_name
              ('m'::('a'::('i'::('n'::[])))))
       then Inr ()
       else (match lookup_func p.KeelIrAst.p_entry_name
                     p.KeelIrAst.p_functions with
             | Some _ -> Inr ()
             | None ->
               Inl
                 ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::[]))))))))))))))))))))))))
  | KeelIrAst.CliMode ->
    (match p.KeelIrAst.p_cli_ret with
     | Some cret ->
       let expected_ret =
         match cret with
         | KeelIrAst.CliUnit -> KeelIrAst.TUnit
         | KeelIrAst.CliInt -> KeelIrAst.TInt
         | KeelIrAst.CliResultUnitString ->
           KeelIrAst.TResult (KeelIrAst.TUnit, KeelIrAst.TString)
       in
       (match lookup_func p.KeelIrAst.p_entry_name p.KeelIrAst.p_functions with
        | Some f ->
          bind_res
            (check_cond ((=) (length f.KeelIrAst.fn_eff_params) 0)
              ('C'::('L'::('I'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('c'::('a'::('n'::('n'::('o'::('t'::(' '::('d'::('e'::('c'::('l'::('a'::('r'::('e'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('p'::('a'::('r'::('a'::('m'::('e'::('t'::('e'::('r'::('s'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))
            (fun _ ->
            bind_res
              (check_cond
                (match f.KeelIrAst.fn_params with
                 | [] -> true
                 | i :: l ->
                   (match i with
                    | KeelIrAst.TList t ->
                      (match t with
                       | KeelIrAst.TString ->
                         (match l with
                          | [] -> true
                          | _ :: _ -> false)
                       | _ -> false)
                    | _ -> false))
                ('C'::('L'::('I'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('m'::('u'::('s'::('t'::(' '::('t'::('a'::('k'::('e'::(' '::('('::(')'::(' '::('o'::('r'::(' '::('('::('L'::('i'::('s'::('t'::('['::('S'::('t'::('r'::('i'::('n'::('g'::(']'::(')'::[]))))))))))))))))))))))))))))))))))))))))))))))))))
              (fun _ ->
              bind_res
                (check_cond
                  (KeelIrAst.eff_subb
                    (app (func_declared_row f) f.KeelIrAst.fn_effects)
                    (('I'::('O'::[])) :: (('A'::('s'::('y'::('n'::('c'::[]))))) :: (('M'::('u'::('t'::[]))) :: []))))
                  ('i'::('n'::('v'::('a'::('l'::('i'::('d'::(' '::('C'::('L'::('I'::(' '::('e'::('f'::('f'::('e'::('c'::('t'::(' '::('r'::('o'::('w'::[])))))))))))))))))))))))
                (fun _ ->
                check_cond
                  (KeelIrAst.ir_ty_eqb expected_ret f.KeelIrAst.fn_ret)
                  ('C'::('L'::('I'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('r'::('e'::('t'::('u'::('r'::('n'::(' '::('t'::('y'::('p'::('e'::(' '::('d'::('o'::('e'::('s'::(' '::('n'::('o'::('t'::(' '::('m'::('a'::('t'::('c'::('h'::(' '::('c'::('l'::('i'::('_'::('r'::('e'::('t'::[]))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        | None ->
          Inl
            ('u'::('n'::('k'::('n'::('o'::('w'::('n'::(' '::('C'::('L'::('I'::(' '::('e'::('n'::('t'::('r'::('y'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::[])))))))))))))))))))))))))))
     | None ->
       Inl
         ('C'::('l'::('i'::('_'::('m'::('o'::('d'::('e'::(' '::('p'::('r'::('o'::('g'::('r'::('a'::('m'::(' '::('r'::('e'::('q'::('u'::('i'::('r'::('e'::('s'::(' '::('c'::('l'::('i'::('_'::('r'::('e'::('t'::[]))))))))))))))))))))))))))))))))))

(** val validate_program : KeelIrAst.ir_program -> (char list, unit) sum **)

let validate_program p =
  bind_res
    (check_cond (nodup_str (map fst p.KeelIrAst.p_schemas))
      ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('s'::('c'::('h'::('e'::('m'::('a'::(' '::('n'::('a'::('m'::('e'::[]))))))))))))))))))))))
    (fun _ ->
    bind_res
      (check_cond (nodup_str (map fst p.KeelIrAst.p_consts))
        ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('c'::('o'::('n'::('s'::('t'::('a'::('n'::('t'::(' '::('n'::('a'::('m'::('e'::[]))))))))))))))))))))))))
      (fun _ ->
      bind_res
        (check_cond
          (nodup_str
            (map (fun i -> i.KeelIrAst.fn_name) p.KeelIrAst.p_functions))
          ('d'::('u'::('p'::('l'::('i'::('c'::('a'::('t'::('e'::(' '::('f'::('u'::('n'::('c'::('t'::('i'::('o'::('n'::(' '::('n'::('a'::('m'::('e'::[]))))))))))))))))))))))))
        (fun _ ->
        bind_res
          (check_schemas p.KeelIrAst.p_schemas p.KeelIrAst.p_functions)
          (fun _ ->
          bind_res
            (check_all (check_const_init p.KeelIrAst.p_functions)
              p.KeelIrAst.p_consts)
            (fun _ ->
            bind_res (check_entry p) (fun _ ->
              bind_res (check_all (validate_func p) p.KeelIrAst.p_functions)
                (fun _ ->
                bind_res (check_witness_coherence p) (fun _ ->
                  check_cond (check_inv036_witness_graph p)
                    ('I'::('N'::('V'::('-'::('0'::('3'::('6'::(':'::(' '::('e'::('x'::('p'::('a'::('n'::('d'::('i'::('n'::('g'::(' '::('w'::('i'::('t'::('n'::('e'::('s'::('s'::(' '::('r'::('e'::('c'::('u'::('r'::('s'::('i'::('o'::('n'::(' '::('d'::('e'::('t'::('e'::('c'::('t'::('e'::('d'::[])))))))))))))))))))))))))))))))))))))))))))))))))))))
