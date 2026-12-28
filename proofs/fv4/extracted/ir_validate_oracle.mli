
val implb : bool -> bool -> bool

val negb : bool -> bool

type ('a, 'b) sum =
| Inl of 'a
| Inr of 'b

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

val add : int -> int -> int

val mul : int -> int -> int

val eqb : bool -> bool -> bool

module Nat :
 sig
  val add : int -> int -> int

  val mul : int -> int -> int

  val sub : int -> int -> int

  val ltb : int -> int -> bool

  val max : int -> int -> int
 end

type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val nth_error : 'a1 list -> int -> 'a1 option

val concat : 'a1 list list -> 'a1 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val string_dec : char list -> char list -> bool

val append : char list -> char list -> char list

module KeelIrAst :
 sig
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

  val fld_name : ir_field -> char list

  val fld_mut : ir_field -> bool

  val fld_ty : ir_field -> ir_ty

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
  | OpAsyncPool
  | OpParMap
  | OpParReduce
  | OpSimd of char list

  type value_id = int

  type ir_param = value_id * ir_ty

  type ir_instr = { i_dst : value_id; i_ty : ir_ty; i_op : ir_opcode;
                    i_args : value_id list }

  val i_dst : ir_instr -> value_id

  val i_ty : ir_instr -> ir_ty

  val i_op : ir_instr -> ir_opcode

  val i_args : ir_instr -> value_id list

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

  val b_label : ir_block -> int

  val b_params : ir_block -> ir_param list

  val b_code : ir_block -> ir_instr list

  val b_term : ir_block -> ir_term

  type ir_func = { fn_name : char list; fn_eff_params : char list list;
                   fn_params : ir_ty list; fn_ret : ir_ty;
                   fn_declared : char list list option;
                   fn_effects : char list list; fn_entry : int;
                   fn_blocks : ir_block list; fn_self_tail : bool }

  val fn_name : ir_func -> char list

  val fn_eff_params : ir_func -> char list list

  val fn_params : ir_func -> ir_ty list

  val fn_ret : ir_func -> ir_ty

  val fn_declared : ir_func -> char list list option

  val fn_effects : ir_func -> char list list

  val fn_entry : ir_func -> int

  val fn_blocks : ir_func -> ir_block list

  val fn_self_tail : ir_func -> bool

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

  val p_schemas : ir_program -> (char list * ir_schema) list

  val p_consts : ir_program -> (char list * char list) list

  val p_functions : ir_program -> ir_func list

  val p_entry_name : ir_program -> char list

  val p_entry_mode : ir_program -> ir_entry_mode

  val p_cli_ret : ir_program -> ir_cli_ret option

  val str_eqb : char list -> char list -> bool

  val str_mem : char list -> char list list -> bool

  val eff_subb : char list list -> char list list -> bool

  val eff_eqb : char list list -> char list list -> bool

  val ir_ty_eqb : ir_ty -> ir_ty -> bool

  val ir_ty_fits : ir_ty -> ir_ty -> bool

  val ty_wf_flag : bool -> ir_ty -> bool

  val storable_ty : ir_ty -> bool

  val param_ty : ir_ty -> bool

  val is_scoped_ty : ir_ty -> bool

  val max_list : int list -> int

  val edge_slots : ir_edge -> value_id list

  val term_slots : ir_term -> value_id list

  val block_def_slots : ir_block -> value_id list

  val fn_def_slots : ir_func -> value_id list

  val fn_slot_count : ir_func -> int

  val is_mut_collection_op : char list -> bool

  val is_mut_mutex_op : char list -> bool

  val is_mut_store_op : ir_opcode -> bool

  val runtime_helper_has_write_barrier : ir_opcode -> bool

  val is_mut_collection_ty : ir_ty -> bool

  val intrinsic_op_effects : ir_opcode -> ir_ty list -> char list list

  val intrinsic_may_suspend : ir_opcode -> bool
 end

val nat_mem : int -> int list -> bool

val nat_add : int -> int list -> int list

val nat_remove : int -> int list -> int list

val nat_inter : int list -> int list -> int list

val nat_union : int list -> int list -> int list

val nat_subb : int list -> int list -> bool

val nat_set_eqb : int list -> int list -> bool

val str_add : char list -> char list list -> char list list

val str_union : char list list -> char list list -> char list list

val str_subb : char list list -> char list list -> bool

val str_set_eqb : char list list -> char list list -> bool

val nodup_str : char list list -> bool

val nodup_nat : int list -> bool

val assoc_str : char list -> (char list * 'a1) list -> 'a1 option

val assoc_nat : int -> (int * 'a1) list -> 'a1 option

val lookup_func :
  char list -> KeelIrAst.ir_func list -> KeelIrAst.ir_func option

val bind_res :
  (char list, 'a1) sum -> ('a1 -> (char list, 'a2) sum) -> (char list, 'a2)
  sum

val check_cond : bool -> char list -> (char list, unit) sum

val check_all :
  ('a1 -> (char list, unit) sum) -> 'a1 list -> (char list, unit) sum

val ty_list_fits : KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list -> bool

val ty_list_eqb : KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list -> bool

val schema_params : KeelIrAst.ir_schema -> char list list

val schema_body : KeelIrAst.ir_schema -> KeelIrAst.ir_schema

val schema_arity : KeelIrAst.ir_schema -> int

val schema_fields : KeelIrAst.ir_schema -> KeelIrAst.ir_field list

val is_record_schema : KeelIrAst.ir_schema -> bool

val is_buildable_ty :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> bool

val ty_children : KeelIrAst.ir_ty -> KeelIrAst.ir_ty list

val ty_vars_of : KeelIrAst.ir_ty -> char list list

val ty_contains_var : char list -> KeelIrAst.ir_ty -> bool

val subst_ty :
  (char list * KeelIrAst.ir_ty) list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty

val subst_fields :
  (char list * KeelIrAst.ir_ty) list -> KeelIrAst.ir_field list ->
  KeelIrAst.ir_field list

val instantiate_schema :
  (char list * KeelIrAst.ir_schema) list -> char list -> KeelIrAst.ir_ty list
  -> KeelIrAst.ir_schema option

val schema_shape :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty ->
  KeelIrAst.ir_schema option

val find_field :
  char list -> KeelIrAst.ir_field list -> KeelIrAst.ir_field option

val lookup_schema_field :
  KeelIrAst.ir_schema -> char list -> KeelIrAst.ir_field option

val variants_of_ty :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty ->
  (char list * KeelIrAst.ir_ty list) list option

val variant_owner : KeelIrAst.ir_ty -> char list option

val showable_ty : KeelIrAst.ir_ty -> bool

val is_evidence_ty : KeelIrAst.ir_ty -> bool

type ir_cap =
| CapSend
| CapData
| CapKey
| CapEqOnly
| CapHashOnly
| CapKeyExec
| CapShow

val cap_is_send : ir_cap -> bool

val ty_mem : KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> bool

val structural_cap :
  int -> (char list * KeelIrAst.ir_schema) list -> ir_cap -> KeelIrAst.ir_ty
  list -> KeelIrAst.ir_ty -> bool

val func_is_pure : KeelIrAst.ir_func -> bool

val check_key_method :
  KeelIrAst.ir_func list -> char list -> KeelIrAst.ir_ty list ->
  KeelIrAst.ir_ty -> bool

val require_cap_aux :
  int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  ir_cap -> KeelIrAst.ir_ty -> (char list, unit) sum

val require_cap :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list -> ir_cap
  -> KeelIrAst.ir_ty -> (char list, unit) sum

val ty_has_var : KeelIrAst.ir_ty -> bool

val concrete_data_ty :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> bool

val eq_keys_ok_aux :
  int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> (char list, unit) sum

val eq_keys_ok :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty -> (char list, unit) sum

val wf_ty_in :
  (char list * KeelIrAst.ir_schema) list -> bool -> KeelIrAst.ir_ty -> bool

type flow_node = (char list * int) * char list

val flow_node_eqb : flow_node -> flow_node -> bool

val flow_node_mem : flow_node -> flow_node list -> bool

type flow_edge = flow_node * flow_node

val schema_param_edges :
  (char list * KeelIrAst.ir_schema) list -> char list -> KeelIrAst.ir_ty ->
  (flow_edge * bool) list

val flow_adj : flow_edge list -> flow_node -> flow_node list

val flow_reaches :
  int -> flow_edge list -> flow_node list -> flow_node -> flow_node -> bool

val check_flow_finite : (flow_edge * bool) list -> bool

val check_unique_fields : KeelIrAst.ir_field list -> (char list, unit) sum

val check_schema_entry :
  (char list * KeelIrAst.ir_schema) list -> (char list * KeelIrAst.ir_schema)
  -> (char list, unit) sum

val wf_ty_caps_aux :
  int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> (char list, unit) sum

val wf_ty_caps :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty -> (char list, unit) sum

val check_schemas :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  (char list, unit) sum

type tag_facts = (KeelIrAst.value_id * char list list) list

val tag_lookup : KeelIrAst.value_id -> tag_facts -> char list list option

val tag_remove : KeelIrAst.value_id -> tag_facts -> tag_facts

val tag_assign :
  tag_facts -> KeelIrAst.value_id -> char list list option -> tag_facts

val tag_restrict :
  tag_facts -> KeelIrAst.value_id -> char list list -> tag_facts

val tag_merge : tag_facts -> tag_facts -> tag_facts

val tag_facts_eqb : tag_facts -> tag_facts -> bool

val tag_edge :
  tag_facts -> KeelIrAst.ir_param list -> KeelIrAst.value_id list -> tag_facts

val tag_except : char list list -> char list list -> char list list

val tag_cases :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> char list list
  option

val check_payload_refined :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> tag_facts ->
  KeelIrAst.value_id -> int -> KeelIrAst.ir_ty -> (char list, unit) sum

val switch_tags_exhaustive :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty -> char list list
  -> bool

val rune_p256 : int

val rune_p4096 : int

val rune_p65536 : int

val rune_max_cp : int

val rune_surr_lo : int

val rune_surr_hi : int

val is_valid_rune_cp : int -> bool

val is_number_ty : KeelIrAst.ir_ty -> bool

val callback_sig :
  KeelIrAst.ir_ty -> ((KeelIrAst.ir_ty list * KeelIrAst.ir_ty) * char list
  list) option

val is_eff_var_name : char list -> bool

val check_may_suspend_effs : char list list -> char list list -> bool

val lookup_builtin_io :
  char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option

val lookup_builtin_net_sync :
  char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option

val lookup_builtin_net_async :
  char list -> (KeelIrAst.ir_ty list * KeelIrAst.ir_ty) option

val strip_net_prefix : char list -> char list option

val check_sync_io_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_async_io_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_int_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_string_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val simd_info :
  char list -> ((((KeelIrAst.ir_ty * KeelIrAst.ir_ty) * int) * bool) * bool)
  option

val simd_split_aux : char list -> char list -> (char list * char list) option

val simd_split : char list -> (char list * char list) option

val check_simd_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_index_op : KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_collection_new :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_collection_op_on :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> bool -> bool ->
  (char list, KeelIrAst.ir_ty) sum

val check_collection_op :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_builder_op :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_slice_borrow :
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_slice_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_atomic_op :
  char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list,
  KeelIrAst.ir_ty) sum

val check_mutex_op :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list list -> char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list ->
  (char list, KeelIrAst.ir_ty) sum

val check_channel_op :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty list -> (char list,
  KeelIrAst.ir_ty) sum

val check_task_op :
  char list -> KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_async_spawn :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_async_scope :
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_async_pool :
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_par_map :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_par_reduce :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  KeelIrAst.ir_ty list -> (char list, KeelIrAst.ir_ty) sum

val check_ref_eq_op :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_ty list ->
  (char list, KeelIrAst.ir_ty) sum

val is_eff_var : char list -> bool

val func_declared_row : KeelIrAst.ir_func -> char list list

val norm_effs : char list list -> char list list

val subst_effs :
  (char list * char list list) list -> char list list -> char list list

val subst_ty_eff :
  (char list * KeelIrAst.ir_ty) list -> (char list * char list list) list ->
  KeelIrAst.ir_ty -> KeelIrAst.ir_ty

val join_ty : KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty option

val ty_eff_vars : KeelIrAst.ir_ty -> char list list

val func_eff_vars : KeelIrAst.ir_func -> char list list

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

val upsert_str :
  char list -> 'a1 -> (char list * 'a1) list -> (char list * 'a1) list

val add_eff_row :
  (char list * char list list) list -> char list -> char list list ->
  (char list * char list list) list

val nat_to_tag : int -> char list

val make_fresh_effs : int -> char list list -> char list list

val same_ty_head : KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> bool

val collect_row_constraint :
  solve_state -> bool -> bool -> char list list -> char list list ->
  solve_state

val collect_constraints :
  int -> solve_state -> bool -> bool -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty ->
  solve_state

val ty_depth : KeelIrAst.ir_ty -> int

val constraint_allows : eff_constraint list -> char list -> char list -> bool

val choose_eff_var : solve_state -> char list list -> char list -> char list

val expand_eff_env :
  int -> (char list * char list list) list -> (char list * char list list)
  list

val resolve_eff_bindings :
  solve_state -> char list list -> (char list * char list list) list

val inst_signature :
  KeelIrAst.ir_func -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty -> (char list,
  ir_binding) sum

type ev_token =
| EvSite of char list * KeelIrAst.value_id
| EvParam of char list * int
| EvCall of char list * KeelIrAst.value_id
| EvUnknown

val ev_token_eqb : ev_token -> ev_token -> bool

val ev_token_add : ev_token -> ev_token list -> ev_token list

val ev_token_union : ev_token list -> ev_token list -> ev_token list

val ev_token_set_eqb : ev_token list -> ev_token list -> bool

val lookup_site_tokens :
  KeelIrAst.value_id -> (KeelIrAst.value_id * ev_token list) list -> ev_token
  list

type site_key = char list * KeelIrAst.value_id

val site_key_eqb : site_key -> site_key -> bool

val assoc_site : site_key -> (site_key * 'a1) list -> 'a1 option

type ev_site_def = { esd_owner : char list; esd_deps : KeelIrAst.ir_ty list;
                     esd_origins : ev_token list list }

type ev_call_result = { ecr_callee : char list; ecr_args : ev_token list list }

type ev_graph_env = { ege_sites : (site_key * ev_site_def) list;
                      ege_results : (site_key * ev_call_result) list;
                      ege_returns : (char list * ev_token list) list }

val ev_expand :
  int -> ev_graph_env -> site_key list -> ev_token list -> (char list,
  ev_token list) sum

val compute_func_tokens :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
  (KeelIrAst.value_id * ev_token list) list

val witness_site_coherent :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  ev_graph_env -> char list list -> char list -> char list -> KeelIrAst.ir_ty
  list -> KeelIrAst.ir_ty -> site_key -> (char list, unit) sum

val lookup_block : int -> KeelIrAst.ir_block list -> KeelIrAst.ir_block option

val func_defs :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list

val callback_effects : KeelIrAst.ir_ty -> char list list

val may_suspend_eff : char list list -> char list -> bool

val collect_eff_bindings :
  char list list -> KeelIrAst.ir_ty list -> KeelIrAst.ir_ty list ->
  (char list * char list list) list

val subst_eff_row :
  (char list * char list list) list -> char list list -> char list list

val call_direct_effs :
  KeelIrAst.ir_func -> KeelIrAst.ir_ty list -> char list list

val instr_may_suspend :
  KeelIrAst.ir_func list -> char list list ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.ir_instr -> bool

val is_scoped_handle_ty : KeelIrAst.ir_ty -> bool

val is_cell_ty : KeelIrAst.ir_ty -> bool

val func_edge_transfers :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list

val func_closure_transfers :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.value_id) list

val propagate_nat_set :
  int -> (KeelIrAst.value_id * KeelIrAst.value_id) list -> KeelIrAst.value_id
  list -> KeelIrAst.value_id list

val compute_scoped_origins :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
  KeelIrAst.value_id list

val compute_evidence_origins : KeelIrAst.ir_func -> KeelIrAst.value_id list

val compute_tag_predicates :
  KeelIrAst.ir_func ->
  (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list

val func_invokes_file_unlock : KeelIrAst.ir_func -> bool

val compute_unlock_guards :
  KeelIrAst.ir_func list -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.value_id) list

val mark_scoped_stale :
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> KeelIrAst.value_id list -> KeelIrAst.value_id
  list

type ir_guard =
| GCleanup of bool
| GHandler of int

val guard_is_scoped_cleanup : ir_guard -> bool

val guard_eqb : ir_guard -> ir_guard -> bool

val guards_eqb : ir_guard list -> ir_guard list -> bool

val merge_guards : ir_guard list -> ir_guard list -> ir_guard list option

type block_in = { bi_def : KeelIrAst.value_id list;
                  bi_stale : KeelIrAst.value_id list;
                  bi_guards : ir_guard list; bi_tags : tag_facts;
                  bi_locks : KeelIrAst.value_id list }

type incoming_map = (int * block_in) list

val upsert_incoming : int -> block_in -> incoming_map -> incoming_map

val arrive_edge :
  KeelIrAst.ir_func -> int -> KeelIrAst.value_id list -> KeelIrAst.value_id
  list -> ir_guard list -> tag_facts -> KeelIrAst.value_id list ->
  incoming_map -> incoming_map * bool

val step_guards :
  KeelIrAst.value_id list -> ir_guard list -> KeelIrAst.ir_instr -> ir_guard
  list

val step_tags : tag_facts -> KeelIrAst.ir_instr -> tag_facts

val step_locks :
  (KeelIrAst.value_id * KeelIrAst.value_id) list -> KeelIrAst.value_id list
  -> KeelIrAst.ir_instr -> KeelIrAst.value_id list

val ssa_p256 : int

val ssa_p4096 : int

val max_ssa_slot_count : int

val max_block_label : int

val ssa_dense_limit : int -> int

val has_tail_self : KeelIrAst.ir_func -> bool

val local_mutlist_arg_ok :
  KeelIrAst.value_id -> KeelIrAst.ir_instr -> int -> KeelIrAst.value_id ->
  bool

val local_mutlist_args_ok_from :
  KeelIrAst.value_id -> KeelIrAst.ir_instr -> int -> KeelIrAst.value_id list
  -> bool

val local_mutlist_use_ok : KeelIrAst.value_id -> KeelIrAst.ir_instr -> bool

val local_mutlist_def_ok : KeelIrAst.value_id -> KeelIrAst.ir_instr -> bool

val count_instr_defs : KeelIrAst.value_id -> KeelIrAst.ir_func -> int

val is_local_unaliased_mutlist :
  KeelIrAst.ir_func -> KeelIrAst.value_id -> bool

val skip_local_mut_effect :
  KeelIrAst.ir_func -> KeelIrAst.ir_instr -> KeelIrAst.ir_ty list -> bool

val effective_intrinsic_effects :
  KeelIrAst.ir_func -> KeelIrAst.ir_instr -> KeelIrAst.ir_ty list ->
  char list list

val build_ev_graph_env : KeelIrAst.ir_program -> ev_graph_env

val witness_site_may_suspend :
  KeelIrAst.ir_func list -> ev_graph_env -> char list -> KeelIrAst.ir_ty list
  -> KeelIrAst.ir_ty -> site_key -> bool

val compute_witness_suspends : KeelIrAst.ir_program -> site_key list

val instr_may_suspend_with :
  site_key list -> char list -> KeelIrAst.ir_func list -> char list list ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.ir_instr -> bool

val step_instr_state_with :
  site_key list -> char list -> KeelIrAst.ir_func list -> char list list ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  ((KeelIrAst.value_id list * KeelIrAst.value_id list) * ir_guard list) ->
  KeelIrAst.ir_instr -> (KeelIrAst.value_id list * KeelIrAst.value_id
  list) * ir_guard list

val step_instr_full_with :
  site_key list -> char list -> KeelIrAst.ir_func list -> char list list ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  (KeelIrAst.value_id * KeelIrAst.value_id) list -> ((((KeelIrAst.value_id
  list * KeelIrAst.value_id list) * ir_guard
  list) * tag_facts) * KeelIrAst.value_id list) -> KeelIrAst.ir_instr ->
  (((KeelIrAst.value_id list * KeelIrAst.value_id list) * ir_guard
  list) * tag_facts) * KeelIrAst.value_id list

val arrive_handlers_on_suspend :
  KeelIrAst.ir_func -> KeelIrAst.value_id list -> KeelIrAst.value_id list ->
  ir_guard list -> tag_facts -> KeelIrAst.value_id list -> incoming_map ->
  bool -> incoming_map * bool

val edge_tags_for :
  KeelIrAst.ir_func -> int -> KeelIrAst.value_id list -> tag_facts ->
  tag_facts

val step_block_flow :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  site_key list -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list ->
  (KeelIrAst.value_id * KeelIrAst.value_id) list -> KeelIrAst.ir_block ->
  incoming_map -> incoming_map * bool

val compute_flow_loop :
  int -> (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  site_key list -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  (KeelIrAst.value_id * (KeelIrAst.value_id * char list)) list ->
  (KeelIrAst.value_id * KeelIrAst.value_id) list -> incoming_map ->
  incoming_map

val compute_incoming_full :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  site_key list -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  incoming_map

val check_operand :
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> KeelIrAst.value_id -> (char list,
  KeelIrAst.ir_ty) sum

val check_operands :
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> KeelIrAst.value_id list -> (char list,
  KeelIrAst.ir_ty list) sum

val check_edge :
  KeelIrAst.ir_func -> (KeelIrAst.value_id * KeelIrAst.ir_ty) list ->
  KeelIrAst.value_id list -> KeelIrAst.value_id list -> KeelIrAst.ir_edge ->
  (char list, unit) sum

val non_poly_effs : char list list -> char list list -> char list list

val check_unary_ty : char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> bool

val check_binary_ty :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  char list -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty -> KeelIrAst.ir_ty ->
  (char list, unit) sum

val has_len_field_ty : KeelIrAst.ir_ty -> bool

val check_copy_fields :
  KeelIrAst.ir_field list -> char list list -> KeelIrAst.ir_ty list ->
  (char list, unit) sum

val check_builtin_result :
  (char list, KeelIrAst.ir_ty) sum -> KeelIrAst.ir_ty -> (char list, unit) sum

val check_instr_effects_and_typing :
  KeelIrAst.ir_program -> KeelIrAst.ir_func -> KeelIrAst.value_id list ->
  tag_facts -> KeelIrAst.ir_instr -> KeelIrAst.ir_ty list -> (char list,
  unit) sum

val check_guard_transition :
  ir_guard list -> KeelIrAst.ir_instr -> (char list, unit) sum

val check_block_code_full :
  KeelIrAst.ir_program -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> (KeelIrAst.value_id * KeelIrAst.value_id) list
  -> site_key list -> KeelIrAst.value_id list -> KeelIrAst.value_id list ->
  ir_guard list -> tag_facts -> KeelIrAst.value_id list -> KeelIrAst.ir_instr
  list -> (char list, (((KeelIrAst.value_id list * KeelIrAst.value_id
  list) * ir_guard list) * tag_facts) * KeelIrAst.value_id list) sum

val is_unreachable_stub : KeelIrAst.ir_func -> int -> bool

val check_term_in :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> ir_guard list -> KeelIrAst.ir_term ->
  (char list, unit) sum

val check_block :
  KeelIrAst.ir_program -> KeelIrAst.ir_func ->
  (KeelIrAst.value_id * KeelIrAst.ir_ty) list -> KeelIrAst.value_id list ->
  KeelIrAst.value_id list -> site_key list -> incoming_map ->
  KeelIrAst.ir_block -> (char list, unit) sum

val validate_func :
  KeelIrAst.ir_program -> KeelIrAst.ir_func -> (char list, unit) sum

val check_witness_coherence : KeelIrAst.ir_program -> (char list, unit) sum

val func_param_tvars : KeelIrAst.ir_func -> char list list

val str_ends_with_dot : char list -> char list -> bool

val func_direct_callees : KeelIrAst.ir_func -> char list list

val func_wraps_evidence_param : KeelIrAst.ir_func -> bool

val func_has_expanding_witness_self_call : KeelIrAst.ir_func -> bool

val can_reach_fn :
  int -> KeelIrAst.ir_func list -> char list list -> char list -> char list
  -> bool

val check_inv036_witness_graph : KeelIrAst.ir_program -> bool

val check_const_init :
  (char list * KeelIrAst.ir_schema) list -> KeelIrAst.ir_func list ->
  (char list * char list) -> (char list, unit) sum

val check_entry : KeelIrAst.ir_program -> (char list, unit) sum

val validate_program : KeelIrAst.ir_program -> (char list, unit) sum
