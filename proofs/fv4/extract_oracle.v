(** FV-4: Rocq-to-OCaml Extraction of the Proven `Ir_validate` Reference Oracle.

    Extracts `validate_program` and the `KeelIrAst` types to
    `proofs/fv4/extracted/ir_validate_oracle.{ml,mli}` using standard OCaml
    `bool`, `list`, `option`, `int` (for `nat` indices/labels), and `string`
    (`char list`), while keeping Rocq's exact arbitrary-precision `Z` (omitting
    `ExtrOcamlZInt`) so signed 64-bit `Int64` literals (`Int64.min_int` /
    `Int64.max_int`) and 64-bit IEEE-754 float bit patterns never suffer 63-bit
    OCaml `int` truncation. Freshness is verified in `proofs/Makefile`
    (`check-extract`). *)

From Stdlib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
From KeelProofs.fv4 Require Import ir_ast ir_validate_spec.

Set Extraction Output Directory "fv4/extracted".
Extraction "ir_validate_oracle.ml"
  KeelIrAst.ir_ty
  KeelIrAst.ir_literal
  KeelIrAst.ir_field
  KeelIrAst.ir_schema
  KeelIrAst.ir_opcode
  KeelIrAst.ir_instr
  KeelIrAst.ir_term
  KeelIrAst.ir_block
  KeelIrAst.ir_func
  KeelIrAst.ir_entry_mode
  KeelIrAst.ir_cli_ret
  KeelIrAst.ir_program
  KeelIrAst.fn_slot_count
  validate_program.
