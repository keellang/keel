From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "x86".
  Definition model := "64".
  Definition abi := "standard".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "runtime/native/keel_cabi_check.c".
  Definition normalized := true.
End Info.

Definition _KeelConstInit : ident := $"KeelConstInit".
Definition _KeelFnDesc : ident := $"KeelFnDesc".
Definition _KeelFrame : ident := $"KeelFrame".
Definition _KeelModule : ident := $"KeelModule".
Definition _KeelRt : ident := $"KeelRt".
Definition _KeelSchema : ident := $"KeelSchema".
Definition _KeelSpan : ident := $"KeelSpan".
Definition _KeelVal : ident := $"KeelVal".
Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition _abi_version : ident := $"abi_version".
Definition _b0 : ident := $"b0".
Definition _body : ident := $"body".
Definition _cabi_check_fail : ident := $"cabi_check_fail".
Definition _ci : ident := $"ci".
Definition _code : ident := $"code".
Definition _col : ident := $"col".
Definition _const_count : ident := $"const_count".
Definition _consts : ident := $"consts".
Definition _count : ident := $"count".
Definition _data : ident := $"data".
Definition _elem_size : ident := $"elem_size".
Definition _entry_pc : ident := $"entry_pc".
Definition _extra_bytes : ident := $"extra_bytes".
Definition _fd : ident := $"fd".
Definition _field_count : ident := $"field_count".
Definition _field_offset : ident := $"field_offset".
Definition _fields : ident := $"fields".
Definition _fn_count : ident := $"fn_count".
Definition _fn_id : ident := $"fn_id".
Definition _fns : ident := $"fns".
Definition _i : ident := $"i".
Definition _j : ident := $"j".
Definition _j__1 : ident := $"j__1".
Definition _keel_cabi_check_flex_align8 : ident := $"keel_cabi_check_flex_align8".
Definition _keel_cabi_check_module : ident := $"keel_cabi_check_module".
Definition _keel_cabi_check_rune : ident := $"keel_cabi_check_rune".
Definition _keel_cabi_check_utf8 : ident := $"keel_cabi_check_utf8".
Definition _kind : ident := $"kind".
Definition _len : ident := $"len".
Definition _line : ident := $"line".
Definition _main : ident := $"main".
Definition _min_struct_size : ident := $"min_struct_size".
Definition _mod : ident := $"mod".
Definition _name : ident := $"name".
Definition _out_aligned : ident := $"out_aligned".
Definition _out_err_code : ident := $"out_err_code".
Definition _param_count : ident := $"param_count".
Definition _param_slots : ident := $"param_slots".
Definition _payload : ident := $"payload".
Definition _r : ident := $"r".
Definition _sc : ident := $"sc".
Definition _schema_count : ident := $"schema_count".
Definition _schemas : ident := $"schemas".
Definition _slot_count : ident := $"slot_count".
Definition _source : ident := $"source".
Definition _span_count : ident := $"span_count".
Definition _spans : ident := $"spans".
Definition _start : ident := $"start".
Definition _step : ident := $"step".
Definition _stop : ident := $"stop".
Definition _sz : ident := $"sz".
Definition _tag : ident := $"tag".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'100 : ident := 227%positive.
Definition _t'101 : ident := 228%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'26 : ident := 153%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'42 : ident := 169%positive.
Definition _t'43 : ident := 170%positive.
Definition _t'44 : ident := 171%positive.
Definition _t'45 : ident := 172%positive.
Definition _t'46 : ident := 173%positive.
Definition _t'47 : ident := 174%positive.
Definition _t'48 : ident := 175%positive.
Definition _t'49 : ident := 176%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'50 : ident := 177%positive.
Definition _t'51 : ident := 178%positive.
Definition _t'52 : ident := 179%positive.
Definition _t'53 : ident := 180%positive.
Definition _t'54 : ident := 181%positive.
Definition _t'55 : ident := 182%positive.
Definition _t'56 : ident := 183%positive.
Definition _t'57 : ident := 184%positive.
Definition _t'58 : ident := 185%positive.
Definition _t'59 : ident := 186%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'60 : ident := 187%positive.
Definition _t'61 : ident := 188%positive.
Definition _t'62 : ident := 189%positive.
Definition _t'63 : ident := 190%positive.
Definition _t'64 : ident := 191%positive.
Definition _t'65 : ident := 192%positive.
Definition _t'66 : ident := 193%positive.
Definition _t'67 : ident := 194%positive.
Definition _t'68 : ident := 195%positive.
Definition _t'69 : ident := 196%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'70 : ident := 197%positive.
Definition _t'71 : ident := 198%positive.
Definition _t'72 : ident := 199%positive.
Definition _t'73 : ident := 200%positive.
Definition _t'74 : ident := 201%positive.
Definition _t'75 : ident := 202%positive.
Definition _t'76 : ident := 203%positive.
Definition _t'77 : ident := 204%positive.
Definition _t'78 : ident := 205%positive.
Definition _t'79 : ident := 206%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'80 : ident := 207%positive.
Definition _t'81 : ident := 208%positive.
Definition _t'82 : ident := 209%positive.
Definition _t'83 : ident := 210%positive.
Definition _t'84 : ident := 211%positive.
Definition _t'85 : ident := 212%positive.
Definition _t'86 : ident := 213%positive.
Definition _t'87 : ident := 214%positive.
Definition _t'88 : ident := 215%positive.
Definition _t'89 : ident := 216%positive.
Definition _t'9 : ident := 136%positive.
Definition _t'90 : ident := 217%positive.
Definition _t'91 : ident := 218%positive.
Definition _t'92 : ident := 219%positive.
Definition _t'93 : ident := 220%positive.
Definition _t'94 : ident := 221%positive.
Definition _t'95 : ident := 222%positive.
Definition _t'96 : ident := 223%positive.
Definition _t'97 : ident := 224%positive.
Definition _t'98 : ident := 225%positive.
Definition _t'99 : ident := 226%positive.

Definition f_keel_cabi_check_rune := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_r, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Ogt (Etempvar _r tuint)
                 (Econst_int (Int.repr 1114111) tuint) tint)
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
    Sskip)
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop Oge (Etempvar _r tuint)
                     (Econst_int (Int.repr 55296) tuint) tint)
        (Sset _t'1
          (Ecast
            (Ebinop Ole (Etempvar _r tuint)
              (Econst_int (Int.repr 57343) tuint) tint) tbool))
        (Sset _t'1 (Econst_int (Int.repr 0) tint)))
      (Sifthenelse (Etempvar _t'1 tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip))
    (Sreturn (Some (Econst_int (Int.repr 1) tint)))))
|}.

Definition f_keel_cabi_check_flex_align8 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_min_struct_size, tulong) :: (_field_offset, tulong) ::
                (_count, tulong) :: (_elem_size, tulong) ::
                (_extra_bytes, tulong) :: (_out_aligned, (tptr tulong)) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_body, tulong) :: (_sz, tulong) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _out_aligned (tptr tulong))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
    Sskip)
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _elem_size tulong)
                     (Econst_int (Int.repr 0) tuint) tint)
        (Sset _t'1
          (Ecast
            (Ebinop Ogt (Etempvar _count tulong)
              (Ebinop Odiv
                (Ebinop Osub (Econst_long (Int64.repr (-1)) tulong)
                  (Etempvar _field_offset tulong) tulong)
                (Etempvar _elem_size tulong) tulong) tint) tbool))
        (Sset _t'1 (Econst_int (Int.repr 0) tint)))
      (Sifthenelse (Etempvar _t'1 tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip))
    (Ssequence
      (Sset _body
        (Ebinop Omul (Etempvar _count tulong) (Etempvar _elem_size tulong)
          tulong))
      (Ssequence
        (Sset _sz
          (Ebinop Oadd (Etempvar _field_offset tulong)
            (Etempvar _body tulong) tulong))
        (Ssequence
          (Sifthenelse (Ebinop Ogt (Etempvar _extra_bytes tulong)
                         (Ebinop Osub (Econst_long (Int64.repr (-1)) tulong)
                           (Etempvar _sz tulong) tulong) tint)
            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
            Sskip)
          (Ssequence
            (Sset _sz
              (Ebinop Oadd (Etempvar _sz tulong)
                (Etempvar _extra_bytes tulong) tulong))
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _sz tulong)
                             (Etempvar _min_struct_size tulong) tint)
                (Sset _sz (Etempvar _min_struct_size tulong))
                Sskip)
              (Ssequence
                (Sifthenelse (Ebinop Ogt (Etempvar _sz tulong)
                               (Ebinop Osub
                                 (Econst_long (Int64.repr (-1)) tulong)
                                 (Econst_int (Int.repr 7) tuint) tulong)
                               tint)
                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                  Sskip)
                (Ssequence
                  (Sassign
                    (Ederef (Etempvar _out_aligned (tptr tulong)) tulong)
                    (Ebinop Oand
                      (Ebinop Oadd (Etempvar _sz tulong)
                        (Econst_int (Int.repr 7) tuint) tulong)
                      (Eunop Onotint
                        (Ecast (Econst_int (Int.repr 7) tuint) tulong)
                        tulong) tulong))
                  (Sreturn (Some (Econst_int (Int.repr 1) tint))))))))))))
|}.

Definition f_keel_cabi_check_utf8 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_data, (tptr tuchar)) :: (_len, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tulong) :: (_b0, tuchar) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'29, tuchar) :: (_t'28, tuchar) ::
               (_t'27, tuchar) :: (_t'26, tuchar) :: (_t'25, tuchar) ::
               (_t'24, tuchar) :: (_t'23, tuchar) :: (_t'22, tuchar) ::
               (_t'21, tuchar) :: (_t'20, tuchar) :: (_t'19, tuchar) ::
               (_t'18, tuchar) :: (_t'17, tuchar) :: (_t'16, tuchar) ::
               (_t'15, tuchar) :: (_t'14, tuchar) :: (_t'13, tuchar) ::
               (_t'12, tuchar) :: (_t'11, tuchar) :: (_t'10, tuchar) ::
               (_t'9, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Oeq (Etempvar _len tulong)
                 (Econst_int (Int.repr 0) tuint) tint)
    (Sreturn (Some (Econst_int (Int.repr 1) tint)))
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _data (tptr tuchar))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip)
    (Ssequence
      (Sset _i (Ecast (Econst_int (Int.repr 0) tuint) tulong))
      (Ssequence
        (Swhile
          (Ebinop Olt (Etempvar _i tulong) (Etempvar _len tulong) tint)
          (Ssequence
            (Ssequence
              (Sset _t'29
                (Ederef
                  (Ebinop Oadd (Etempvar _data (tptr tuchar))
                    (Etempvar _i tulong) (tptr tuchar)) tuchar))
              (Sset _b0 (Ecast (Etempvar _t'29 tuchar) tuchar)))
            (Sifthenelse (Ebinop Olt (Etempvar _b0 tuchar)
                           (Econst_int (Int.repr 128) tuint) tint)
              (Sset _i
                (Ebinop Oadd (Etempvar _i tulong)
                  (Econst_int (Int.repr 1) tuint) tulong))
              (Ssequence
                (Sifthenelse (Ebinop Oge (Etempvar _b0 tuchar)
                               (Econst_int (Int.repr 194) tuint) tint)
                  (Sset _t'8
                    (Ecast
                      (Ebinop Ole (Etempvar _b0 tuchar)
                        (Econst_int (Int.repr 223) tuint) tint) tbool))
                  (Sset _t'8 (Econst_int (Int.repr 0) tint)))
                (Sifthenelse (Etempvar _t'8 tint)
                  (Ssequence
                    (Sifthenelse (Ebinop Olt
                                   (Ebinop Osub (Etempvar _len tulong)
                                     (Etempvar _i tulong) tulong)
                                   (Econst_int (Int.repr 2) tuint) tint)
                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                      Sskip)
                    (Ssequence
                      (Ssequence
                        (Sset _t'28
                          (Ederef
                            (Ebinop Oadd (Etempvar _data (tptr tuchar))
                              (Ebinop Oadd (Etempvar _i tulong)
                                (Econst_int (Int.repr 1) tuint) tulong)
                              (tptr tuchar)) tuchar))
                        (Sifthenelse (Ebinop One
                                       (Ebinop Oand (Etempvar _t'28 tuchar)
                                         (Econst_int (Int.repr 192) tuint)
                                         tuint)
                                       (Econst_int (Int.repr 128) tuint)
                                       tint)
                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                          Sskip))
                      (Sset _i
                        (Ebinop Oadd (Etempvar _i tulong)
                          (Econst_int (Int.repr 2) tuint) tulong))))
                  (Sifthenelse (Ebinop Oeq (Etempvar _b0 tuchar)
                                 (Econst_int (Int.repr 224) tuint) tint)
                    (Ssequence
                      (Sifthenelse (Ebinop Olt
                                     (Ebinop Osub (Etempvar _len tulong)
                                       (Etempvar _i tulong) tulong)
                                     (Econst_int (Int.repr 3) tuint) tint)
                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                        Sskip)
                      (Ssequence
                        (Ssequence
                          (Ssequence
                            (Sset _t'26
                              (Ederef
                                (Ebinop Oadd (Etempvar _data (tptr tuchar))
                                  (Ebinop Oadd (Etempvar _i tulong)
                                    (Econst_int (Int.repr 1) tuint) tulong)
                                  (tptr tuchar)) tuchar))
                            (Sifthenelse (Ebinop Olt (Etempvar _t'26 tuchar)
                                           (Econst_int (Int.repr 160) tuint)
                                           tint)
                              (Sset _t'1 (Econst_int (Int.repr 1) tint))
                              (Ssequence
                                (Sset _t'27
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _data (tptr tuchar))
                                      (Ebinop Oadd (Etempvar _i tulong)
                                        (Econst_int (Int.repr 1) tuint)
                                        tulong) (tptr tuchar)) tuchar))
                                (Sset _t'1
                                  (Ecast
                                    (Ebinop Ogt (Etempvar _t'27 tuchar)
                                      (Econst_int (Int.repr 191) tuint) tint)
                                    tbool)))))
                          (Sifthenelse (Etempvar _t'1 tint)
                            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                            Sskip))
                        (Ssequence
                          (Ssequence
                            (Sset _t'25
                              (Ederef
                                (Ebinop Oadd (Etempvar _data (tptr tuchar))
                                  (Ebinop Oadd (Etempvar _i tulong)
                                    (Econst_int (Int.repr 2) tuint) tulong)
                                  (tptr tuchar)) tuchar))
                            (Sifthenelse (Ebinop One
                                           (Ebinop Oand
                                             (Etempvar _t'25 tuchar)
                                             (Econst_int (Int.repr 192) tuint)
                                             tuint)
                                           (Econst_int (Int.repr 128) tuint)
                                           tint)
                              (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                              Sskip))
                          (Sset _i
                            (Ebinop Oadd (Etempvar _i tulong)
                              (Econst_int (Int.repr 3) tuint) tulong)))))
                    (Ssequence
                      (Ssequence
                        (Sifthenelse (Ebinop Oge (Etempvar _b0 tuchar)
                                       (Econst_int (Int.repr 225) tuint)
                                       tint)
                          (Sset _t'6
                            (Ecast
                              (Ebinop Ole (Etempvar _b0 tuchar)
                                (Econst_int (Int.repr 236) tuint) tint)
                              tbool))
                          (Sset _t'6 (Econst_int (Int.repr 0) tint)))
                        (Sifthenelse (Etempvar _t'6 tint)
                          (Sset _t'7 (Econst_int (Int.repr 1) tint))
                          (Sifthenelse (Ebinop Oge (Etempvar _b0 tuchar)
                                         (Econst_int (Int.repr 238) tuint)
                                         tint)
                            (Ssequence
                              (Sset _t'7
                                (Ecast
                                  (Ebinop Ole (Etempvar _b0 tuchar)
                                    (Econst_int (Int.repr 239) tuint) tint)
                                  tbool))
                              (Sset _t'7 (Ecast (Etempvar _t'7 tint) tbool)))
                            (Sset _t'7
                              (Ecast (Econst_int (Int.repr 0) tint) tbool)))))
                      (Sifthenelse (Etempvar _t'7 tint)
                        (Ssequence
                          (Sifthenelse (Ebinop Olt
                                         (Ebinop Osub (Etempvar _len tulong)
                                           (Etempvar _i tulong) tulong)
                                         (Econst_int (Int.repr 3) tuint)
                                         tint)
                            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                            Sskip)
                          (Ssequence
                            (Ssequence
                              (Sset _t'24
                                (Ederef
                                  (Ebinop Oadd (Etempvar _data (tptr tuchar))
                                    (Ebinop Oadd (Etempvar _i tulong)
                                      (Econst_int (Int.repr 1) tuint) tulong)
                                    (tptr tuchar)) tuchar))
                              (Sifthenelse (Ebinop One
                                             (Ebinop Oand
                                               (Etempvar _t'24 tuchar)
                                               (Econst_int (Int.repr 192) tuint)
                                               tuint)
                                             (Econst_int (Int.repr 128) tuint)
                                             tint)
                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                Sskip))
                            (Ssequence
                              (Ssequence
                                (Sset _t'23
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _data (tptr tuchar))
                                      (Ebinop Oadd (Etempvar _i tulong)
                                        (Econst_int (Int.repr 2) tuint)
                                        tulong) (tptr tuchar)) tuchar))
                                (Sifthenelse (Ebinop One
                                               (Ebinop Oand
                                                 (Etempvar _t'23 tuchar)
                                                 (Econst_int (Int.repr 192) tuint)
                                                 tuint)
                                               (Econst_int (Int.repr 128) tuint)
                                               tint)
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                  Sskip))
                              (Sset _i
                                (Ebinop Oadd (Etempvar _i tulong)
                                  (Econst_int (Int.repr 3) tuint) tulong)))))
                        (Sifthenelse (Ebinop Oeq (Etempvar _b0 tuchar)
                                       (Econst_int (Int.repr 237) tuint)
                                       tint)
                          (Ssequence
                            (Sifthenelse (Ebinop Olt
                                           (Ebinop Osub
                                             (Etempvar _len tulong)
                                             (Etempvar _i tulong) tulong)
                                           (Econst_int (Int.repr 3) tuint)
                                           tint)
                              (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'21
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _data (tptr tuchar))
                                        (Ebinop Oadd (Etempvar _i tulong)
                                          (Econst_int (Int.repr 1) tuint)
                                          tulong) (tptr tuchar)) tuchar))
                                  (Sifthenelse (Ebinop Olt
                                                 (Etempvar _t'21 tuchar)
                                                 (Econst_int (Int.repr 128) tuint)
                                                 tint)
                                    (Sset _t'2
                                      (Econst_int (Int.repr 1) tint))
                                    (Ssequence
                                      (Sset _t'22
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _data (tptr tuchar))
                                            (Ebinop Oadd (Etempvar _i tulong)
                                              (Econst_int (Int.repr 1) tuint)
                                              tulong) (tptr tuchar)) tuchar))
                                      (Sset _t'2
                                        (Ecast
                                          (Ebinop Ogt (Etempvar _t'22 tuchar)
                                            (Econst_int (Int.repr 159) tuint)
                                            tint) tbool)))))
                                (Sifthenelse (Etempvar _t'2 tint)
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                  Sskip))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'20
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _data (tptr tuchar))
                                        (Ebinop Oadd (Etempvar _i tulong)
                                          (Econst_int (Int.repr 2) tuint)
                                          tulong) (tptr tuchar)) tuchar))
                                  (Sifthenelse (Ebinop One
                                                 (Ebinop Oand
                                                   (Etempvar _t'20 tuchar)
                                                   (Econst_int (Int.repr 192) tuint)
                                                   tuint)
                                                 (Econst_int (Int.repr 128) tuint)
                                                 tint)
                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                    Sskip))
                                (Sset _i
                                  (Ebinop Oadd (Etempvar _i tulong)
                                    (Econst_int (Int.repr 3) tuint) tulong)))))
                          (Sifthenelse (Ebinop Oeq (Etempvar _b0 tuchar)
                                         (Econst_int (Int.repr 240) tuint)
                                         tint)
                            (Ssequence
                              (Sifthenelse (Ebinop Olt
                                             (Ebinop Osub
                                               (Etempvar _len tulong)
                                               (Etempvar _i tulong) tulong)
                                             (Econst_int (Int.repr 4) tuint)
                                             tint)
                                (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                Sskip)
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'18
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _data (tptr tuchar))
                                          (Ebinop Oadd (Etempvar _i tulong)
                                            (Econst_int (Int.repr 1) tuint)
                                            tulong) (tptr tuchar)) tuchar))
                                    (Sifthenelse (Ebinop Olt
                                                   (Etempvar _t'18 tuchar)
                                                   (Econst_int (Int.repr 144) tuint)
                                                   tint)
                                      (Sset _t'3
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Sset _t'19
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _data (tptr tuchar))
                                              (Ebinop Oadd
                                                (Etempvar _i tulong)
                                                (Econst_int (Int.repr 1) tuint)
                                                tulong) (tptr tuchar))
                                            tuchar))
                                        (Sset _t'3
                                          (Ecast
                                            (Ebinop Ogt
                                              (Etempvar _t'19 tuchar)
                                              (Econst_int (Int.repr 191) tuint)
                                              tint) tbool)))))
                                  (Sifthenelse (Etempvar _t'3 tint)
                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                    Sskip))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'17
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _data (tptr tuchar))
                                          (Ebinop Oadd (Etempvar _i tulong)
                                            (Econst_int (Int.repr 2) tuint)
                                            tulong) (tptr tuchar)) tuchar))
                                    (Sifthenelse (Ebinop One
                                                   (Ebinop Oand
                                                     (Etempvar _t'17 tuchar)
                                                     (Econst_int (Int.repr 192) tuint)
                                                     tuint)
                                                   (Econst_int (Int.repr 128) tuint)
                                                   tint)
                                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                      Sskip))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'16
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _data (tptr tuchar))
                                            (Ebinop Oadd (Etempvar _i tulong)
                                              (Econst_int (Int.repr 3) tuint)
                                              tulong) (tptr tuchar)) tuchar))
                                      (Sifthenelse (Ebinop One
                                                     (Ebinop Oand
                                                       (Etempvar _t'16 tuchar)
                                                       (Econst_int (Int.repr 192) tuint)
                                                       tuint)
                                                     (Econst_int (Int.repr 128) tuint)
                                                     tint)
                                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                        Sskip))
                                    (Sset _i
                                      (Ebinop Oadd (Etempvar _i tulong)
                                        (Econst_int (Int.repr 4) tuint)
                                        tulong))))))
                            (Ssequence
                              (Sifthenelse (Ebinop Oge (Etempvar _b0 tuchar)
                                             (Econst_int (Int.repr 241) tuint)
                                             tint)
                                (Sset _t'5
                                  (Ecast
                                    (Ebinop Ole (Etempvar _b0 tuchar)
                                      (Econst_int (Int.repr 243) tuint) tint)
                                    tbool))
                                (Sset _t'5 (Econst_int (Int.repr 0) tint)))
                              (Sifthenelse (Etempvar _t'5 tint)
                                (Ssequence
                                  (Sifthenelse (Ebinop Olt
                                                 (Ebinop Osub
                                                   (Etempvar _len tulong)
                                                   (Etempvar _i tulong)
                                                   tulong)
                                                 (Econst_int (Int.repr 4) tuint)
                                                 tint)
                                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                    Sskip)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'15
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _data (tptr tuchar))
                                            (Ebinop Oadd (Etempvar _i tulong)
                                              (Econst_int (Int.repr 1) tuint)
                                              tulong) (tptr tuchar)) tuchar))
                                      (Sifthenelse (Ebinop One
                                                     (Ebinop Oand
                                                       (Etempvar _t'15 tuchar)
                                                       (Econst_int (Int.repr 192) tuint)
                                                       tuint)
                                                     (Econst_int (Int.repr 128) tuint)
                                                     tint)
                                        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                        Sskip))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'14
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _data (tptr tuchar))
                                              (Ebinop Oadd
                                                (Etempvar _i tulong)
                                                (Econst_int (Int.repr 2) tuint)
                                                tulong) (tptr tuchar))
                                            tuchar))
                                        (Sifthenelse (Ebinop One
                                                       (Ebinop Oand
                                                         (Etempvar _t'14 tuchar)
                                                         (Econst_int (Int.repr 192) tuint)
                                                         tuint)
                                                       (Econst_int (Int.repr 128) tuint)
                                                       tint)
                                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                          Sskip))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'13
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _data (tptr tuchar))
                                                (Ebinop Oadd
                                                  (Etempvar _i tulong)
                                                  (Econst_int (Int.repr 3) tuint)
                                                  tulong) (tptr tuchar))
                                              tuchar))
                                          (Sifthenelse (Ebinop One
                                                         (Ebinop Oand
                                                           (Etempvar _t'13 tuchar)
                                                           (Econst_int (Int.repr 192) tuint)
                                                           tuint)
                                                         (Econst_int (Int.repr 128) tuint)
                                                         tint)
                                            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                            Sskip))
                                        (Sset _i
                                          (Ebinop Oadd (Etempvar _i tulong)
                                            (Econst_int (Int.repr 4) tuint)
                                            tulong))))))
                                (Sifthenelse (Ebinop Oeq
                                               (Etempvar _b0 tuchar)
                                               (Econst_int (Int.repr 244) tuint)
                                               tint)
                                  (Ssequence
                                    (Sifthenelse (Ebinop Olt
                                                   (Ebinop Osub
                                                     (Etempvar _len tulong)
                                                     (Etempvar _i tulong)
                                                     tulong)
                                                   (Econst_int (Int.repr 4) tuint)
                                                   tint)
                                      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                      Sskip)
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'11
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _data (tptr tuchar))
                                                (Ebinop Oadd
                                                  (Etempvar _i tulong)
                                                  (Econst_int (Int.repr 1) tuint)
                                                  tulong) (tptr tuchar))
                                              tuchar))
                                          (Sifthenelse (Ebinop Olt
                                                         (Etempvar _t'11 tuchar)
                                                         (Econst_int (Int.repr 128) tuint)
                                                         tint)
                                            (Sset _t'4
                                              (Econst_int (Int.repr 1) tint))
                                            (Ssequence
                                              (Sset _t'12
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Etempvar _data (tptr tuchar))
                                                    (Ebinop Oadd
                                                      (Etempvar _i tulong)
                                                      (Econst_int (Int.repr 1) tuint)
                                                      tulong) (tptr tuchar))
                                                  tuchar))
                                              (Sset _t'4
                                                (Ecast
                                                  (Ebinop Ogt
                                                    (Etempvar _t'12 tuchar)
                                                    (Econst_int (Int.repr 143) tuint)
                                                    tint) tbool)))))
                                        (Sifthenelse (Etempvar _t'4 tint)
                                          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                          Sskip))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'10
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _data (tptr tuchar))
                                                (Ebinop Oadd
                                                  (Etempvar _i tulong)
                                                  (Econst_int (Int.repr 2) tuint)
                                                  tulong) (tptr tuchar))
                                              tuchar))
                                          (Sifthenelse (Ebinop One
                                                         (Ebinop Oand
                                                           (Etempvar _t'10 tuchar)
                                                           (Econst_int (Int.repr 192) tuint)
                                                           tuint)
                                                         (Econst_int (Int.repr 128) tuint)
                                                         tint)
                                            (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                            Sskip))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'9
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Etempvar _data (tptr tuchar))
                                                  (Ebinop Oadd
                                                    (Etempvar _i tulong)
                                                    (Econst_int (Int.repr 3) tuint)
                                                    tulong) (tptr tuchar))
                                                tuchar))
                                            (Sifthenelse (Ebinop One
                                                           (Ebinop Oand
                                                             (Etempvar _t'9 tuchar)
                                                             (Econst_int (Int.repr 192) tuint)
                                                             tuint)
                                                           (Econst_int (Int.repr 128) tuint)
                                                           tint)
                                              (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                                              Sskip))
                                          (Sset _i
                                            (Ebinop Oadd (Etempvar _i tulong)
                                              (Econst_int (Int.repr 4) tuint)
                                              tulong))))))
                                  (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))))))
        (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))
|}.

Definition f_cabi_check_fail := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_out_err_code, (tptr tint)) :: (_code, tint) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop One (Etempvar _out_err_code (tptr tint))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sassign (Ederef (Etempvar _out_err_code (tptr tint)) tint)
      (Etempvar _code tint))
    Sskip)
  (Sreturn (Some (Econst_int (Int.repr 0) tint))))
|}.

Definition f_keel_cabi_check_module := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_mod, (tptr (Tstruct _KeelModule noattr))) ::
                (_out_err_code, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tint) :: (_sc, (tptr (Tstruct _KeelSchema noattr))) ::
               (_j, tint) :: (_fd, (tptr (Tstruct _KeelFnDesc noattr))) ::
               (_j__1, tint) ::
               (_ci, (tptr (Tstruct _KeelConstInit noattr))) ::
               (_t'42, tint) :: (_t'41, tint) :: (_t'40, tint) ::
               (_t'39, tint) :: (_t'38, tint) :: (_t'37, tint) ::
               (_t'36, tint) :: (_t'35, tint) :: (_t'34, tint) ::
               (_t'33, tint) :: (_t'32, tint) :: (_t'31, tint) ::
               (_t'30, tint) :: (_t'29, tint) :: (_t'28, tint) ::
               (_t'27, tint) :: (_t'26, tint) :: (_t'25, tint) ::
               (_t'24, tint) :: (_t'23, tint) :: (_t'22, tint) ::
               (_t'21, tint) :: (_t'20, tint) :: (_t'19, tint) ::
               (_t'18, tint) :: (_t'17, tint) :: (_t'16, tint) ::
               (_t'15, tint) :: (_t'14, tint) :: (_t'13, tint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'101, tint) :: (_t'100, tint) :: (_t'99, tint) ::
               (_t'98, (tptr (Tstruct _KeelSpan noattr))) :: (_t'97, tint) ::
               (_t'96, tint) :: (_t'95, tint) ::
               (_t'94, (tptr (Tstruct _KeelSchema noattr))) ::
               (_t'93, tint) :: (_t'92, tint) ::
               (_t'91, (tptr (Tstruct _KeelSchema noattr))) ::
               (_t'90, (tptr tschar)) :: (_t'89, tint) :: (_t'88, tint) ::
               (_t'87, tint) :: (_t'86, tint) ::
               (_t'85, (tptr (tptr tschar))) :: (_t'84, tint) ::
               (_t'83, (tptr tschar)) :: (_t'82, (tptr (tptr tschar))) ::
               (_t'81, tint) :: (_t'80, tint) :: (_t'79, tint) ::
               (_t'78, (tptr (Tstruct _KeelFnDesc noattr))) ::
               (_t'77, tint) :: (_t'76, tint) :: (_t'75, tint) ::
               (_t'74, (tptr (Tstruct _KeelFnDesc noattr))) ::
               (_t'73,
                (tptr (Tfunction
                        ((tptr (Tstruct _KeelRt noattr)) ::
                         (tptr (Tstruct _KeelFrame noattr)) :: nil) tint
                        cc_default))) :: (_t'72, (tptr tschar)) ::
               (_t'71, tint) :: (_t'70, tint) :: (_t'69, tint) ::
               (_t'68, tint) :: (_t'67, tint) :: (_t'66, tint) ::
               (_t'65, tint) :: (_t'64, (tptr tint)) :: (_t'63, tint) ::
               (_t'62, tint) :: (_t'61, tint) :: (_t'60, (tptr tint)) ::
               (_t'59, tint) :: (_t'58, (tptr tint)) :: (_t'57, tint) ::
               (_t'56, tint) :: (_t'55, tint) :: (_t'54, tint) ::
               (_t'53, (tptr (Tstruct _KeelConstInit noattr))) ::
               (_t'52, tint) :: (_t'51, tint) ::
               (_t'50, (tptr (Tstruct _KeelConstInit noattr))) ::
               (_t'49, (tptr tschar)) :: (_t'48, tint) :: (_t'47, tint) ::
               (_t'46, tint) :: (_t'45, tint) :: (_t'44, tint) ::
               (_t'43, (tptr (Tstruct _KeelFnDesc noattr))) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop One (Etempvar _out_err_code (tptr tint))
                 (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Sassign (Ederef (Etempvar _out_err_code (tptr tint)) tint)
      (Econst_int (Int.repr 0) tint))
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop Oeq
                   (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Ssequence
        (Scall (Some _t'1)
          (Evar _cabi_check_fail (Tfunction ((tptr tint) :: tint :: nil) tint
                                   cc_default))
          ((Etempvar _out_err_code (tptr tint)) ::
           (Econst_int (Int.repr 1) tint) :: nil))
        (Sreturn (Some (Etempvar _t'1 tint))))
      Sskip)
    (Ssequence
      (Ssequence
        (Sset _t'101
          (Efield
            (Ederef (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
              (Tstruct _KeelModule noattr)) _abi_version tint))
        (Sifthenelse (Ebinop One (Etempvar _t'101 tint)
                       (Econst_int (Int.repr 1) tint) tint)
          (Ssequence
            (Scall (Some _t'2)
              (Evar _cabi_check_fail (Tfunction ((tptr tint) :: tint :: nil)
                                       tint cc_default))
              ((Etempvar _out_err_code (tptr tint)) ::
               (Econst_int (Int.repr 2) tint) :: nil))
            (Sreturn (Some (Etempvar _t'2 tint))))
          Sskip))
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'99
              (Efield
                (Ederef (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                  (Tstruct _KeelModule noattr)) _span_count tint))
            (Sifthenelse (Ebinop Olt (Etempvar _t'99 tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sset _t'4 (Econst_int (Int.repr 1) tint))
              (Ssequence
                (Sset _t'100
                  (Efield
                    (Ederef
                      (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                      (Tstruct _KeelModule noattr)) _span_count tint))
                (Sset _t'4
                  (Ecast
                    (Ebinop Ogt (Etempvar _t'100 tint)
                      (Ebinop Omul
                        (Ebinop Omul (Econst_int (Int.repr 16) tint)
                          (Econst_int (Int.repr 1024) tint) tint)
                        (Econst_int (Int.repr 1024) tint) tint) tint) tbool)))))
          (Sifthenelse (Etempvar _t'4 tint)
            (Ssequence
              (Scall (Some _t'3)
                (Evar _cabi_check_fail (Tfunction
                                         ((tptr tint) :: tint :: nil) tint
                                         cc_default))
                ((Etempvar _out_err_code (tptr tint)) ::
                 (Econst_int (Int.repr 3) tint) :: nil))
              (Sreturn (Some (Etempvar _t'3 tint))))
            Sskip))
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'97
                (Efield
                  (Ederef (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                    (Tstruct _KeelModule noattr)) _span_count tint))
              (Sifthenelse (Ebinop Ogt (Etempvar _t'97 tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Ssequence
                  (Sset _t'98
                    (Efield
                      (Ederef
                        (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                        (Tstruct _KeelModule noattr)) _spans
                      (tptr (Tstruct _KeelSpan noattr))))
                  (Sset _t'6
                    (Ecast
                      (Ebinop Oeq
                        (Etempvar _t'98 (tptr (Tstruct _KeelSpan noattr)))
                        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                        tint) tbool)))
                (Sset _t'6 (Econst_int (Int.repr 0) tint))))
            (Sifthenelse (Etempvar _t'6 tint)
              (Ssequence
                (Scall (Some _t'5)
                  (Evar _cabi_check_fail (Tfunction
                                           ((tptr tint) :: tint :: nil) tint
                                           cc_default))
                  ((Etempvar _out_err_code (tptr tint)) ::
                   (Econst_int (Int.repr 4) tint) :: nil))
                (Sreturn (Some (Etempvar _t'5 tint))))
              Sskip))
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'95
                  (Efield
                    (Ederef
                      (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                      (Tstruct _KeelModule noattr)) _schema_count tint))
                (Sifthenelse (Ebinop Olt (Etempvar _t'95 tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Sset _t'8 (Econst_int (Int.repr 1) tint))
                  (Ssequence
                    (Sset _t'96
                      (Efield
                        (Ederef
                          (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                          (Tstruct _KeelModule noattr)) _schema_count tint))
                    (Sset _t'8
                      (Ecast
                        (Ebinop Ogt (Etempvar _t'96 tint)
                          (Ebinop Omul (Econst_int (Int.repr 1024) tint)
                            (Econst_int (Int.repr 1024) tint) tint) tint)
                        tbool)))))
              (Sifthenelse (Etempvar _t'8 tint)
                (Ssequence
                  (Scall (Some _t'7)
                    (Evar _cabi_check_fail (Tfunction
                                             ((tptr tint) :: tint :: nil)
                                             tint cc_default))
                    ((Etempvar _out_err_code (tptr tint)) ::
                     (Econst_int (Int.repr 5) tint) :: nil))
                  (Sreturn (Some (Etempvar _t'7 tint))))
                Sskip))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Sset _t'93
                    (Efield
                      (Ederef
                        (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                        (Tstruct _KeelModule noattr)) _schema_count tint))
                  (Sifthenelse (Ebinop Ogt (Etempvar _t'93 tint)
                                 (Econst_int (Int.repr 0) tint) tint)
                    (Ssequence
                      (Sset _t'94
                        (Efield
                          (Ederef
                            (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                            (Tstruct _KeelModule noattr)) _schemas
                          (tptr (Tstruct _KeelSchema noattr))))
                      (Sset _t'10
                        (Ecast
                          (Ebinop Oeq
                            (Etempvar _t'94 (tptr (Tstruct _KeelSchema noattr)))
                            (Ecast (Econst_int (Int.repr 0) tint)
                              (tptr tvoid)) tint) tbool)))
                    (Sset _t'10 (Econst_int (Int.repr 0) tint))))
                (Sifthenelse (Etempvar _t'10 tint)
                  (Ssequence
                    (Scall (Some _t'9)
                      (Evar _cabi_check_fail (Tfunction
                                               ((tptr tint) :: tint :: nil)
                                               tint cc_default))
                      ((Etempvar _out_err_code (tptr tint)) ::
                       (Econst_int (Int.repr 6) tint) :: nil))
                    (Sreturn (Some (Etempvar _t'9 tint))))
                  Sskip))
              (Ssequence
                (Sset _i (Econst_int (Int.repr 0) tint))
                (Ssequence
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Sset _t'92
                          (Efield
                            (Ederef
                              (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                              (Tstruct _KeelModule noattr)) _schema_count
                            tint))
                        (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                       (Etempvar _t'92 tint) tint)
                          Sskip
                          Sbreak))
                      (Ssequence
                        (Ssequence
                          (Sset _t'91
                            (Efield
                              (Ederef
                                (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                (Tstruct _KeelModule noattr)) _schemas
                              (tptr (Tstruct _KeelSchema noattr))))
                          (Sset _sc
                            (Ebinop Oadd
                              (Etempvar _t'91 (tptr (Tstruct _KeelSchema noattr)))
                              (Etempvar _i tint)
                              (tptr (Tstruct _KeelSchema noattr)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'90
                              (Efield
                                (Ederef
                                  (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                  (Tstruct _KeelSchema noattr)) _name
                                (tptr tschar)))
                            (Sifthenelse (Ebinop Oeq
                                           (Etempvar _t'90 (tptr tschar))
                                           (Ecast
                                             (Econst_int (Int.repr 0) tint)
                                             (tptr tvoid)) tint)
                              (Ssequence
                                (Scall (Some _t'11)
                                  (Evar _cabi_check_fail (Tfunction
                                                           ((tptr tint) ::
                                                            tint :: nil) tint
                                                           cc_default))
                                  ((Etempvar _out_err_code (tptr tint)) ::
                                   (Econst_int (Int.repr 7) tint) :: nil))
                                (Sreturn (Some (Etempvar _t'11 tint))))
                              Sskip))
                          (Ssequence
                            (Ssequence
                              (Ssequence
                                (Sset _t'88
                                  (Efield
                                    (Ederef
                                      (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                      (Tstruct _KeelSchema noattr)) _kind
                                    tint))
                                (Sifthenelse (Ebinop Olt
                                               (Etempvar _t'88 tint)
                                               (Econst_int (Int.repr 0) tint)
                                               tint)
                                  (Sset _t'13 (Econst_int (Int.repr 1) tint))
                                  (Ssequence
                                    (Sset _t'89
                                      (Efield
                                        (Ederef
                                          (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                          (Tstruct _KeelSchema noattr)) _kind
                                        tint))
                                    (Sset _t'13
                                      (Ecast
                                        (Ebinop Ogt (Etempvar _t'89 tint)
                                          (Econst_int (Int.repr 2) tint)
                                          tint) tbool)))))
                              (Sifthenelse (Etempvar _t'13 tint)
                                (Ssequence
                                  (Scall (Some _t'12)
                                    (Evar _cabi_check_fail (Tfunction
                                                             ((tptr tint) ::
                                                              tint :: nil)
                                                             tint cc_default))
                                    ((Etempvar _out_err_code (tptr tint)) ::
                                     (Econst_int (Int.repr 8) tint) :: nil))
                                  (Sreturn (Some (Etempvar _t'12 tint))))
                                Sskip))
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'86
                                    (Efield
                                      (Ederef
                                        (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                        (Tstruct _KeelSchema noattr))
                                      _field_count tint))
                                  (Sifthenelse (Ebinop Olt
                                                 (Etempvar _t'86 tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Sset _t'15
                                      (Econst_int (Int.repr 1) tint))
                                    (Ssequence
                                      (Sset _t'87
                                        (Efield
                                          (Ederef
                                            (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                            (Tstruct _KeelSchema noattr))
                                          _field_count tint))
                                      (Sset _t'15
                                        (Ecast
                                          (Ebinop Ogt (Etempvar _t'87 tint)
                                            (Econst_int (Int.repr 65536) tint)
                                            tint) tbool)))))
                                (Sifthenelse (Etempvar _t'15 tint)
                                  (Ssequence
                                    (Scall (Some _t'14)
                                      (Evar _cabi_check_fail (Tfunction
                                                               ((tptr tint) ::
                                                                tint :: nil)
                                                               tint
                                                               cc_default))
                                      ((Etempvar _out_err_code (tptr tint)) ::
                                       (Econst_int (Int.repr 9) tint) :: nil))
                                    (Sreturn (Some (Etempvar _t'14 tint))))
                                  Sskip))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'81
                                    (Efield
                                      (Ederef
                                        (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                        (Tstruct _KeelSchema noattr))
                                      _field_count tint))
                                  (Sifthenelse (Ebinop Ogt
                                                 (Etempvar _t'81 tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'85
                                          (Efield
                                            (Ederef
                                              (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                              (Tstruct _KeelSchema noattr))
                                            _fields (tptr (tptr tschar))))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _t'85 (tptr (tptr tschar)))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Ssequence
                                            (Scall (Some _t'16)
                                              (Evar _cabi_check_fail 
                                              (Tfunction
                                                ((tptr tint) :: tint :: nil)
                                                tint cc_default))
                                              ((Etempvar _out_err_code (tptr tint)) ::
                                               (Econst_int (Int.repr 10) tint) ::
                                               nil))
                                            (Sreturn (Some (Etempvar _t'16 tint))))
                                          Sskip))
                                      (Ssequence
                                        (Sset _j
                                          (Econst_int (Int.repr 0) tint))
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'84
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                                    (Tstruct _KeelSchema noattr))
                                                  _field_count tint))
                                              (Sifthenelse (Ebinop Olt
                                                             (Etempvar _j tint)
                                                             (Etempvar _t'84 tint)
                                                             tint)
                                                Sskip
                                                Sbreak))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'82
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _sc (tptr (Tstruct _KeelSchema noattr)))
                                                      (Tstruct _KeelSchema noattr))
                                                    _fields
                                                    (tptr (tptr tschar))))
                                                (Ssequence
                                                  (Sset _t'83
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Etempvar _t'82 (tptr (tptr tschar)))
                                                        (Etempvar _j tint)
                                                        (tptr (tptr tschar)))
                                                      (tptr tschar)))
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _t'83 (tptr tschar))
                                                                 (Ecast
                                                                   (Econst_int (Int.repr 0) tint)
                                                                   (tptr tvoid))
                                                                 tint)
                                                    (Ssequence
                                                      (Scall (Some _t'17)
                                                        (Evar _cabi_check_fail 
                                                        (Tfunction
                                                          ((tptr tint) ::
                                                           tint :: nil) tint
                                                          cc_default))
                                                        ((Etempvar _out_err_code (tptr tint)) ::
                                                         (Econst_int (Int.repr 11) tint) ::
                                                         nil))
                                                      (Sreturn (Some (Etempvar _t'17 tint))))
                                                    Sskip)))
                                              (Sset _j
                                                (Ebinop Oadd
                                                  (Etempvar _j tint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tint))))
                                          Sskip)))
                                    Sskip))
                                (Sset _i
                                  (Ebinop Oadd (Etempvar _i tint)
                                    (Econst_int (Int.repr 1) tint) tint))))))))
                    Sskip)
                  (Ssequence
                    (Ssequence
                      (Ssequence
                        (Sset _t'79
                          (Efield
                            (Ederef
                              (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                              (Tstruct _KeelModule noattr)) _fn_count tint))
                        (Sifthenelse (Ebinop Olt (Etempvar _t'79 tint)
                                       (Econst_int (Int.repr 0) tint) tint)
                          (Sset _t'19 (Econst_int (Int.repr 1) tint))
                          (Ssequence
                            (Sset _t'80
                              (Efield
                                (Ederef
                                  (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                  (Tstruct _KeelModule noattr)) _fn_count
                                tint))
                            (Sset _t'19
                              (Ecast
                                (Ebinop Ogt (Etempvar _t'80 tint)
                                  (Ebinop Omul
                                    (Econst_int (Int.repr 1024) tint)
                                    (Econst_int (Int.repr 1024) tint) tint)
                                  tint) tbool)))))
                      (Sifthenelse (Etempvar _t'19 tint)
                        (Ssequence
                          (Scall (Some _t'18)
                            (Evar _cabi_check_fail (Tfunction
                                                     ((tptr tint) :: tint ::
                                                      nil) tint cc_default))
                            ((Etempvar _out_err_code (tptr tint)) ::
                             (Econst_int (Int.repr 12) tint) :: nil))
                          (Sreturn (Some (Etempvar _t'18 tint))))
                        Sskip))
                    (Ssequence
                      (Ssequence
                        (Ssequence
                          (Sset _t'77
                            (Efield
                              (Ederef
                                (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                (Tstruct _KeelModule noattr)) _fn_count tint))
                          (Sifthenelse (Ebinop Ogt (Etempvar _t'77 tint)
                                         (Econst_int (Int.repr 0) tint) tint)
                            (Ssequence
                              (Sset _t'78
                                (Efield
                                  (Ederef
                                    (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                    (Tstruct _KeelModule noattr)) _fns
                                  (tptr (Tstruct _KeelFnDesc noattr))))
                              (Sset _t'21
                                (Ecast
                                  (Ebinop Oeq
                                    (Etempvar _t'78 (tptr (Tstruct _KeelFnDesc noattr)))
                                    (Ecast (Econst_int (Int.repr 0) tint)
                                      (tptr tvoid)) tint) tbool)))
                            (Sset _t'21 (Econst_int (Int.repr 0) tint))))
                        (Sifthenelse (Etempvar _t'21 tint)
                          (Ssequence
                            (Scall (Some _t'20)
                              (Evar _cabi_check_fail (Tfunction
                                                       ((tptr tint) ::
                                                        tint :: nil) tint
                                                       cc_default))
                              ((Etempvar _out_err_code (tptr tint)) ::
                               (Econst_int (Int.repr 13) tint) :: nil))
                            (Sreturn (Some (Etempvar _t'20 tint))))
                          Sskip))
                      (Ssequence
                        (Ssequence
                          (Sset _t'76
                            (Efield
                              (Ederef
                                (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                (Tstruct _KeelModule noattr)) _fn_count tint))
                          (Sifthenelse (Ebinop Ogt
                                         (Ecast (Etempvar _t'76 tint) tulong)
                                         (Ebinop Odiv
                                           (Econst_long (Int64.repr (-1)) tulong)
                                           (Esizeof (Tstruct _KeelFnDesc noattr) tulong)
                                           tulong) tint)
                            (Ssequence
                              (Scall (Some _t'22)
                                (Evar _cabi_check_fail (Tfunction
                                                         ((tptr tint) ::
                                                          tint :: nil) tint
                                                         cc_default))
                                ((Etempvar _out_err_code (tptr tint)) ::
                                 (Econst_int (Int.repr 14) tint) :: nil))
                              (Sreturn (Some (Etempvar _t'22 tint))))
                            Sskip))
                        (Ssequence
                          (Sset _i (Econst_int (Int.repr 0) tint))
                          (Ssequence
                            (Sloop
                              (Ssequence
                                (Ssequence
                                  (Sset _t'75
                                    (Efield
                                      (Ederef
                                        (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                        (Tstruct _KeelModule noattr))
                                      _fn_count tint))
                                  (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                                 (Etempvar _t'75 tint) tint)
                                    Sskip
                                    Sbreak))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'74
                                      (Efield
                                        (Ederef
                                          (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                          (Tstruct _KeelModule noattr)) _fns
                                        (tptr (Tstruct _KeelFnDesc noattr))))
                                    (Sset _fd
                                      (Ebinop Oadd
                                        (Etempvar _t'74 (tptr (Tstruct _KeelFnDesc noattr)))
                                        (Etempvar _i tint)
                                        (tptr (Tstruct _KeelFnDesc noattr)))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'72
                                          (Efield
                                            (Ederef
                                              (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                              (Tstruct _KeelFnDesc noattr))
                                            _name (tptr tschar)))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _t'72 (tptr tschar))
                                                       (Ecast
                                                         (Econst_int (Int.repr 0) tint)
                                                         (tptr tvoid)) tint)
                                          (Sset _t'24
                                            (Econst_int (Int.repr 1) tint))
                                          (Ssequence
                                            (Sset _t'73
                                              (Efield
                                                (Ederef
                                                  (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                  (Tstruct _KeelFnDesc noattr))
                                                _step
                                                (tptr (Tfunction
                                                        ((tptr (Tstruct _KeelRt noattr)) ::
                                                         (tptr (Tstruct _KeelFrame noattr)) ::
                                                         nil) tint
                                                        cc_default))))
                                            (Sset _t'24
                                              (Ecast
                                                (Ebinop Oeq
                                                  (Etempvar _t'73 (tptr 
                                                  (Tfunction
                                                    ((tptr (Tstruct _KeelRt noattr)) ::
                                                     (tptr (Tstruct _KeelFrame noattr)) ::
                                                     nil) tint cc_default)))
                                                  (Ecast
                                                    (Econst_int (Int.repr 0) tint)
                                                    (tptr tvoid)) tint)
                                                tbool)))))
                                      (Sifthenelse (Etempvar _t'24 tint)
                                        (Ssequence
                                          (Scall (Some _t'23)
                                            (Evar _cabi_check_fail (Tfunction
                                                                    ((tptr tint) ::
                                                                    tint ::
                                                                    nil) tint
                                                                    cc_default))
                                            ((Etempvar _out_err_code (tptr tint)) ::
                                             (Econst_int (Int.repr 15) tint) ::
                                             nil))
                                          (Sreturn (Some (Etempvar _t'23 tint))))
                                        Sskip))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'70
                                              (Efield
                                                (Ederef
                                                  (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                  (Tstruct _KeelFnDesc noattr))
                                                _slot_count tint))
                                            (Sifthenelse (Ebinop Olt
                                                           (Etempvar _t'70 tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              (Sset _t'26
                                                (Econst_int (Int.repr 1) tint))
                                              (Ssequence
                                                (Sset _t'71
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                      (Tstruct _KeelFnDesc noattr))
                                                    _slot_count tint))
                                                (Sset _t'26
                                                  (Ecast
                                                    (Ebinop Ogt
                                                      (Etempvar _t'71 tint)
                                                      (Ebinop Omul
                                                        (Econst_int (Int.repr 1024) tint)
                                                        (Econst_int (Int.repr 1024) tint)
                                                        tint) tint) tbool)))))
                                          (Sifthenelse (Etempvar _t'26 tint)
                                            (Sset _t'27
                                              (Econst_int (Int.repr 1) tint))
                                            (Ssequence
                                              (Sset _t'69
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                    (Tstruct _KeelFnDesc noattr))
                                                  _slot_count tint))
                                              (Sset _t'27
                                                (Ecast
                                                  (Ebinop Ogt
                                                    (Ecast
                                                      (Etempvar _t'69 tint)
                                                      tulong)
                                                    (Ebinop Odiv
                                                      (Econst_long (Int64.repr (-1)) tulong)
                                                      (Esizeof (Tstruct _KeelVal noattr) tulong)
                                                      tulong) tint) tbool)))))
                                        (Sifthenelse (Etempvar _t'27 tint)
                                          (Ssequence
                                            (Scall (Some _t'25)
                                              (Evar _cabi_check_fail 
                                              (Tfunction
                                                ((tptr tint) :: tint :: nil)
                                                tint cc_default))
                                              ((Etempvar _out_err_code (tptr tint)) ::
                                               (Econst_int (Int.repr 16) tint) ::
                                               nil))
                                            (Sreturn (Some (Etempvar _t'25 tint))))
                                          Sskip))
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'66
                                              (Efield
                                                (Ederef
                                                  (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                  (Tstruct _KeelFnDesc noattr))
                                                _param_count tint))
                                            (Sifthenelse (Ebinop Olt
                                                           (Etempvar _t'66 tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              (Sset _t'29
                                                (Econst_int (Int.repr 1) tint))
                                              (Ssequence
                                                (Sset _t'67
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                      (Tstruct _KeelFnDesc noattr))
                                                    _param_count tint))
                                                (Ssequence
                                                  (Sset _t'68
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                        (Tstruct _KeelFnDesc noattr))
                                                      _slot_count tint))
                                                  (Sset _t'29
                                                    (Ecast
                                                      (Ebinop Ogt
                                                        (Etempvar _t'67 tint)
                                                        (Etempvar _t'68 tint)
                                                        tint) tbool))))))
                                          (Sifthenelse (Etempvar _t'29 tint)
                                            (Ssequence
                                              (Scall (Some _t'28)
                                                (Evar _cabi_check_fail 
                                                (Tfunction
                                                  ((tptr tint) :: tint ::
                                                   nil) tint cc_default))
                                                ((Etempvar _out_err_code (tptr tint)) ::
                                                 (Econst_int (Int.repr 17) tint) ::
                                                 nil))
                                              (Sreturn (Some (Etempvar _t'28 tint))))
                                            Sskip))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'65
                                              (Efield
                                                (Ederef
                                                  (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                  (Tstruct _KeelFnDesc noattr))
                                                _entry_pc tint))
                                            (Sifthenelse (Ebinop Olt
                                                           (Etempvar _t'65 tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              (Ssequence
                                                (Scall (Some _t'30)
                                                  (Evar _cabi_check_fail 
                                                  (Tfunction
                                                    ((tptr tint) :: tint ::
                                                     nil) tint cc_default))
                                                  ((Etempvar _out_err_code (tptr tint)) ::
                                                   (Econst_int (Int.repr 18) tint) ::
                                                   nil))
                                                (Sreturn (Some (Etempvar _t'30 tint))))
                                              Sskip))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'57
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                    (Tstruct _KeelFnDesc noattr))
                                                  _param_count tint))
                                              (Sifthenelse (Ebinop Ogt
                                                             (Etempvar _t'57 tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'64
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                          (Tstruct _KeelFnDesc noattr))
                                                        _param_slots
                                                        (tptr tint)))
                                                    (Sifthenelse (Ebinop Oeq
                                                                   (Etempvar _t'64 (tptr tint))
                                                                   (Ecast
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    (tptr tvoid))
                                                                   tint)
                                                      (Ssequence
                                                        (Scall (Some _t'31)
                                                          (Evar _cabi_check_fail 
                                                          (Tfunction
                                                            ((tptr tint) ::
                                                             tint :: nil)
                                                            tint cc_default))
                                                          ((Etempvar _out_err_code (tptr tint)) ::
                                                           (Econst_int (Int.repr 19) tint) ::
                                                           nil))
                                                        (Sreturn (Some (Etempvar _t'31 tint))))
                                                      Sskip))
                                                  (Ssequence
                                                    (Sset _j__1
                                                      (Econst_int (Int.repr 0) tint))
                                                    (Sloop
                                                      (Ssequence
                                                        (Ssequence
                                                          (Sset _t'63
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                                (Tstruct _KeelFnDesc noattr))
                                                              _param_count
                                                              tint))
                                                          (Sifthenelse 
                                                            (Ebinop Olt
                                                              (Etempvar _j__1 tint)
                                                              (Etempvar _t'63 tint)
                                                              tint)
                                                            Sskip
                                                            Sbreak))
                                                        (Ssequence
                                                          (Ssequence
                                                            (Ssequence
                                                              (Sset _t'58
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                                    (Tstruct _KeelFnDesc noattr))
                                                                  _param_slots
                                                                  (tptr tint)))
                                                              (Ssequence
                                                                (Sset _t'59
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'58 (tptr tint))
                                                                    (Etempvar _j__1 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                (Sifthenelse 
                                                                  (Ebinop Olt
                                                                    (Etempvar _t'59 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                                  (Sset _t'33
                                                                    (Econst_int (Int.repr 1) tint))
                                                                  (Ssequence
                                                                    (Sset _t'60
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                                    (Tstruct _KeelFnDesc noattr))
                                                                    _param_slots
                                                                    (tptr tint)))
                                                                    (Ssequence
                                                                    (Sset _t'61
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _t'60 (tptr tint))
                                                                    (Etempvar _j__1 tint)
                                                                    (tptr tint))
                                                                    tint))
                                                                    (Ssequence
                                                                    (Sset _t'62
                                                                    (Efield
                                                                    (Ederef
                                                                    (Etempvar _fd (tptr (Tstruct _KeelFnDesc noattr)))
                                                                    (Tstruct _KeelFnDesc noattr))
                                                                    _slot_count
                                                                    tint))
                                                                    (Sset _t'33
                                                                    (Ecast
                                                                    (Ebinop Oge
                                                                    (Etempvar _t'61 tint)
                                                                    (Etempvar _t'62 tint)
                                                                    tint)
                                                                    tbool))))))))
                                                            (Sifthenelse (Etempvar _t'33 tint)
                                                              (Ssequence
                                                                (Scall (Some _t'32)
                                                                  (Evar _cabi_check_fail 
                                                                  (Tfunction
                                                                    ((tptr tint) ::
                                                                    tint ::
                                                                    nil) tint
                                                                    cc_default))
                                                                  ((Etempvar _out_err_code (tptr tint)) ::
                                                                   (Econst_int (Int.repr 20) tint) ::
                                                                   nil))
                                                                (Sreturn (Some (Etempvar _t'32 tint))))
                                                              Sskip))
                                                          (Sset _j__1
                                                            (Ebinop Oadd
                                                              (Etempvar _j__1 tint)
                                                              (Econst_int (Int.repr 1) tint)
                                                              tint))))
                                                      Sskip)))
                                                Sskip))
                                            (Sset _i
                                              (Ebinop Oadd (Etempvar _i tint)
                                                (Econst_int (Int.repr 1) tint)
                                                tint)))))))))
                              Sskip)
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'55
                                      (Efield
                                        (Ederef
                                          (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                          (Tstruct _KeelModule noattr))
                                        _const_count tint))
                                    (Sifthenelse (Ebinop Olt
                                                   (Etempvar _t'55 tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Sset _t'35
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Sset _t'56
                                          (Efield
                                            (Ederef
                                              (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                              (Tstruct _KeelModule noattr))
                                            _const_count tint))
                                        (Sset _t'35
                                          (Ecast
                                            (Ebinop Ogt (Etempvar _t'56 tint)
                                              (Ebinop Omul
                                                (Econst_int (Int.repr 1024) tint)
                                                (Econst_int (Int.repr 1024) tint)
                                                tint) tint) tbool)))))
                                  (Sifthenelse (Etempvar _t'35 tint)
                                    (Sset _t'36
                                      (Econst_int (Int.repr 1) tint))
                                    (Ssequence
                                      (Sset _t'54
                                        (Efield
                                          (Ederef
                                            (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                            (Tstruct _KeelModule noattr))
                                          _const_count tint))
                                      (Sset _t'36
                                        (Ecast
                                          (Ebinop Ogt
                                            (Ecast (Etempvar _t'54 tint)
                                              tulong)
                                            (Ebinop Odiv
                                              (Econst_long (Int64.repr (-1)) tulong)
                                              (Esizeof (Tstruct _KeelVal noattr) tulong)
                                              tulong) tint) tbool)))))
                                (Sifthenelse (Etempvar _t'36 tint)
                                  (Ssequence
                                    (Scall (Some _t'34)
                                      (Evar _cabi_check_fail (Tfunction
                                                               ((tptr tint) ::
                                                                tint :: nil)
                                                               tint
                                                               cc_default))
                                      ((Etempvar _out_err_code (tptr tint)) ::
                                       (Econst_int (Int.repr 21) tint) ::
                                       nil))
                                    (Sreturn (Some (Etempvar _t'34 tint))))
                                  Sskip))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'52
                                      (Efield
                                        (Ederef
                                          (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                          (Tstruct _KeelModule noattr))
                                        _const_count tint))
                                    (Sifthenelse (Ebinop Ogt
                                                   (Etempvar _t'52 tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Sset _t'53
                                          (Efield
                                            (Ederef
                                              (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                              (Tstruct _KeelModule noattr))
                                            _consts
                                            (tptr (Tstruct _KeelConstInit noattr))))
                                        (Sset _t'38
                                          (Ecast
                                            (Ebinop Oeq
                                              (Etempvar _t'53 (tptr (Tstruct _KeelConstInit noattr)))
                                              (Ecast
                                                (Econst_int (Int.repr 0) tint)
                                                (tptr tvoid)) tint) tbool)))
                                      (Sset _t'38
                                        (Econst_int (Int.repr 0) tint))))
                                  (Sifthenelse (Etempvar _t'38 tint)
                                    (Ssequence
                                      (Scall (Some _t'37)
                                        (Evar _cabi_check_fail (Tfunction
                                                                 ((tptr tint) ::
                                                                  tint ::
                                                                  nil) tint
                                                                 cc_default))
                                        ((Etempvar _out_err_code (tptr tint)) ::
                                         (Econst_int (Int.repr 22) tint) ::
                                         nil))
                                      (Sreturn (Some (Etempvar _t'37 tint))))
                                    Sskip))
                                (Ssequence
                                  (Sset _i (Econst_int (Int.repr 0) tint))
                                  (Ssequence
                                    (Sloop
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'51
                                            (Efield
                                              (Ederef
                                                (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                                (Tstruct _KeelModule noattr))
                                              _const_count tint))
                                          (Sifthenelse (Ebinop Olt
                                                         (Etempvar _i tint)
                                                         (Etempvar _t'51 tint)
                                                         tint)
                                            Sskip
                                            Sbreak))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'50
                                              (Efield
                                                (Ederef
                                                  (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                                  (Tstruct _KeelModule noattr))
                                                _consts
                                                (tptr (Tstruct _KeelConstInit noattr))))
                                            (Sset _ci
                                              (Ebinop Oadd
                                                (Etempvar _t'50 (tptr (Tstruct _KeelConstInit noattr)))
                                                (Etempvar _i tint)
                                                (tptr (Tstruct _KeelConstInit noattr)))))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'49
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _ci (tptr (Tstruct _KeelConstInit noattr)))
                                                    (Tstruct _KeelConstInit noattr))
                                                  _name (tptr tschar)))
                                              (Sifthenelse (Ebinop Oeq
                                                             (Etempvar _t'49 (tptr tschar))
                                                             (Ecast
                                                               (Econst_int (Int.repr 0) tint)
                                                               (tptr tvoid))
                                                             tint)
                                                (Ssequence
                                                  (Scall (Some _t'39)
                                                    (Evar _cabi_check_fail 
                                                    (Tfunction
                                                      ((tptr tint) :: tint ::
                                                       nil) tint cc_default))
                                                    ((Etempvar _out_err_code (tptr tint)) ::
                                                     (Econst_int (Int.repr 23) tint) ::
                                                     nil))
                                                  (Sreturn (Some (Etempvar _t'39 tint))))
                                                Sskip))
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'46
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _ci (tptr (Tstruct _KeelConstInit noattr)))
                                                        (Tstruct _KeelConstInit noattr))
                                                      _fn_id tint))
                                                  (Sifthenelse (Ebinop Olt
                                                                 (Etempvar _t'46 tint)
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 tint)
                                                    (Sset _t'41
                                                      (Econst_int (Int.repr 1) tint))
                                                    (Ssequence
                                                      (Sset _t'47
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _ci (tptr (Tstruct _KeelConstInit noattr)))
                                                            (Tstruct _KeelConstInit noattr))
                                                          _fn_id tint))
                                                      (Ssequence
                                                        (Sset _t'48
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                                              (Tstruct _KeelModule noattr))
                                                            _fn_count tint))
                                                        (Sset _t'41
                                                          (Ecast
                                                            (Ebinop Oge
                                                              (Etempvar _t'47 tint)
                                                              (Etempvar _t'48 tint)
                                                              tint) tbool))))))
                                                (Sifthenelse (Etempvar _t'41 tint)
                                                  (Ssequence
                                                    (Scall (Some _t'40)
                                                      (Evar _cabi_check_fail 
                                                      (Tfunction
                                                        ((tptr tint) ::
                                                         tint :: nil) tint
                                                        cc_default))
                                                      ((Etempvar _out_err_code (tptr tint)) ::
                                                       (Econst_int (Int.repr 24) tint) ::
                                                       nil))
                                                    (Sreturn (Some (Etempvar _t'40 tint))))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'43
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _mod (tptr (Tstruct _KeelModule noattr)))
                                                        (Tstruct _KeelModule noattr))
                                                      _fns
                                                      (tptr (Tstruct _KeelFnDesc noattr))))
                                                  (Ssequence
                                                    (Sset _t'44
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _ci (tptr (Tstruct _KeelConstInit noattr)))
                                                          (Tstruct _KeelConstInit noattr))
                                                        _fn_id tint))
                                                    (Ssequence
                                                      (Sset _t'45
                                                        (Efield
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Etempvar _t'43 (tptr (Tstruct _KeelFnDesc noattr)))
                                                              (Etempvar _t'44 tint)
                                                              (tptr (Tstruct _KeelFnDesc noattr)))
                                                            (Tstruct _KeelFnDesc noattr))
                                                          _param_count tint))
                                                      (Sifthenelse (Ebinop One
                                                                    (Etempvar _t'45 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                        (Ssequence
                                                          (Scall (Some _t'42)
                                                            (Evar _cabi_check_fail 
                                                            (Tfunction
                                                              ((tptr tint) ::
                                                               tint :: nil)
                                                              tint
                                                              cc_default))
                                                            ((Etempvar _out_err_code (tptr tint)) ::
                                                             (Econst_int (Int.repr 25) tint) ::
                                                             nil))
                                                          (Sreturn (Some (Etempvar _t'42 tint))))
                                                        Sskip))))
                                                (Sset _i
                                                  (Ebinop Oadd
                                                    (Etempvar _i tint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tint)))))))
                                      Sskip)
                                    (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))))))))))))))))
|}.

Definition composites : list composite_definition :=
(Composite _KeelVal Struct
   (Member_plain _tag tlong :: Member_plain _payload tlong :: nil)
   noattr ::
 Composite _KeelSpan Struct
   (Member_plain _source (tptr tschar) :: Member_plain _start tint ::
    Member_plain _stop tint :: Member_plain _line tint ::
    Member_plain _col tint :: nil)
   noattr ::
 Composite _KeelSchema Struct
   (Member_plain _name (tptr tschar) :: Member_plain _kind tint ::
    Member_plain _field_count tint ::
    Member_plain _fields (tptr (tptr tschar)) :: nil)
   noattr ::
 Composite _KeelConstInit Struct
   (Member_plain _name (tptr tschar) :: Member_plain _fn_id tint :: nil)
   noattr ::
 Composite _KeelFnDesc Struct
   (Member_plain _name (tptr tschar) ::
    Member_plain _step
      (tptr (Tfunction
              ((tptr (Tstruct _KeelRt noattr)) ::
               (tptr (Tstruct _KeelFrame noattr)) :: nil) tint cc_default)) ::
    Member_plain _param_count tint ::
    Member_plain _param_slots (tptr tint) :: Member_plain _slot_count tint ::
    Member_plain _entry_pc tint :: nil)
   noattr ::
 Composite _KeelModule Struct
   (Member_plain _abi_version tint :: Member_plain _span_count tint ::
    Member_plain _spans (tptr (Tstruct _KeelSpan noattr)) ::
    Member_plain _schema_count tint ::
    Member_plain _schemas (tptr (Tstruct _KeelSchema noattr)) ::
    Member_plain _const_count tint ::
    Member_plain _consts (tptr (Tstruct _KeelConstInit noattr)) ::
    Member_plain _fn_count tint ::
    Member_plain _fns (tptr (Tstruct _KeelFnDesc noattr)) :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_keel_cabi_check_rune, Gfun(Internal f_keel_cabi_check_rune)) ::
 (_keel_cabi_check_flex_align8, Gfun(Internal f_keel_cabi_check_flex_align8)) ::
 (_keel_cabi_check_utf8, Gfun(Internal f_keel_cabi_check_utf8)) ::
 (_cabi_check_fail, Gfun(Internal f_cabi_check_fail)) ::
 (_keel_cabi_check_module, Gfun(Internal f_keel_cabi_check_module)) :: nil).

Definition public_idents : list ident :=
(_keel_cabi_check_module :: _keel_cabi_check_utf8 ::
 _keel_cabi_check_flex_align8 :: _keel_cabi_check_rune :: ___builtin_debug ::
 ___builtin_write32_reversed :: ___builtin_write16_reversed ::
 ___builtin_read32_reversed :: ___builtin_read16_reversed ::
 ___builtin_fnmsub :: ___builtin_fnmadd :: ___builtin_fmsub ::
 ___builtin_fmadd :: ___builtin_fmin :: ___builtin_fmax ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___builtin_ais_annot :: ___compcert_i64_umulh :: ___compcert_i64_smulh ::
 ___compcert_i64_sar :: ___compcert_i64_shr :: ___compcert_i64_shl ::
 ___compcert_i64_umod :: ___compcert_i64_smod :: ___compcert_i64_udiv ::
 ___compcert_i64_sdiv :: ___compcert_i64_utof :: ___compcert_i64_stof ::
 ___compcert_i64_utod :: ___compcert_i64_stod :: ___compcert_i64_dtou ::
 ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


