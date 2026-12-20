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
  Definition source_file := "runtime/native/keel_gc_core.c".
  Definition normalized := true.
End Info.

Definition _KeelGcCoreArena : ident := $"KeelGcCoreArena".
Definition _KeelGcCoreFatHandle : ident := $"KeelGcCoreFatHandle".
Definition _KeelGcCoreHdr : ident := $"KeelGcCoreHdr".
Definition _KeelGcCoreOldList : ident := $"KeelGcCoreOldList".
Definition _KeelGcCoreRemset : ident := $"KeelGcCoreRemset".
Definition _KeelGcCoreWorklist : ident := $"KeelGcCoreWorklist".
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
Definition _aligned_size : ident := $"aligned_size".
Definition _arena : ident := $"arena".
Definition _base : ident := $"base".
Definition _base_obj : ident := $"base_obj".
Definition _bytes : ident := $"bytes".
Definition _cap : ident := $"cap".
Definition _child : ident := $"child".
Definition _count : ident := $"count".
Definition _cur : ident := $"cur".
Definition _cursor : ident := $"cursor".
Definition _dst_copy : ident := $"dst_copy".
Definition _entries : ident := $"entries".
Definition _flags : ident := $"flags".
Definition _free_idx : ident := $"free_idx".
Definition _from : ident := $"from".
Definition _gc_next : ident := $"gc_next".
Definition _handle : ident := $"handle".
Definition _head : ident := $"head".
Definition _i : ident := $"i".
Definition _items : ident := $"items".
Definition _keel_gc_core_checked_align8 : ident := $"keel_gc_core_checked_align8".
Definition _keel_gc_core_cheney_next : ident := $"keel_gc_core_cheney_next".
Definition _keel_gc_core_forward_slot : ident := $"keel_gc_core_forward_slot".
Definition _keel_gc_core_mark_slot : ident := $"keel_gc_core_mark_slot".
Definition _keel_gc_core_nursery_alloc : ident := $"keel_gc_core_nursery_alloc".
Definition _keel_gc_core_poison_nursery : ident := $"keel_gc_core_poison_nursery".
Definition _keel_gc_core_rewrite_fat_handle : ident := $"keel_gc_core_rewrite_fat_handle".
Definition _keel_gc_core_sweep_step : ident := $"keel_gc_core_sweep_step".
Definition _keel_gc_core_write_barrier : ident := $"keel_gc_core_write_barrier".
Definition _kind : ident := $"kind".
Definition _len : ident := $"len".
Definition _main : ident := $"main".
Definition _memcpy : ident := $"memcpy".
Definition _obj : ident := $"obj".
Definition _obj_size : ident := $"obj_size".
Definition _offset : ident := $"offset".
Definition _old_list : ident := $"old_list".
Definition _out : ident := $"out".
Definition _out_advance : ident := $"out_advance".
Definition _owner : ident := $"owner".
Definition _poison_byte : ident := $"poison_byte".
Definition _remset : ident := $"remset".
Definition _reserved : ident := $"reserved".
Definition _reserved2 : ident := $"reserved2".
Definition _scan : ident := $"scan".
Definition _size : ident := $"size".
Definition _slot : ident := $"slot".
Definition _src : ident := $"src".
Definition _to : ident := $"to".
Definition _used : ident := $"used".
Definition _wl : ident := $"wl".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition f_keel_gc_core_checked_align8 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_size, tulong) :: (_out, (tptr tulong)) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Olt (Etempvar _size tulong)
                 (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong) tint)
    (Sset _size (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong))
    Sskip)
  (Ssequence
    (Sifthenelse (Ebinop Ogt (Etempvar _size tulong)
                   (Ebinop Osub (Econst_long (Int64.repr (-1)) tulong)
                     (Econst_int (Int.repr 7) tuint) tulong) tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip)
    (Ssequence
      (Sassign (Ederef (Etempvar _out (tptr tulong)) tulong)
        (Ebinop Oand
          (Ebinop Oadd (Etempvar _size tulong)
            (Econst_int (Int.repr 7) tuint) tulong)
          (Eunop Onotint (Ecast (Econst_int (Int.repr 7) tuint) tulong)
            tulong) tulong))
      (Sreturn (Some (Econst_int (Int.repr 1) tint))))))
|}.

Definition f_keel_gc_core_nursery_alloc := {|
  fn_return := (tptr (Tstruct _KeelGcCoreHdr noattr));
  fn_callconv := cc_default;
  fn_params := ((_arena, (tptr (Tstruct _KeelGcCoreArena noattr))) ::
                (_kind, tuchar) :: (_aligned_size, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_bytes, (tptr tuchar)) :: (_i, tulong) ::
               (_obj, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'10, tulong) :: (_t'9, tulong) :: (_t'8, tulong) ::
               (_t'7, tulong) :: (_t'6, tulong) :: (_t'5, (tptr tuchar)) ::
               (_t'4, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Ssequence
        (Sifthenelse (Ebinop Olt (Etempvar _aligned_size tulong)
                       (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong) tint)
          (Sset _t'1 (Econst_int (Int.repr 1) tint))
          (Sset _t'1
            (Ecast
              (Ebinop One
                (Ebinop Oand (Etempvar _aligned_size tulong)
                  (Econst_int (Int.repr 7) tuint) tulong)
                (Econst_int (Int.repr 0) tint) tint) tbool)))
        (Sifthenelse (Etempvar _t'1 tint)
          (Sset _t'2 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Sset _t'9
              (Efield
                (Ederef
                  (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                  (Tstruct _KeelGcCoreArena noattr)) _used tulong))
            (Ssequence
              (Sset _t'10
                (Efield
                  (Ederef
                    (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                    (Tstruct _KeelGcCoreArena noattr)) _cap tulong))
              (Sset _t'2
                (Ecast
                  (Ebinop Ogt (Etempvar _t'9 tulong) (Etempvar _t'10 tulong)
                    tint) tbool))))))
      (Sifthenelse (Etempvar _t'2 tint)
        (Sset _t'3 (Econst_int (Int.repr 1) tint))
        (Ssequence
          (Sset _t'7
            (Efield
              (Ederef
                (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                (Tstruct _KeelGcCoreArena noattr)) _cap tulong))
          (Ssequence
            (Sset _t'8
              (Efield
                (Ederef
                  (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                  (Tstruct _KeelGcCoreArena noattr)) _used tulong))
            (Sset _t'3
              (Ecast
                (Ebinop Ogt (Etempvar _aligned_size tulong)
                  (Ebinop Osub (Etempvar _t'7 tulong) (Etempvar _t'8 tulong)
                    tulong) tint) tbool))))))
    (Sifthenelse (Etempvar _t'3 tint)
      (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'5
        (Efield
          (Ederef (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
            (Tstruct _KeelGcCoreArena noattr)) _base (tptr tuchar)))
      (Ssequence
        (Sset _t'6
          (Efield
            (Ederef
              (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
              (Tstruct _KeelGcCoreArena noattr)) _used tulong))
        (Sset _bytes
          (Ebinop Oadd (Etempvar _t'5 (tptr tuchar)) (Etempvar _t'6 tulong)
            (tptr tuchar)))))
    (Ssequence
      (Ssequence
        (Sset _i (Ecast (Econst_int (Int.repr 0) tint) tulong))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _i tulong)
                           (Etempvar _aligned_size tulong) tint)
              Sskip
              Sbreak)
            (Sassign
              (Ederef
                (Ebinop Oadd (Etempvar _bytes (tptr tuchar))
                  (Etempvar _i tulong) (tptr tuchar)) tuchar)
              (Econst_int (Int.repr 0) tint)))
          (Sset _i
            (Ebinop Oadd (Etempvar _i tulong) (Econst_int (Int.repr 1) tint)
              tulong))))
      (Ssequence
        (Sset _obj
          (Ecast (Etempvar _bytes (tptr tuchar))
            (tptr (Tstruct _KeelGcCoreHdr noattr))))
        (Ssequence
          (Sassign
            (Efield
              (Ederef (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Tstruct _KeelGcCoreHdr noattr)) _kind tuchar)
            (Etempvar _kind tuchar))
          (Ssequence
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar)
              (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
                    (Tstruct _KeelGcCoreHdr noattr)) _obj_size tulong)
                (Etempvar _aligned_size tulong))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _gc_next
                    (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                (Ssequence
                  (Ssequence
                    (Sset _t'4
                      (Efield
                        (Ederef
                          (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                          (Tstruct _KeelGcCoreArena noattr)) _used tulong))
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                          (Tstruct _KeelGcCoreArena noattr)) _used tulong)
                      (Ebinop Oadd (Etempvar _t'4 tulong)
                        (Etempvar _aligned_size tulong) tulong)))
                  (Sreturn (Some (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr))))))))))))))
|}.

Definition f_keel_gc_core_write_barrier := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_remset, (tptr (Tstruct _KeelGcCoreRemset noattr))) ::
                (_owner, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
                (_child, (tptr (Tstruct _KeelGcCoreHdr noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'5, tulong) :: (_t'4, tint) :: (_t'3, tint) ::
               (_t'2, tint) :: (_t'1, tint) :: (_t'12, tuchar) ::
               (_t'11, tuchar) :: (_t'10, tuchar) :: (_t'9, tulong) ::
               (_t'8, tulong) :: (_t'7, tuchar) ::
               (_t'6, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq
                         (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'1 (Econst_int (Int.repr 1) tint))
            (Sset _t'1
              (Ecast
                (Ebinop Oeq
                  (Etempvar _child (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                tbool)))
          (Sifthenelse (Etempvar _t'1 tint)
            (Sset _t'2 (Econst_int (Int.repr 1) tint))
            (Ssequence
              (Sset _t'12
                (Efield
                  (Ederef
                    (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr)))
                    (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
              (Sset _t'2
                (Ecast
                  (Eunop Onotbool
                    (Ebinop Oand (Etempvar _t'12 tuchar)
                      (Econst_int (Int.repr 1) tint) tint) tint) tbool)))))
        (Sifthenelse (Etempvar _t'2 tint)
          (Sset _t'3 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Sset _t'11
              (Efield
                (Ederef
                  (Etempvar _child (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
            (Sset _t'3
              (Ecast
                (Ebinop Oand (Etempvar _t'11 tuchar)
                  (Econst_int (Int.repr 1) tint) tint) tbool)))))
      (Sifthenelse (Etempvar _t'3 tint)
        (Sset _t'4 (Econst_int (Int.repr 1) tint))
        (Ssequence
          (Sset _t'10
            (Efield
              (Ederef
                (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
          (Sset _t'4
            (Ecast
              (Ebinop Oand (Etempvar _t'10 tuchar)
                (Econst_int (Int.repr 4) tint) tint) tbool)))))
    (Sifthenelse (Etempvar _t'4 tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'8
        (Efield
          (Ederef
            (Etempvar _remset (tptr (Tstruct _KeelGcCoreRemset noattr)))
            (Tstruct _KeelGcCoreRemset noattr)) _count tulong))
      (Ssequence
        (Sset _t'9
          (Efield
            (Ederef
              (Etempvar _remset (tptr (Tstruct _KeelGcCoreRemset noattr)))
              (Tstruct _KeelGcCoreRemset noattr)) _cap tulong))
        (Sifthenelse (Ebinop Oge (Etempvar _t'8 tulong)
                       (Etempvar _t'9 tulong) tint)
          (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))
          Sskip)))
    (Ssequence
      (Ssequence
        (Sset _t'7
          (Efield
            (Ederef (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
        (Sassign
          (Efield
            (Ederef (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar)
          (Ebinop Oor (Etempvar _t'7 tuchar) (Econst_int (Int.repr 4) tint)
            tint)))
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'5
              (Efield
                (Ederef
                  (Etempvar _remset (tptr (Tstruct _KeelGcCoreRemset noattr)))
                  (Tstruct _KeelGcCoreRemset noattr)) _count tulong))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _remset (tptr (Tstruct _KeelGcCoreRemset noattr)))
                  (Tstruct _KeelGcCoreRemset noattr)) _count tulong)
              (Ebinop Oadd (Etempvar _t'5 tulong)
                (Econst_int (Int.repr 1) tint) tulong)))
          (Ssequence
            (Sset _t'6
              (Efield
                (Ederef
                  (Etempvar _remset (tptr (Tstruct _KeelGcCoreRemset noattr)))
                  (Tstruct _KeelGcCoreRemset noattr)) _entries
                (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))))
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Etempvar _t'6 (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                  (Etempvar _t'5 tulong)
                  (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Etempvar _owner (tptr (Tstruct _KeelGcCoreHdr noattr))))))
        (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))
|}.

Definition f_keel_gc_core_forward_slot := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_slot, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) ::
                (_dst_copy, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
                (_old_list, (tptr (Tstruct _KeelGcCoreOldList noattr))) ::
                (_wl, (tptr (Tstruct _KeelGcCoreWorklist noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_src, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_size, tulong) :: (_from, (tptr tuchar)) ::
               (_to, (tptr tuchar)) :: (_t'3, tulong) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'16, tuchar) ::
               (_t'15, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'14, tuchar) :: (_t'13, tulong) :: (_t'12, tulong) ::
               (_t'11, tuchar) :: (_t'10, tushort) :: (_t'9, tuint) ::
               (_t'8, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'7, tulong) :: (_t'6, tulong) :: (_t'5, tuchar) ::
               (_t'4, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Sset _src
    (Ederef (Etempvar _slot (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
      (tptr (Tstruct _KeelGcCoreHdr noattr))))
  (Ssequence
    (Ssequence
      (Sifthenelse (Ebinop Oeq
                     (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sset _t'1 (Econst_int (Int.repr 1) tint))
        (Ssequence
          (Sset _t'16
            (Efield
              (Ederef (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
          (Sset _t'1
            (Ecast
              (Ebinop Oand (Etempvar _t'16 tuchar)
                (Econst_int (Int.repr 1) tint) tint) tbool))))
      (Sifthenelse (Etempvar _t'1 tint)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))
        Sskip))
    (Ssequence
      (Ssequence
        (Sset _t'14
          (Efield
            (Ederef (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
        (Sifthenelse (Ebinop Oand (Etempvar _t'14 tuchar)
                       (Econst_int (Int.repr 8) tint) tint)
          (Ssequence
            (Ssequence
              (Sset _t'15
                (Efield
                  (Ederef
                    (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                    (Tstruct _KeelGcCoreHdr noattr)) _gc_next
                  (tptr (Tstruct _KeelGcCoreHdr noattr))))
              (Sassign
                (Ederef
                  (Etempvar _slot (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                  (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Etempvar _t'15 (tptr (Tstruct _KeelGcCoreHdr noattr)))))
            (Sreturn (Some (Econst_int (Int.repr 0) tint))))
          Sskip))
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Oeq
                         (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Sset _t'2 (Econst_int (Int.repr 1) tint))
            (Ssequence
              (Sset _t'12
                (Efield
                  (Ederef
                    (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                    (Tstruct _KeelGcCoreWorklist noattr)) _free_idx tulong))
              (Ssequence
                (Sset _t'13
                  (Efield
                    (Ederef
                      (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                      (Tstruct _KeelGcCoreWorklist noattr)) _cap tulong))
                (Sset _t'2
                  (Ecast
                    (Ebinop Oge (Etempvar _t'12 tulong)
                      (Etempvar _t'13 tulong) tint) tbool)))))
          (Sifthenelse (Etempvar _t'2 tint)
            (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))
            Sskip))
        (Ssequence
          (Sset _size
            (Efield
              (Ederef (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Tstruct _KeelGcCoreHdr noattr)) _obj_size tulong))
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _size tulong)
                           (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong)
                           tint)
              (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))
              Sskip)
            (Ssequence
              (Ssequence
                (Sset _t'11
                  (Efield
                    (Ederef
                      (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _kind tuchar))
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _kind tuchar)
                  (Etempvar _t'11 tuchar)))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar)
                  (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Ssequence
                    (Sset _t'10
                      (Efield
                        (Ederef
                          (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                          (Tstruct _KeelGcCoreHdr noattr)) _reserved tushort))
                    (Sassign
                      (Efield
                        (Ederef
                          (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                          (Tstruct _KeelGcCoreHdr noattr)) _reserved tushort)
                      (Etempvar _t'10 tushort)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'9
                        (Efield
                          (Ederef
                            (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                            (Tstruct _KeelGcCoreHdr noattr)) _reserved2
                          tuint))
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                            (Tstruct _KeelGcCoreHdr noattr)) _reserved2
                          tuint) (Etempvar _t'9 tuint)))
                    (Ssequence
                      (Sassign
                        (Efield
                          (Ederef
                            (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                            (Tstruct _KeelGcCoreHdr noattr)) _obj_size
                          tulong) (Etempvar _size tulong))
                      (Ssequence
                        (Ssequence
                          (Sset _t'8
                            (Efield
                              (Ederef
                                (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                (Tstruct _KeelGcCoreOldList noattr)) _head
                              (tptr (Tstruct _KeelGcCoreHdr noattr))))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                (Tstruct _KeelGcCoreHdr noattr)) _gc_next
                              (tptr (Tstruct _KeelGcCoreHdr noattr)))
                            (Etempvar _t'8 (tptr (Tstruct _KeelGcCoreHdr noattr)))))
                        (Ssequence
                          (Sifthenelse (Ebinop Ogt (Etempvar _size tulong)
                                         (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong)
                                         tint)
                            (Ssequence
                              (Sset _from
                                (Ebinop Oadd
                                  (Ecast
                                    (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                    (tptr tuchar))
                                  (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong)
                                  (tptr tuchar)))
                              (Ssequence
                                (Sset _to
                                  (Ebinop Oadd
                                    (Ecast
                                      (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                      (tptr tuchar))
                                    (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong)
                                    (tptr tuchar)))
                                (Scall None
                                  (Evar _memcpy (Tfunction
                                                  ((tptr tvoid) ::
                                                   (tptr tvoid) :: tulong ::
                                                   nil) (tptr tvoid)
                                                  cc_default))
                                  ((Etempvar _to (tptr tuchar)) ::
                                   (Etempvar _from (tptr tuchar)) ::
                                   (Ebinop Osub (Etempvar _size tulong)
                                     (Esizeof (Tstruct _KeelGcCoreHdr noattr) tulong)
                                     tulong) :: nil))))
                            Sskip)
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                  (Tstruct _KeelGcCoreOldList noattr)) _head
                                (tptr (Tstruct _KeelGcCoreHdr noattr)))
                              (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'7
                                  (Efield
                                    (Ederef
                                      (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                      (Tstruct _KeelGcCoreOldList noattr))
                                    _count tulong))
                                (Sassign
                                  (Efield
                                    (Ederef
                                      (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                      (Tstruct _KeelGcCoreOldList noattr))
                                    _count tulong)
                                  (Ebinop Oadd (Etempvar _t'7 tulong)
                                    (Econst_int (Int.repr 1) tint) tulong)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'6
                                    (Efield
                                      (Ederef
                                        (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                        (Tstruct _KeelGcCoreOldList noattr))
                                      _bytes tulong))
                                  (Sassign
                                    (Efield
                                      (Ederef
                                        (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                                        (Tstruct _KeelGcCoreOldList noattr))
                                      _bytes tulong)
                                    (Ebinop Oadd (Etempvar _t'6 tulong)
                                      (Etempvar _size tulong) tulong)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'5
                                      (Efield
                                        (Ederef
                                          (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                          (Tstruct _KeelGcCoreHdr noattr))
                                        _flags tuchar))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                          (Tstruct _KeelGcCoreHdr noattr))
                                        _flags tuchar)
                                      (Ebinop Oor (Etempvar _t'5 tuchar)
                                        (Econst_int (Int.repr 8) tint) tint)))
                                  (Ssequence
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _src (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                          (Tstruct _KeelGcCoreHdr noattr))
                                        _gc_next
                                        (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                      (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr))))
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'3
                                            (Efield
                                              (Ederef
                                                (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                                                (Tstruct _KeelGcCoreWorklist noattr))
                                              _free_idx tulong))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                                                (Tstruct _KeelGcCoreWorklist noattr))
                                              _free_idx tulong)
                                            (Ebinop Oadd
                                              (Etempvar _t'3 tulong)
                                              (Econst_int (Int.repr 1) tint)
                                              tulong)))
                                        (Ssequence
                                          (Sset _t'4
                                            (Efield
                                              (Ederef
                                                (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                                                (Tstruct _KeelGcCoreWorklist noattr))
                                              _items
                                              (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))))
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Etempvar _t'4 (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                                                (Etempvar _t'3 tulong)
                                                (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                                              (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                            (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr))))))
                                      (Ssequence
                                        (Sassign
                                          (Ederef
                                            (Etempvar _slot (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                                            (tptr (Tstruct _KeelGcCoreHdr noattr)))
                                          (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr))))
                                        (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))))))))))))))))))
|}.

Definition f_keel_gc_core_rewrite_fat_handle := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_handle, (tptr (Tstruct _KeelGcCoreFatHandle noattr))) ::
                (_dst_copy, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
                (_old_list, (tptr (Tstruct _KeelGcCoreOldList noattr))) ::
                (_wl, (tptr (Tstruct _KeelGcCoreWorklist noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _keel_gc_core_forward_slot (Tfunction
                                       ((tptr (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
                                        (tptr (Tstruct _KeelGcCoreHdr noattr)) ::
                                        (tptr (Tstruct _KeelGcCoreOldList noattr)) ::
                                        (tptr (Tstruct _KeelGcCoreWorklist noattr)) ::
                                        nil) tint cc_default))
    ((Eaddrof
       (Efield
         (Ederef
           (Etempvar _handle (tptr (Tstruct _KeelGcCoreFatHandle noattr)))
           (Tstruct _KeelGcCoreFatHandle noattr)) _base_obj
         (tptr (Tstruct _KeelGcCoreHdr noattr)))
       (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) ::
     (Etempvar _dst_copy (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
     (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr))) ::
     (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr))) :: nil))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_keel_gc_core_cheney_next := {|
  fn_return := (tptr (Tstruct _KeelGcCoreHdr noattr));
  fn_callconv := cc_default;
  fn_params := ((_wl, (tptr (Tstruct _KeelGcCoreWorklist noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) ::
               (_t'5, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'4, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) ::
               (_t'3, tulong) :: (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
          (Tstruct _KeelGcCoreWorklist noattr)) _scan tulong))
    (Ssequence
      (Sset _t'3
        (Efield
          (Ederef (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
            (Tstruct _KeelGcCoreWorklist noattr)) _free_idx tulong))
      (Sifthenelse (Ebinop Olt (Etempvar _t'2 tulong) (Etempvar _t'3 tulong)
                     tint)
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _scan tulong))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _scan tulong)
              (Ebinop Oadd (Etempvar _t'1 tulong)
                (Econst_int (Int.repr 1) tint) tulong)))
          (Ssequence
            (Sset _t'4
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _items
                (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))))
            (Ssequence
              (Sset _t'5
                (Ederef
                  (Ebinop Oadd
                    (Etempvar _t'4 (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                    (Etempvar _t'1 tulong)
                    (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                  (tptr (Tstruct _KeelGcCoreHdr noattr))))
              (Sreturn (Some (Etempvar _t'5 (tptr (Tstruct _KeelGcCoreHdr noattr))))))))
        Sskip)))
  (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))))
|}.

Definition f_keel_gc_core_mark_slot := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_obj, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
                (_wl, (tptr (Tstruct _KeelGcCoreWorklist noattr))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tulong) :: (_t'1, tint) :: (_t'7, tuchar) ::
               (_t'6, tulong) :: (_t'5, tulong) :: (_t'4, tuchar) ::
               (_t'3, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sifthenelse (Ebinop Oeq
                   (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      (Sset _t'1 (Econst_int (Int.repr 1) tint))
      (Ssequence
        (Sset _t'7
          (Efield
            (Ederef (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
        (Sset _t'1
          (Ecast
            (Ebinop Oand (Etempvar _t'7 tuchar)
              (Econst_int (Int.repr 2) tint) tint) tbool))))
    (Sifthenelse (Etempvar _t'1 tint)
      (Sreturn (Some (Econst_int (Int.repr 0) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'5
        (Efield
          (Ederef (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
            (Tstruct _KeelGcCoreWorklist noattr)) _free_idx tulong))
      (Ssequence
        (Sset _t'6
          (Efield
            (Ederef
              (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
              (Tstruct _KeelGcCoreWorklist noattr)) _cap tulong))
        (Sifthenelse (Ebinop Oge (Etempvar _t'5 tulong)
                       (Etempvar _t'6 tulong) tint)
          (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)))
          Sskip)))
    (Ssequence
      (Ssequence
        (Sset _t'4
          (Efield
            (Ederef (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
        (Sassign
          (Efield
            (Ederef (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar)
          (Ebinop Oor (Etempvar _t'4 tuchar) (Econst_int (Int.repr 2) tint)
            tint)))
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset _t'2
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _free_idx tulong))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _free_idx tulong)
              (Ebinop Oadd (Etempvar _t'2 tulong)
                (Econst_int (Int.repr 1) tint) tulong)))
          (Ssequence
            (Sset _t'3
              (Efield
                (Ederef
                  (Etempvar _wl (tptr (Tstruct _KeelGcCoreWorklist noattr)))
                  (Tstruct _KeelGcCoreWorklist noattr)) _items
                (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))))
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Etempvar _t'3 (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                  (Etempvar _t'2 tulong)
                  (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Etempvar _obj (tptr (Tstruct _KeelGcCoreHdr noattr))))))
        (Sreturn (Some (Econst_int (Int.repr 1) tint)))))))
|}.

Definition f_keel_gc_core_sweep_step := {|
  fn_return := (tptr (Tstruct _KeelGcCoreHdr noattr));
  fn_callconv := cc_default;
  fn_params := ((_cursor, (tptr (tptr (Tstruct _KeelGcCoreHdr noattr)))) ::
                (_old_list, (tptr (Tstruct _KeelGcCoreOldList noattr))) ::
                (_out_advance, (tptr tint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_cur, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'6, tuchar) :: (_t'5, tuchar) ::
               (_t'4, (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
               (_t'3, tulong) :: (_t'2, tulong) :: (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _cur
    (Ederef (Etempvar _cursor (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
      (tptr (Tstruct _KeelGcCoreHdr noattr))))
  (Ssequence
    (Sassign (Ederef (Etempvar _out_advance (tptr tint)) tint)
      (Econst_int (Int.repr 0) tint))
    (Ssequence
      (Sifthenelse (Ebinop Oeq
                     (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
        Sskip)
      (Ssequence
        (Ssequence
          (Sset _t'5
            (Efield
              (Ederef (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
          (Sifthenelse (Ebinop Oand (Etempvar _t'5 tuchar)
                         (Econst_int (Int.repr 2) tint) tint)
            (Ssequence
              (Ssequence
                (Sset _t'6
                  (Efield
                    (Ederef
                      (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar))
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _flags tuchar)
                  (Ebinop Oand (Etempvar _t'6 tuchar)
                    (Ecast
                      (Eunop Onotint (Econst_int (Int.repr 2) tint) tint)
                      tuchar) tint)))
              (Ssequence
                (Sassign (Ederef (Etempvar _out_advance (tptr tint)) tint)
                  (Econst_int (Int.repr 1) tint))
                (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint)
                                 (tptr tvoid))))))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'4
              (Efield
                (Ederef
                  (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Tstruct _KeelGcCoreHdr noattr)) _gc_next
                (tptr (Tstruct _KeelGcCoreHdr noattr))))
            (Sassign
              (Ederef
                (Etempvar _cursor (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))))
                (tptr (Tstruct _KeelGcCoreHdr noattr)))
              (Etempvar _t'4 (tptr (Tstruct _KeelGcCoreHdr noattr)))))
          (Ssequence
            (Ssequence
              (Sset _t'3
                (Efield
                  (Ederef
                    (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                    (Tstruct _KeelGcCoreOldList noattr)) _count tulong))
              (Sassign
                (Efield
                  (Ederef
                    (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                    (Tstruct _KeelGcCoreOldList noattr)) _count tulong)
                (Ebinop Osub (Etempvar _t'3 tulong)
                  (Econst_int (Int.repr 1) tint) tulong)))
            (Ssequence
              (Ssequence
                (Sset _t'1
                  (Efield
                    (Ederef
                      (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                      (Tstruct _KeelGcCoreOldList noattr)) _bytes tulong))
                (Ssequence
                  (Sset _t'2
                    (Efield
                      (Ederef
                        (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                        (Tstruct _KeelGcCoreHdr noattr)) _obj_size tulong))
                  (Sassign
                    (Efield
                      (Ederef
                        (Etempvar _old_list (tptr (Tstruct _KeelGcCoreOldList noattr)))
                        (Tstruct _KeelGcCoreOldList noattr)) _bytes tulong)
                    (Ebinop Osub (Etempvar _t'1 tulong)
                      (Etempvar _t'2 tulong) tulong))))
              (Ssequence
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))
                      (Tstruct _KeelGcCoreHdr noattr)) _gc_next
                    (tptr (Tstruct _KeelGcCoreHdr noattr)))
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
                (Sreturn (Some (Etempvar _cur (tptr (Tstruct _KeelGcCoreHdr noattr)))))))))))))
|}.

Definition f_keel_gc_core_poison_nursery := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_arena, (tptr (Tstruct _KeelGcCoreArena noattr))) ::
                (_poison_byte, tuchar) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tulong) :: (_t'2, tulong) :: (_t'1, (tptr tuchar)) ::
               nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _i (Ecast (Econst_int (Int.repr 0) tint) tulong))
    (Sloop
      (Ssequence
        (Ssequence
          (Sset _t'2
            (Efield
              (Ederef
                (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                (Tstruct _KeelGcCoreArena noattr)) _cap tulong))
          (Sifthenelse (Ebinop Olt (Etempvar _i tulong)
                         (Etempvar _t'2 tulong) tint)
            Sskip
            Sbreak))
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef
                (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
                (Tstruct _KeelGcCoreArena noattr)) _base (tptr tuchar)))
          (Sassign
            (Ederef
              (Ebinop Oadd (Etempvar _t'1 (tptr tuchar)) (Etempvar _i tulong)
                (tptr tuchar)) tuchar) (Etempvar _poison_byte tuchar))))
      (Sset _i
        (Ebinop Oadd (Etempvar _i tulong) (Econst_int (Int.repr 1) tint)
          tulong))))
  (Sassign
    (Efield
      (Ederef (Etempvar _arena (tptr (Tstruct _KeelGcCoreArena noattr)))
        (Tstruct _KeelGcCoreArena noattr)) _used tulong)
    (Econst_int (Int.repr 0) tint)))
|}.

Definition composites : list composite_definition :=
(Composite _KeelGcCoreHdr Struct
   (Member_plain _kind tuchar :: Member_plain _flags tuchar ::
    Member_plain _reserved tushort :: Member_plain _reserved2 tuint ::
    Member_plain _obj_size tulong ::
    Member_plain _gc_next (tptr (Tstruct _KeelGcCoreHdr noattr)) :: nil)
   noattr ::
 Composite _KeelGcCoreFatHandle Struct
   (Member_plain _base_obj (tptr (Tstruct _KeelGcCoreHdr noattr)) ::
    Member_plain _offset tulong :: Member_plain _len tulong :: nil)
   noattr ::
 Composite _KeelGcCoreArena Struct
   (Member_plain _base (tptr tuchar) :: Member_plain _cap tulong ::
    Member_plain _used tulong :: nil)
   noattr ::
 Composite _KeelGcCoreRemset Struct
   (Member_plain _entries (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
    Member_plain _count tulong :: Member_plain _cap tulong :: nil)
   noattr ::
 Composite _KeelGcCoreOldList Struct
   (Member_plain _head (tptr (Tstruct _KeelGcCoreHdr noattr)) ::
    Member_plain _count tulong :: Member_plain _bytes tulong :: nil)
   noattr ::
 Composite _KeelGcCoreWorklist Struct
   (Member_plain _items (tptr (tptr (Tstruct _KeelGcCoreHdr noattr))) ::
    Member_plain _scan tulong :: Member_plain _free_idx tulong ::
    Member_plain _cap tulong :: nil)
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
 (_memcpy,
   Gfun(External (EF_external "memcpy"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil)
                     AST.Xptr cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil) (tptr tvoid)
     cc_default)) ::
 (_keel_gc_core_checked_align8, Gfun(Internal f_keel_gc_core_checked_align8)) ::
 (_keel_gc_core_nursery_alloc, Gfun(Internal f_keel_gc_core_nursery_alloc)) ::
 (_keel_gc_core_write_barrier, Gfun(Internal f_keel_gc_core_write_barrier)) ::
 (_keel_gc_core_forward_slot, Gfun(Internal f_keel_gc_core_forward_slot)) ::
 (_keel_gc_core_rewrite_fat_handle, Gfun(Internal f_keel_gc_core_rewrite_fat_handle)) ::
 (_keel_gc_core_cheney_next, Gfun(Internal f_keel_gc_core_cheney_next)) ::
 (_keel_gc_core_mark_slot, Gfun(Internal f_keel_gc_core_mark_slot)) ::
 (_keel_gc_core_sweep_step, Gfun(Internal f_keel_gc_core_sweep_step)) ::
 (_keel_gc_core_poison_nursery, Gfun(Internal f_keel_gc_core_poison_nursery)) ::
 nil).

Definition public_idents : list ident :=
(_keel_gc_core_poison_nursery :: _keel_gc_core_sweep_step ::
 _keel_gc_core_mark_slot :: _keel_gc_core_cheney_next ::
 _keel_gc_core_rewrite_fat_handle :: _keel_gc_core_forward_slot ::
 _keel_gc_core_write_barrier :: _keel_gc_core_nursery_alloc ::
 _keel_gc_core_checked_align8 :: _memcpy :: ___builtin_debug ::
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


