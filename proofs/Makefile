COQC ?= coqc
COQCHK ?= coqchk
CLIGHTGEN ?= clightgen
COQFLAGS := -exclude-dir _opam -Q . KeelProofs
JOBS ?= $(shell python3 ../scripts/host_jobs.py --mem-gb-per-job 2.5 2>/dev/null || echo 1)
FV4_EXTRACT_STAMP := fv4/.extracted_build/stamp
FV4_EXTRACT_DEPS := fv4/extract_oracle.v fv4/ir_ast.vo fv4/ir_validate_caps.vo fv4/ir_validate_builtins.vo fv4/ir_validate_calls.vo fv4/ir_validate_spec.vo

VFILES := \
	iris_sanity.v \
	c11_spike/keel_gc_core_clight.v \
	c11_spike/verif_gc_core_spike.v \
	fv1/lang.v \
	fv1/types.v \
	fv1/logrel.v \
	fv1/fundamental.v \
	fv1/soundness.v \
	fv1/never_exhaustiveness.v \
	fv2/csl_lang.v \
	fv2/csl_cancel.v \
	fv2/csl_rules.v \
	fv2/csl_soundness.v \
	fv2/quiescence_soundness.v \
	fv3a/gc_model.v \
	fv3a/gc_invariants.v \
	fv3a/gc_soundness.v \
	fv3b/gc_core_specs.v \
	fv3b/verif_alloc_align.v \
	fv3b/verif_barrier_mark_sweep.v \
	fv3b/verif_forward.v \
	fv3b/gc_refinement_model.v \
	fv3b/gc_refinement.v \
	fv4/ir_ast.v \
	fv4/ir_validate_caps.v \
	fv4/ir_validate_builtins.v \
	fv4/ir_validate_calls.v \
	fv4/ir_validate_spec.v \
	fv4/ir_validate_soundness.v \
	fv4/backend_guards_soundness.v \
	cabi_check/keel_cabi_check_clight.v \
	cabi_check/cabi_check_specs.v \
	cabi_check/verif_cabi_check.v \
	cabi_check/verif_cabi_module.v \
	theorems.v

VOFILES := $(VFILES:.v=.vo)

.DELETE_ON_ERROR:

.PHONY: all verify verify-all check-clight check-clight-gc check-clight-cabi check-extract check-oracle check-diff check-no-admit check-coqchk check-coqchk-rec check-coqchk-norec check-assumptions clean

all: $(VOFILES)

%.vo: %.v
	$(COQC) $(COQFLAGS) $<

c11_spike/verif_gc_core_spike.vo: c11_spike/keel_gc_core_clight.vo
fv1/types.vo: fv1/lang.vo
fv1/logrel.vo: fv1/lang.vo fv1/types.vo
fv1/fundamental.vo: fv1/lang.vo fv1/types.vo fv1/logrel.vo
fv1/soundness.vo: fv1/lang.vo fv1/types.vo fv1/logrel.vo fv1/fundamental.vo
fv2/csl_cancel.vo: fv2/csl_lang.vo
fv2/csl_rules.vo: fv2/csl_lang.vo fv2/csl_cancel.vo
fv2/csl_soundness.vo: fv2/csl_lang.vo fv2/csl_cancel.vo fv2/csl_rules.vo
fv3a/gc_invariants.vo: fv3a/gc_model.vo
fv3a/gc_soundness.vo: fv3a/gc_model.vo fv3a/gc_invariants.vo
fv3b/gc_core_specs.vo: c11_spike/keel_gc_core_clight.vo
fv3b/verif_alloc_align.vo: c11_spike/keel_gc_core_clight.vo fv3b/gc_core_specs.vo
fv3b/verif_barrier_mark_sweep.vo: c11_spike/keel_gc_core_clight.vo fv3b/gc_core_specs.vo
fv3b/verif_forward.vo: c11_spike/keel_gc_core_clight.vo fv3b/gc_core_specs.vo fv3b/verif_barrier_mark_sweep.vo
fv3b/gc_refinement_model.vo: fv3a/gc_model.vo fv3a/gc_invariants.vo fv3a/gc_soundness.vo
fv3b/gc_refinement.vo: c11_spike/keel_gc_core_clight.vo fv3b/gc_core_specs.vo fv3b/verif_alloc_align.vo fv3b/verif_barrier_mark_sweep.vo fv3b/verif_forward.vo fv3b/gc_refinement_model.vo
fv4/ir_validate_caps.vo: fv4/ir_ast.vo
fv4/ir_validate_builtins.vo: fv4/ir_ast.vo fv4/ir_validate_caps.vo
fv4/ir_validate_calls.vo: fv4/ir_ast.vo fv4/ir_validate_caps.vo fv4/ir_validate_builtins.vo
fv4/ir_validate_spec.vo: fv4/ir_ast.vo fv4/ir_validate_caps.vo fv4/ir_validate_builtins.vo fv4/ir_validate_calls.vo
fv4/ir_validate_soundness.vo: fv4/ir_ast.vo fv4/ir_validate_caps.vo fv4/ir_validate_builtins.vo fv4/ir_validate_calls.vo fv4/ir_validate_spec.vo
cabi_check/cabi_check_specs.vo: cabi_check/keel_cabi_check_clight.vo
cabi_check/verif_cabi_check.vo: cabi_check/keel_cabi_check_clight.vo cabi_check/cabi_check_specs.vo
cabi_check/verif_cabi_module.vo: cabi_check/keel_cabi_check_clight.vo cabi_check/cabi_check_specs.vo
theorems.vo: iris_sanity.vo c11_spike/verif_gc_core_spike.vo fv1/soundness.vo fv1/never_exhaustiveness.vo fv2/csl_soundness.vo fv2/quiescence_soundness.vo fv3a/gc_soundness.vo fv3b/gc_refinement.vo fv4/ir_validate_soundness.vo fv4/backend_guards_soundness.vo cabi_check/verif_cabi_check.vo cabi_check/verif_cabi_module.vo

check-clight-gc:
	@set -e; \
	tmp=$$(mktemp /tmp/keel_clight_gc_check_XXXXXX.v); \
	trap 'rm -f "$$tmp"' EXIT; \
	(cd .. && $(CLIGHTGEN) -normalize -I runtime/native -o "$$tmp" runtime/native/keel_gc_core.c); \
	diff -u c11_spike/keel_gc_core_clight.v "$$tmp" || (echo "ERROR: c11_spike/keel_gc_core_clight.v is out of sync with runtime/native/keel_gc_core.c"; exit 1)

check-clight-cabi:
	@set -e; \
	tmp=$$(mktemp /tmp/keel_clight_cabi_check_XXXXXX.v); \
	trap 'rm -f "$$tmp"' EXIT; \
	(cd .. && $(CLIGHTGEN) -normalize -I runtime/native -o "$$tmp" runtime/native/keel_cabi_check.c); \
	diff -u cabi_check/keel_cabi_check_clight.v "$$tmp" || (echo "ERROR: cabi_check/keel_cabi_check_clight.v is out of sync with runtime/native/keel_cabi_check.c"; exit 1)

check-clight: check-clight-gc check-clight-cabi
	@echo "[keel-fv] clightgen freshness check PASSED."

$(FV4_EXTRACT_STAMP): $(FV4_EXTRACT_DEPS)
	@set -e; \
	tmpdir=$$(mktemp -d /tmp/keel_fv4_extract_run_XXXXXX); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	sed "s|fv4/extracted|$$tmpdir|" fv4/extract_oracle.v > "$$tmpdir/run_extract.v"; \
	$(COQC) $(COQFLAGS) "$$tmpdir/run_extract.v"; \
	test -f "$$tmpdir/ir_validate_oracle.ml" && test -f "$$tmpdir/ir_validate_oracle.mli"; \
	rm -rf fv4/.extracted_build.next; \
	mkdir -p fv4/.extracted_build.next; \
	cp "$$tmpdir/ir_validate_oracle.ml" "$$tmpdir/ir_validate_oracle.mli" fv4/.extracted_build.next/; \
	touch fv4/.extracted_build.next/stamp; \
	rm -rf fv4/.extracted_build; \
	mv fv4/.extracted_build.next fv4/.extracted_build

check-extract: $(FV4_EXTRACT_STAMP)
	@set -e; \
	diff -u fv4/extracted/ir_validate_oracle.ml fv4/.extracted_build/ir_validate_oracle.ml || (echo "ERROR: fv4/extracted/ir_validate_oracle.ml is out of sync with fv4/ir_validate_spec.v"; exit 1); \
	diff -u fv4/extracted/ir_validate_oracle.mli fv4/.extracted_build/ir_validate_oracle.mli || (echo "ERROR: fv4/extracted/ir_validate_oracle.mli is out of sync with fv4/ir_validate_spec.v"; exit 1)
	@echo "[keel-fv] FV-4 OCaml extraction freshness check PASSED."

check-no-admit:
	@if grep -rnE '\b(Admitted|admit)\b' . --include='*.v' --exclude-dir=_opam; then \
	  echo "ERROR: Admitted or admit found in proofs/" >&2; \
	  exit 1; \
	fi
	@echo "[keel-fv] Admitted/admit scan PASSED (0 occurrences)."

check-coqchk-rec: all
	@set -e; \
	tmpdir=$$(mktemp -d /tmp/keel_coqchk_rec_XXXXXX); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	for entry in *; do \
	  if [ "$$entry" != "_opam" ]; then ln -s "$$PWD/$$entry" "$$tmpdir/$$entry"; fi; \
	done; \
	$(COQCHK) -silent -o -Q "$$tmpdir" KeelProofs \
	  KeelProofs.iris_sanity \
	  KeelProofs.c11_spike.keel_gc_core_clight \
	  KeelProofs.fv1.lang \
	  KeelProofs.fv1.types \
	  KeelProofs.fv1.logrel \
	  KeelProofs.fv1.fundamental \
	  KeelProofs.fv1.soundness \
	  KeelProofs.fv1.never_exhaustiveness \
	  KeelProofs.fv2.csl_lang \
	  KeelProofs.fv2.csl_cancel \
	  KeelProofs.fv2.csl_rules \
	  KeelProofs.fv2.csl_soundness \
	  KeelProofs.fv2.quiescence_soundness \
	  KeelProofs.fv3a.gc_model \
	  KeelProofs.fv3a.gc_invariants \
	  KeelProofs.fv3a.gc_soundness \
	  KeelProofs.fv3b.gc_refinement_model \
	  KeelProofs.fv4.ir_ast \
	  KeelProofs.fv4.ir_validate_caps \
	  KeelProofs.fv4.ir_validate_builtins \
	  KeelProofs.fv4.ir_validate_calls \
	  KeelProofs.fv4.ir_validate_spec \
	  KeelProofs.fv4.ir_validate_soundness \
	  KeelProofs.fv4.backend_guards_soundness \
	  KeelProofs.cabi_check.keel_cabi_check_clight

check-coqchk-norec: all
	@set -e; \
	tmpdir=$$(mktemp -d /tmp/keel_coqchk_norec_XXXXXX); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	for entry in *; do \
	  if [ "$$entry" != "_opam" ]; then ln -s "$$PWD/$$entry" "$$tmpdir/$$entry"; fi; \
	done; \
	$(COQCHK) -silent -o -Q "$$tmpdir" KeelProofs \
	  -norec KeelProofs.c11_spike.verif_gc_core_spike \
	  -norec KeelProofs.fv3b.gc_core_specs \
	  -norec KeelProofs.fv3b.verif_alloc_align \
	  -norec KeelProofs.fv3b.verif_barrier_mark_sweep \
	  -norec KeelProofs.fv3b.verif_forward \
	  -norec KeelProofs.fv3b.gc_refinement \
	  -norec KeelProofs.cabi_check.cabi_check_specs \
	  -norec KeelProofs.cabi_check.verif_cabi_check \
	  -norec KeelProofs.cabi_check.verif_cabi_module \
	  -norec KeelProofs.theorems

check-coqchk: check-coqchk-rec check-coqchk-norec
	@echo "[keel-fv] coqchk kernel verification PASSED."

check-assumptions: all
	bash ./check_assumptions.sh

check-oracle: $(FV4_EXTRACT_STAMP)
	@set -e; \
	tmpdir=$$(mktemp -d /tmp/keel_fv4_oracle_XXXXXX); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	cp fv4/.extracted_build/ir_validate_oracle.mli fv4/.extracted_build/ir_validate_oracle.ml fv4/check_oracle_standalone.ml "$$tmpdir/"; \
	ocamlopt -w -33-34-39 -I "$$tmpdir" "$$tmpdir/ir_validate_oracle.mli" "$$tmpdir/ir_validate_oracle.ml" "$$tmpdir/check_oracle_standalone.ml" -o "$$tmpdir/check_oracle"; \
	"$$tmpdir/check_oracle"

check-diff: $(FV4_EXTRACT_STAMP)
	@set -e; \
	tmpdir=$$(mktemp -d /tmp/keel_fv4_diff_bin_XXXXXX); \
	trap 'rm -rf "$$tmpdir"' EXIT; \
	cp fv4/.extracted_build/ir_validate_oracle.mli fv4/.extracted_build/ir_validate_oracle.ml fv4/check_fv4_diff.ml "$$tmpdir/"; \
	ocamlopt -w -33-34-39 -I "$$tmpdir" "$$tmpdir/ir_validate_oracle.mli" "$$tmpdir/ir_validate_oracle.ml" "$$tmpdir/check_fv4_diff.ml" -o "$$tmpdir/check_fv4_diff"; \
	python3 fv4/run_diff.py --oracle-bin "$$tmpdir/check_fv4_diff" --jobs "$(JOBS)"

AUTO_PARALLEL := $(if $(filter -j% --jobserver-auth=%,$(MAKEFLAGS)),,1)
ifeq ($(JOBS),1)
  AUTO_PARALLEL :=
endif

verify-all: check-clight check-no-admit all check-extract check-oracle check-diff check-coqchk check-assumptions

ifeq ($(AUTO_PARALLEL),1)
verify:
	@echo "[keel-fv] running parallel verify with -j$(JOBS) (80% host CPU/RAM cap)"
	+$(MAKE) -j$(JOBS) verify-all
else
verify: verify-all
endif

clean:
	rm -rf fv4/.extracted_build
	rm -f $(VOFILES) *.glob *.vos *.vok .*.aux \
	  c11_spike/*.glob c11_spike/*.vos c11_spike/*.vok c11_spike/.*.aux \
	  fv1/*.glob fv1/*.vos fv1/*.vok fv1/.*.aux \
	  fv2/*.glob fv2/*.vos fv2/*.vok fv2/.*.aux \
	  fv3a/*.glob fv3a/*.vos fv3a/*.vok fv3a/.*.aux \
	  fv3b/*.glob fv3b/*.vos fv3b/*.vok fv3b/.*.aux \
	  fv4/*.glob fv4/*.vos fv4/*.vok fv4/.*.aux fv4/extract_oracle.vo \
	  cabi_check/*.glob cabi_check/*.vos cabi_check/*.vok cabi_check/.*.aux
