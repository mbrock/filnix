(** We connect the optimizer to the compiler entry point
    that takes an ordinary module and runs register allocation.
    Any choice of check passes gives a valid module here.
    We can study which checks each pass removes without
    having to assume that the pass succeeds. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Nanofil Require Transport ValidFast.
From Backend Require Import Regs Checks Compile PizlonateEvidenceProof Amd64Compiled
  Amd64Overlay Amd64OverlayValid Amd64OverlayInsert Amd64OverlayPrepare.
From Backend Require ChecksProof PizlonateProof Pizlonate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma optimized_pieces mode emit src ck md :
  valid_unchecked_module src ->
  Pizlonate.pizlonate_module src = Some ck ->
  Transport.decode_module ck = Some md ->
  valid (checks_module mode md) = Some true /\
  checked_code mode emit src = Pieces (emit (checks_module mode md)).
Proof.
  intros Good Insert Decode.
  destruct (PizlonateProof.pizlonate_module_valid _ _ Good Insert)
    as (actual & Read & Valid).
  rewrite Decode in Read. injection Read as <-.
  pose proof (ChecksProof.checks_module_preserves_valid mode _ Valid
    (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Good Insert Decode)
    (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Good Insert Decode)
    (PizlonateProof.pizlonate_module_unique_proofs _ _ _ Good Insert Decode)) as Final.
  split; [exact Final|].
  rewrite ChecksProof.checked_code_eq.
  unfold checked_code_with. rewrite Insert, Decode, ValidFast.valid_fast_eq, Valid.
  rewrite ValidFast.valid_fast_eq, Final. destruct mode; reflexivity.
Qed.

Definition optimized_stores mode x d es :=
  checks_module mode (inserted_module x d es).

Theorem ordinary_pipeline mode x d es :
  let src := ordinary_source x d es in
  let md := optimized_stores mode x d es in
  final_module mode src = Some md /\
  valid md = Some true /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md).
Proof.
  intros src md. unfold src, md, optimized_stores.
  split.
  - unfold final_module. rewrite ordinary_promoted, ordinary_copied.
    unfold checked_final. rewrite ordinary_insert, inserted_decode. reflexivity.
  - change (compile_allocated_checks mode (ordinary_source x d es))
      with (promoted_code mode module_code_allocated (ordinary_source x d es)).
    unfold promoted_code. rewrite ordinary_promoted, ordinary_copied.
    exact (optimized_pieces mode module_code_allocated _ _ _
      (ordinary_valid x d es) (ordinary_insert x d es) (inserted_decode x d es)).
Qed.
