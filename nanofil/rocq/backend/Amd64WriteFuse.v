(** The emitter keeps a map from proof names to
    pointers as it fuses a check with the following
    store. A later store can ask for a new check and
    still leave the first two names available. We prove
    this property through both maps that fusion uses
    to record and invalidate proofs. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFuse Amd64OverlayNames Amd64TwinWords Amd64Access
  Amd64TwinFuse Amd64WriteChecks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition both_known pr :=
  (forall to, nm_find (twin_name to) (by_q pr) = Some (operand to)) /\
  (forall i, nm_find (numbered i) (by_p pr) = None).

Lemma start_known : both_known both_proofs.
Proof.
  split; [now intros []|]. intro i.
  unfold both_proofs, first_proof, proofs_add. cbn [operand patch_pointer by_p proofs_empty].
  rewrite !nm_find_add, nm_find_empty. reflexivity.
Qed.

Lemma earlier_name to i :
  2 <= i -> name_eqb (twin_name to) (numbered i) = false.
Proof.
  intro Start. destruct to.
  - change (twin_name Base) with (numbered 0).
    rewrite numbered_equal by lia. apply Z.eqb_neq. lia.
  - change (twin_name Derived) with (numbered 1).
    rewrite numbered_equal by lia. apply Z.eqb_neq. lia.
Qed.

Lemma preserve_names i to pr :
  2 <= i -> both_known pr ->
  both_known (proofs_add (numbered i) (operand to) (proofs_kill (numbered i) pr)).
Proof.
  intros Start [Names NoneAt]. unfold both_known, proofs_add, proofs_kill.
  rewrite NoneAt. cbn [by_q by_p]. split.
  - intro ptr. rewrite nm_find_add, nm_find_remove, earlier_name by exact Start.
    apply Names.
  - intro j. destruct to; cbn [operand]; rewrite nm_find_add, NoneAt; reflexivity.
Qed.

Definition test_word n w :=
  FFused (Check 0 n Write 1) (word_store (fst w) (snd w)).

Definition choose_write step :=
  if fresh step then test_word 8 (write step) else twin_reuse (write step).

Lemma checked_step n w q single pr rest :
  8 <= n <= 2147483647 ->
  fused_step single pr (Let q A (Check 0 n Write 1) [operand (fst w)])
    (RawStore Wl 0 (Const (snd w)) (Tmp q) :: rest) =
    Some (test_word n w,true).
Proof.
  intros [Low High]. unfold fused_step.
  cbn [reusable fused_inst emitted_check proven_access].
  rewrite term_eqb_refl, (proj2 (Z.ltb_lt 0 n) ltac:(lia)), (proj2 (Z.leb_le _ _) High).
  reflexivity.
Qed.

Lemma reuses_step w single pr rest :
  both_known pr ->
  fused_step single pr (twin_store w) rest = Some (twin_reuse w,false).
Proof.
  intros [Names _]. unfold fused_step.
  cbn [reusable twin_store]. rewrite Names.
  now destruct w as [[] x].
Qed.

(** ## The rest of the block

    We consume a pair of instructions for a fresh check
    and a single instruction for a reused proof. Both
    cases contribute one store to the plan. *)

Lemma later_fused single pr i steps acc :
  2 <= i -> both_known pr ->
  fused_insts single (later_writes i steps) pr acc =
    Some (rev acc ++ map choose_write steps).
Proof.
  revert i acc pr. induction steps as [|[again w] steps IH]; intros i acc pr Start Known.
  - cbn [map later_writes fused_insts]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - destruct again.
    + change (later_writes i (Action true w :: steps)) with
        (Let (numbered i) A (Check 0 8 Write 1) [operand (fst w)] ::
         RawStore Wl 0 (Const (snd w)) (Tmp (numbered i)) :: later_writes (i+1) steps).
      cbn [fused_insts inst_def_first inst_temp_defs].
      rewrite (checked_step 8 w) by lia.
      cbn [fst snd test_word word_store finst_defs fold_left].
      rewrite IH; [|lia|now apply preserve_names].
      cbn [rev]. now rewrite <- app_assoc.
    + change (later_writes i (Action false w :: steps)) with
        (twin_store w :: later_writes (i+1) steps).
      cbn [fused_insts].
      rewrite (reuses_step _ _ _ _ Known).
      cbn [fst snd twin_reuse word_store finst_defs fold_left].
      rewrite IH; [|lia|exact Known].
      cbn [rev]. now rewrite <- app_assoc.
Qed.

Definition write_fused x d y n m steps :=
  patch_check n x :: FPlain (flight d) ::
    test_word m (Derived,y) :: map choose_write steps.

Definition write_fblocks x d y n m steps :=
  [mkFBlock (TAtom "entry") [] (write_fused x d y n m steps) JRetVoid].

Lemma later_prepared i steps :
  prepared_insts (later_writes i steps) = later_writes i steps.
Proof.
  unfold prepared_insts. revert i. induction steps as [|[[] w] steps IH]; intro i; [reflexivity| |].
  all: cbn [later_writes store_check store_use twin_store flat_map prepared_check app];
       now rewrite IH.
Qed.

Lemma writes_prepared x d y n m a b steps :
  prepared_insts (write_insts x d y n m a b steps) = write_insts x d y n m AtStore AtStore steps.
Proof.
  pose proof (later_prepared 2 steps) as Tail. unfold prepared_insts in *.
  destruct a,b; cbn [write_insts write_test flat_map prepared_check app flight twin_store];
    now rewrite Tail.
Qed.

Lemma fuse_write n w q single pr rest acc :
  8 <= n <= 2147483647 ->
  fused_insts single (Let q A (Check 0 n Write 1) [operand (fst w)] ::
    RawStore Wl 0 (Const (snd w)) (Tmp q) :: rest) pr acc =
  fused_insts single rest (proofs_add q (operand (fst w)) (proofs_kill q pr))
    (test_word n w :: acc).
Proof.
  intro Size. cbn [fused_insts inst_def_first inst_temp_defs].
  rewrite (checked_step n w) by exact Size. reflexivity.
Qed.

Lemma writes_fusion x d y n m steps single :
  8 <= n <= 2147483647 -> 8 <= m <= 2147483647 ->
  fused_insts single (write_insts x d y n m AtStore AtStore steps) proofs_empty [] =
    Some (write_fused x d y n m steps).
Proof.
  intros First Second.
  unfold write_insts.
  rewrite (fuse_write n (Base,x) (twin_name Base)) by exact First.
  change (fused_insts single
    (write_test AtStore m Derived :: twin_store (Derived,y) :: later_writes 2 steps)
    first_proof [FPlain (flight d);patch_check n x] = Some (write_fused x d y n m steps)).
  rewrite (fuse_write m (Derived,y) (twin_name Derived)) by exact Second.
  exact (later_fused single both_proofs 2 steps
    [test_word m (Derived,y); FPlain (flight d); patch_check n x] ltac:(lia) start_known).
Qed.

Theorem write_fused_blocks x d y n m a b steps :
  8 <= n <= 2147483647 -> 8 <= m <= 2147483647 ->
  let f := write_function x d y n m a b steps in
  fused_blocks (fn_params f) (fn_blocks f) = Some (write_fblocks x d y n m steps).
Proof.
  intros First Second f. unfold f, fused_blocks.
  cbn [write_function fn_params fn_blocks map prepared_block
       b_label b_insts b_phis b_jump all_some].
  rewrite writes_prepared, writes_fusion by assumption. reflexivity.
Qed.
