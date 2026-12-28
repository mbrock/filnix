(** The first two stores and the pointer addition
    determine the frame. A later check might add a
    proof name in the IR. It never needs a storage
    location in this plan. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame Amd64PatchPlan
  Amd64TwinWords Amd64TwinFuse Amd64Access Amd64WriteChecks Amd64WriteFuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition write_pinsts x d y n m steps := map PInst (write_fused x d y n m steps).

Definition write_pblocks x d y n m steps :=
  [mkPBlock (TAtom "entry") [] (write_pinsts x d y n m steps) (PReturnVoid Registers)].

Lemma write_pblocks_lower sy payload reads x d y n m steps :
  all_some (lower_block sy payload RVoid Registers reads) (write_fblocks x d y n m steps) =
  Some (write_pblocks x d y n m steps).
Proof.
  assert (Tail : all_some (lower_inst sy payload reads) (map choose_write steps) =
                    Some (map PInst (map choose_write steps))).
  { induction steps as [|[[] w] steps IH]; [reflexivity| |].
    all: cbn [map choose_write fresh test_word twin_reuse all_some lower_inst]; now rewrite IH. }
  unfold lower_block.
  cbn [write_fblocks all_some patch_check test_word lower_inst write_fused fb_insts flight].
  rewrite Tail. reflexivity.
Qed.

Lemma writes_skip (test : inst -> bool) :
  (forall n to, test (Let (numbered n) A (Check 0 8 Write 1) [operand to]) = false) ->
  (forall q v, test (RawStore Wl 0 (Const v) (Tmp q)) = false) ->
  forall steps i, existsb test (later_writes i steps) = false.
Proof.
  intros Guard Store steps. induction steps as [|[[] w] steps IH]; intro i; [reflexivity| |].
  - change (test (Let (numbered i) A (Check 0 8 Write 1) [operand (fst w)]) ||
      (test (RawStore Wl 0 (Const (snd w)) (Tmp (numbered i))) ||
       existsb test (later_writes (i+1) steps)) = false).
    rewrite Guard, Store. apply IH.
  - cbn [later_writes existsb]. unfold twin_store. rewrite Store. apply IH.
Qed.

Lemma write_fixed x d y n m a b steps :
  variadic_func (write_function x d y n m a b steps) = false.
Proof.
  unfold variadic_func. destruct a,b.
  all: cbn [write_function fn_ret fn_blocks b_insts write_insts flight write_test twin_store app existsb orb];
    rewrite ?orb_false_r; apply writes_skip; reflexivity.
Qed.

Lemma writes_no_jump x d y n m a b steps :
  setjmp_func (write_function x d y n m a b steps) = false.
Proof.
  unfold setjmp_func. destruct a,b.
  all: cbn [write_function fn_blocks b_insts write_insts flight write_test twin_store app existsb orb];
    rewrite ?orb_false_r; apply writes_skip; reflexivity.
Qed.

Lemma write_sites_empty x d y n m steps : setjmp_sites (write_fblocks x d y n m steps) = [].
Proof.
  unfold setjmp_sites.
  cbn [write_fblocks flat_map fb_insts write_fused patch_check test_word flight app].
  induction steps as [|[[] w] steps IH]; [reflexivity|assumption|assumption].
Qed.

(** ## The common layout

    Widening changes the immediates that the emitter
    will compare. The address and the pointer addition
    still overlap in the same two frame slots. *)

Definition write_plan x d y n m steps :=
  mkPlan (TAtom "patch") (TAtom "export") RVoid 1065 over_frame Registers
    (fast_params patch_params) over_payload (write_pblocks x d y n m steps) patch_object 0 [].

Lemma write_layout x d y n m steps :
  frame_of [] patch_params (write_fblocks x d y n m steps) Registers =
    Some (over_frame,over_payload,0).
Proof.
  apply (derived_layout n x d (test_word m (Derived,y) :: map choose_write steps)).
  constructor; [now split|].
  rewrite Forall_map, Forall_forall. intros [[] w] _; now split.
Qed.

Lemma write_public x d y n m a b steps :
  public_object (write_function x d y n m a b steps) = Some patch_object.
Proof. unfold public_object. rewrite write_fixed. reflexivity. Qed.

Theorem write_lower sy x d y n m a b steps :
  8 <= n <= 2147483647 -> 8 <= m <= 2147483647 ->
  lower_function sy (write_function x d y n m a b steps) = Some (write_plan x d y n m steps).
Proof.
  intros First Second. unfold lower_function, body_params.
  rewrite (write_fused_blocks _ _ _ _ _ _ _ _ First Second), write_public, write_fixed, write_sites_empty.
  cbn [write_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params. rewrite write_layout, write_pblocks_lower.
  reflexivity.
Qed.
