(** The selector decides whether the second check can
    absorb the pointer addition. It only needs the number
    of subsequent reads of that address. New checks and
    reused proofs contribute exactly the same reads. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchFuse Amd64PatchBlocks Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64TwinWords Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64WriteChecks Amd64WriteFuse Amd64WritePlan Amd64WriteNumbers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma later_reads steps acc :
  count_pinsts_reads (map PInst (map choose_write steps)) acc =
    count_pinsts_reads (map PInst (map twin_reuse (map write steps))) acc.
Proof.
  revert acc. induction steps as [|[[] w] steps IH]; intro acc; [reflexivity| |].
  all: cbn [map count_pinsts_reads]; rewrite IH; reflexivity.
Qed.

Lemma write_reads x d y n m steps :
  name_reads (TAtom "a") (plan_read_counts_acc (write_pblocks x d y n m steps) nm_empty) =
    1 + uses_of Derived (map write steps).
Proof.
  cbn [plan_read_counts_acc write_pblocks write_pinsts pb_insts pb_jump pb_phis
       write_fused map count_pinsts_reads bump_names_count pjump_uses].
  rewrite later_reads, subsequent_reads. reflexivity.
Qed.

Fixpoint later_selected i steps :=
  match steps with
  | [] => []
  | w :: rest => EPlain i (PInst (choose_write w)) :: later_selected (i+1) rest
  end.

Definition write_combined d y m :=
  EFlightFused 1 2 (TAtom "a") Add [FAddress (operand Base);FValue (Const d)]
    (LowerOf (operand Base)) (mkKind m true 1) (word_store Derived y).

Definition write_choices x d y n m steps :=
  EPlain 0 (PInst (patch_check n x)) ::
  if combines None (map write steps) then write_combined d y m :: later_selected 3 steps else
  EPlain 1 (PInst (FPlain (flight d))) ::
    EPlain 2 (PInst (test_word m (Derived,y))) :: later_selected 3 steps.

Definition write_eblocks x d y n m steps :=
  [mkEBlock (TAtom "entry") [] (write_choices x d y n m steps)
    (EJumpPlain (PReturnVoid Registers))].

Lemma later_indices reads steps i acc :
  build_einsts_rev reads i (map PInst (map choose_write steps)) acc =
  rev (later_selected i steps) ++ acc.
Proof.
  revert i acc. induction steps as [|[[] w] steps IH]; intros i acc; [reflexivity| |].
  all: cbn [map later_selected rev]; rewrite <- app_assoc.
  all: destruct steps; [reflexivity|apply IH].
Qed.

Lemma write_selection reads d y m steps :
  name_reads (TAtom "a") reads = 1 + uses_of Derived (map write steps) ->
  try_fuse_flight reads 1 (PInst (FPlain (flight d))) 2 (PInst (test_word m (Derived,y))) =
    if combines None (map write steps) then Some (write_combined d y m) else None.
Proof.
  intro Reads.
  change ((if (name_reads (TAtom "a") reads =? 1) && true
           then Some (write_combined d y m) else None) =
          if uses_of Derived (map write steps) =? 0 then Some (write_combined d y m) else None).
  rewrite Reads, andb_true_r. generalize (uses_of Derived (map write steps)). intro count.
  destruct (1 + count =? 1) eqn:One.
  - apply Z.eqb_eq in One. rewrite (proj2 (Z.eqb_eq count 0) ltac:(lia)). reflexivity.
  - apply Z.eqb_neq in One. rewrite (proj2 (Z.eqb_neq count 0) ltac:(lia)). reflexivity.
Qed.

Theorem write_selected x d y n m steps :
  allocated_blocks (write_plan x d y n m steps) = write_eblocks x d y n m steps.
Proof.
  assert (Selected : forall reads, name_reads (TAtom "a") reads = 1 + uses_of Derived (map write steps) ->
    build_einsts_rev reads 0 (write_pinsts x d y n m steps) [] =
      rev (write_choices x d y n m steps)).
  { intros reads Reads. unfold write_choices, write_pinsts, write_fused.
    cbn [map rev build_einsts_rev Z.add Pos.add].
    rewrite (write_selection reads d y m steps Reads).
    destruct (combines None (map write steps)).
    - cbn [rev]. rewrite <- app_assoc, <- (later_indices reads). reflexivity.
    - cbn [rev]. rewrite <- !app_assoc, <- (later_indices reads). now destruct steps. }
  unfold allocated_blocks. cbn [write_plan pl_blocks write_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite Selected by apply write_reads.
  unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

(** ## What the allocator sees

    The register problem counts uses of the addresses,
    including the two reads when an addition fuses with
    the guard. It has no use for the proof identifiers. *)

Lemma numbered_later tm i steps acc :
  nm_find (TAtom "p") tm = Some O -> nm_find (TAtom "a") tm = Some 2%nat ->
  einsts_to_r_acc tm (later_selected i steps) acc =
    rev acc ++ map use_destination (map write steps).
Proof.
  intros P0 A2. revert i acc. induction steps as [|[again [to x]] steps IH]; intros i acc.
  - cbn [later_selected einsts_to_r_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [later_selected einsts_to_r_acc map]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc.
    assert (P : names_to_tids tm [TAtom "p"] = [O]).
    { unfold names_to_tids. cbn [names_to_tids_acc]. now rewrite P0. }
    assert (Q : names_to_tids tm [TAtom "a"] = [2%nat]).
    { unfold names_to_tids. cbn [names_to_tids_acc]. now rewrite A2. }
    destruct again,to.
    all: match goal with
    | |- context[names_to_tids _ (einst_uses ?ei)] =>
        first [change (einst_uses ei) with [TAtom "p"]; rewrite P
              |change (einst_uses ei) with [TAtom "a"]; rewrite Q]
    end; reflexivity.
Qed.

Theorem write_numbered x d y n m steps tm bm :
  nm_find (TAtom "p") tm = Some O -> nm_find (TAtom "a") tm = Some 2%nat ->
  eblocks_to_r_acc tm bm 0 (write_eblocks x d y n m steps) [] =
    twin_rblocks None (map write steps).
Proof.
  intros P0 A2.
  unfold twin_rblocks, twin_requests.
  cbn [eblocks_to_r_acc write_eblocks eb_insts write_choices einsts_to_r_acc].
  destruct (combines None (map write steps)); cbn [einsts_to_r_acc];
    rewrite numbered_later by assumption.
  all: cbn [rev].
  all: unfold names_to_tids.
  all: cbn [einst_uses einst_defs pinst_uses pinst_defs patch_check test_word write_combined
            finst_defs finst_uses word_store access_uses flight fst snd operand patch_pointer
            access_value_uses flight_uses place_uses value_temps flat_map app map
            inst_uses inst_temp_defs flight_arg_value names_to_tids_acc].
  all: rewrite ?P0, ?A2; cbn [names_to_tids_acc]; now rewrite ?P0, ?A2.
Qed.
