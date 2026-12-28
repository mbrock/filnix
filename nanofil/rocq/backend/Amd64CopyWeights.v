(** The allocator weighs each read or write inside
    the loop four times as heavily as a use at entry.
    A move adds the same weight to the address and
    the copied word. The address stays first because
    the check reads it once more. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64TwinWeights Amd64CopyBlocks Amd64CopyRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_rank (wm : ZMap.t Z) i j :=
  exists y, 12 <= y /\
    ZMap.find 0 wm = Some (y + 4) /\ ZMap.find 1 wm = Some 1 /\
    ZMap.find 2 wm = Some i /\ ZMap.find 4 wm = Some y /\
    ZMap.find 5 wm = Some j /\ ZMap.find 6 wm = None.

Lemma later_rank ms wm :
  copy_rank wm 4 4 ->
  copy_rank (add_weight 5 4 (add_weights_rinsts (map copy_operand ms ++ [decrement]) 4 wm)) 8 12.
Proof.
  revert wm. induction ms as [|[[] z] ms IH]; intros wm Ranked.
  all: cbn [map app add_weights_rinsts copy_operand direction decrement ri_uses ri_defs
    add_weights_list]; try apply IH.
  all: destruct Ranked as (y & Big & Pointer & Count & I & Word & Next & More).
  { exists y.
    unfold add_weight, zmap_find_nat, zmap_add_nat.
    change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5.
    repeat first [rewrite ZF.add_eq_o by reflexivity|rewrite ZF.add_neq_o by discriminate].
    rewrite I, Next. repeat split; assumption. }

  all: exists (y + 4); unfold add_weight, zmap_find_nat, zmap_add_nat;
    change (Z.of_nat 0) with 0; change (Z.of_nat 4) with 4.
  all: repeat first [rewrite ZF.add_eq_o by reflexivity|rewrite ZF.add_neq_o by discriminate].
  all: rewrite Pointer, Word; repeat split; try assumption; lia.
Qed.

Lemma body_rank s d a ms :
  copy_rank (block_weights (copy_rblocks (moves s d (a :: ms)))) 8 12.
Proof.
  unfold block_weights.
  cbn [compute_temp_weights copy_rblocks rb_insts rb_jump_uses rb_phis add_weights_phis
    copy_operands moves map app add_weights_rinsts add_weights_list].
  apply later_rank.
  exists 12. split; [lia|]. destruct a as [[] z]; repeat split.
Qed.



(** ## The two candidate orders

    The use on each edge into the loop contributes
    the weight of the predecessor. The new counter
    also has a definition and a use inside the loop.
    The copied word matches its weight at the third
    move and wins the tie by temporary number. *)

Lemma lighter_tid w v i j : w < v ->
  weighted_tid_cmp (w,i) (v,j) = Datatypes.Gt.
Proof.
  intro H. unfold weighted_tid_cmp. cbn [fst]. now rewrite (proj2 (Z.compare_gt_iff v w) H).
Qed.

Lemma heavier_tid w v i j : w > v ->
  weighted_tid_cmp (w,i) (v,j) = Datatypes.Lt.
Proof.
  intro H. unfold weighted_tid_cmp. cbn [fst]. now rewrite (proj2 (Z.compare_lt_iff v w) ltac:(lia)).
Qed.

Lemma ranked_copy wm :
  copy_rank wm 8 12 ->
  candidates_for copy_cm wm = (copy_targets,copy_order).
Proof.
  intros (y & Big & Pointer & Count & I & Word & Next & More).
  unfold candidates_for.
  change (ZMap.elements copy_cm) with ([(0,P);(1,L);(2,L);(3,A);(4,L);(5,L);(6,W)]).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Pointer, (proj2 (Z.gtb_lt (y+4) 0) ltac:(lia)).
  cbn [collect_eligible_weighted eligible_class negb andb].
  rewrite Count, I, Word, (proj2 (Z.gtb_lt y 0) ltac:(lia)), Next, More.
  change (msort weighted_tid_cmp _) with
    (msort weighted_tid_cmp [(12,5%nat);(y,4%nat);(8,2%nat);(1,1%nat);(y+4,0%nat)]).
  unfold msort. cbn [fold_left push_run merge_runs merge merge_steps List.length Nat.add].

  destruct (Z.eq_dec y 12) as [->|Bigger]; [reflexivity|].
  repeat match goal with
  | |- context[weighted_tid_cmp (?w,?i) (?v,?j)] =>
      first [rewrite (lighter_tid w v i j ltac:(lia))|rewrite (heavier_tid w v i j ltac:(lia))];
      cbn [merge_steps List.length Nat.add]
  end.
  reflexivity.
Qed.

Theorem copy_candidates s d a ms :
  candidates_for copy_cm (block_weights (copy_rblocks (moves s d (a :: ms)))) =
    (copy_targets,copy_order).
Proof. apply ranked_copy, body_rank. Qed.

Example short_order :
  snd (candidates_for copy_cm (block_weights (copy_rblocks (moves 0 1 [])))) =
    [0%nat;5%nat;2%nat;4%nat;1%nat].
Proof. reflexivity. Qed.
