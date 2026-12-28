(** The live sets at the start and end of a block
    satisfy the data flow equations. We also identify
    the smaller set that the interval builder reads
    on exit. This set excludes [[phi]] sources that
    die on the way to the next block. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal RegsGenKill.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition blocks_of bs := build_rb_map bs (ZMap.empty rblock).

Lemma target_block bs rb j p :
  rblocks_wf bs -> In rb bs -> In (j,p) (rb_succs rb) ->
  exists b, In b bs /\ rb_idx b = j.
Proof.
  intros [Indexed [InRange _]] Member Edge.
  apply Forall_forall with (x := rb) in InRange; [|exact Member].
  unfold rblock_succs_in_range in InRange.
  apply Forall_forall with (x := (j,p)) in InRange; [|exact Edge].
  cbn [fst] in InRange. apply nth_error_Some in InRange.
  destruct (nth_error bs j) as [b|] eqn:Here; [|contradiction].
  exists b. exact (rblocks_indexed_nth _ _ _ _ Indexed Here).
Qed.

Lemma block_at_index bs rb :
  rblocks_indexed 0 bs -> In rb bs -> nth_error bs (rb_idx rb) = Some rb.
Proof.
  intros Indexed Member.
  destruct (In_nth_error _ _ Member) as (n & At).
  destruct (rblocks_indexed_nth _ _ _ _ Indexed At) as [_ ->]. exact At.
Qed.

Lemma edge_arguments_spec keep bs i rb t :
  rblocks_indexed 0 bs -> In rb bs ->
  (In t (edge_arguments keep (blocks_of bs) i (rb_idx rb)) <->
   kept keep t /\ In t (phi_edge_uses_raw i (rb_phis rb))).
Proof.
  intros Indexed Member. unfold edge_arguments, blocks_of.
  rewrite (build_rb_map_in _ _ _ _ Indexed Member). apply selected_phi_sources.
Qed.

(** ## The exit maps

    Allocation visits each index once when it fills
    the two maps. A later write in this pass leaves
    all the earlier entries untouched. *)

Lemma preserve_across keep blocks lin bs idx k out across :
  rblocks_indexed idx bs -> k < idx ->
  zmap_find_nat k (snd (build_out_across_maps keep blocks lin bs out across)) =
  zmap_find_nat k across.
Proof.
  revert idx out across.
  induction bs as [|rb bs IH]; intros idx out across Indexed Small; [reflexivity|].
  destruct Indexed as [First Rest]. cbn [build_out_across_maps].
  destruct (succs_live_out _ _ _ _ _ _ _) as [o a].
  rewrite (IH _ _ _ Rest ltac:(lia)). unfold zmap_find_nat, zmap_add_nat.
  now rewrite ZF.add_neq_o by lia.
Qed.

Lemma computed_across keep blocks lin bs idx out across rb :
  rblocks_indexed idx bs -> In rb bs ->
  zmap_find_nat (rb_idx rb) (snd (build_out_across_maps keep blocks lin bs out across)) =
  Some (snd (at_end keep blocks lin rb)).
Proof.
  revert idx out across.
  induction bs as [|b bs IH]; intros idx out across Indexed Member; [contradiction|].
  destruct Indexed as [First Rest]. cbn [build_out_across_maps].
  fold (at_end keep blocks lin b).
  destruct (at_end keep blocks lin b) as [o a] eqn:Got.
  destruct Member as [<-|Later].
  - rewrite (preserve_across _ _ _ _ _ (rb_idx b) _ _ Rest ltac:(lia)), Got.
    unfold zmap_find_nat, zmap_add_nat. now rewrite ZF.add_eq_o.
  - exact (IH _ _ _ Rest Later).
Qed.

Lemma generators_sorted keep bs i gen kill :
  zmap_find_nat i (generators keep bs) = Some (gen,kill) ->
  pts_wf 0 gen /\ pts_wf 0 kill.
Proof.
  assert (Extend : forall xs m,
    (forall pair, zmap_find_nat i m = Some pair ->
     pts_wf 0 (fst pair) /\ pts_wf 0 (snd pair)) ->
    zmap_find_nat i (build_gk_map keep xs m) = Some (gen,kill) ->
    pts_wf 0 gen /\ pts_wf 0 kill).
  { induction xs as [|b xs IH]; intros m Start.
    - exact (Start (gen,kill)).
    - cbn [build_gk_map]. apply IH. intros pair Found.
      unfold zmap_find_nat, zmap_add_nat in Found.
      destruct (Nat.eq_dec (rb_idx b) i) as [Eq|Other].
      + rewrite ZF.add_eq_o in Found by lia. injection Found as <-. apply gen_kill_sorted.
      + rewrite ZF.add_neq_o in Found by lia. exact (Start _ Found). }
  apply Extend. intros pair Found. unfold zmap_find_nat in Found.
  rewrite ZF.empty_o in Found. discriminate.
Qed.

Record solved keep bs lin out across : Prop := {
  sorted_in : zmap_pts_wf lin;
  sorted_out : zmap_pts_wf out;
  incoming : forall rb, In rb bs ->
    nset_at (rb_idx rb) lin = equation keep (blocks_of bs) rb lin;
  outgoing : forall rb, In rb bs ->
    nset_at (rb_idx rb) out = fst (at_end keep (blocks_of bs) lin rb);
  crossing : forall rb, In rb bs ->
    nset_at (rb_idx rb) across = snd (at_end keep (blocks_of bs) lin rb)
}.

Theorem liveness_solved keep bs lin out across :
  rblocks_indexed 0 bs ->
  rblock_liveness keep bs = Some (lin,out,across) ->
  solved keep bs lin out across.
Proof.
  intros Indexed Live.
  destruct (rblock_liveness_sound _ _ _ _ _ Indexed Live) as [Good [Other _]].
  revert Live. unfold rblock_liveness. generalize 40. intros fuel Live.
  fold (blocks_of bs) (generators keep bs) empty in Live.
  destruct (rlive_rounds _ _ _ _ _ _) as [result [|]] eqn:Reached; [discriminate|].
  destruct (build_out_across_maps _ _ _ _ _ _) as [last leaving] eqn:Maps.
  injection Live as <- <- <-.
  constructor; [exact Good|exact Other| | |].
  - intros rb Member.
    pose proof (proj2 (rlive_rounds_fixed _ _ _ _ _ _ _
      (generators_sorted keep bs) empty_sorted) Reached) as Done.
    destruct (rblock_gen_kill keep rb) as [g k] eqn:Pair.
    pose proof (build_gk_map_in keep _ _ (ZMap.empty (list nat * list nat))
      rb Indexed Member) as Stored. rewrite Pair in Stored.
    unfold equation. rewrite Pair.
    apply (proj2 (rlive_round_blocks_unchanged _ _ _ _ _ _ Done) rb g k).
    + now apply reverse_member.
    + exact Stored.
  - intros rb Member. unfold nset_at.
    pose proof (build_out_across_in keep (blocks_of bs) result _ _ empty empty rb Indexed Member)
      as Stored. rewrite Maps in Stored. cbn [fst] in Stored. now rewrite Stored.
  - intros rb Member. unfold nset_at.
    pose proof (computed_across keep (blocks_of bs) result _ _ empty empty rb Indexed Member)
      as Stored. rewrite Maps in Stored. cbn [snd] in Stored. now rewrite Stored.
Qed.
