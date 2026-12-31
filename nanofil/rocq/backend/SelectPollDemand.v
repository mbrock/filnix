(** A loop can rename a pointer as it enters a block. We follow the
    pointer through that [[phi]] and show that the runtime leaves its
    lower bound in the same slot when it returns from a [[poll]]. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts Gimso
  SelectRep SelectDriver SelectRetained SelectRuntime SelectRuntimePoll.
From Backend Require SelectPhi SelectHomes LivenessTotal.
Import ListNotations.
Local Open Scope Z_scope.

Lemma phi_demands w md K m ro u f st locals l p b D :
  let pm := lo_place (layout_of md) f in
  validated md -> In (IFunc f) md -> LocatedLive.ready f D (Enter l (Some p)) ->
  find_block l (fn_blocks f) = Some b -> forallb (SelectPhi.coalesced pm p) (b_phis b) = true ->
  demands w md K m ro u (mkLFrame f st locals None (Enter l (Some p))) (get_reg S64 RBP u) [] ->
  demands w md K m ro u (mkLFrame f st locals None (Exec l (b_insts b) (b_jump b))) (get_reg S64 RBP u) [].
Proof.
  intros pm Valid Fn Ready Found All Old n ptr Class Need Free Read d Slot.
  change (read_temp pm st n P = Some (WPtr ptr)) in Read. change (pm_lower pm n = HSlot d) in Slot.
  destruct (in_dec LivenessTotal.decide_name n (map Single.phi_name (b_phis b))) as [New|Existing].
  - apply in_map_iff in New as ([dst k pairs] & E & Member). cbn in E. subst dst.
    apply forallb_forall with (x:=Phi n k pairs) in All; [|exact Member]. unfold SelectPhi.coalesced in All.
    destruct (lookup p pairs) as [[src| |]|] eqn:Pair; try discriminate.
    rewrite !andb_true_iff in All. destruct All as [[[Src Dst] Home] Lower].
    apply SelectPhi.member_class in Src,Dst.
    assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,layout_of; apply allocated_inventory).
    rewrite Inventory in Src,Dst. pose proof (unique_class _ n k P (valid_function_temps md f Valid Fn) Dst Class) as ->.
    apply SelectHomes.same_home_eq in Home,Lower. apply (Old src ptr Src); [eapply LocatedNeed.source; eassumption|simpl; tauto| |].
    + change (read_temp pm st src P = Some (WPtr ptr)). unfold read_temp in *. now rewrite Home,Lower in Read.
    + now rewrite Lower in Slot.
  - apply (Old n ptr Class); try assumption. eapply carry; [exact Ready|apply header; exact Found|exact Need|exact Existing].
Qed.

(** The runtime can overwrite two scratch registers. The allocator
    checks that neither register holds a value the block still needs,
    including a value that a phi just defined. *)
Lemma active_after w md K m ro u v f st st' locals l p b D :
  let lo := layout_of md in let pm := lo_place lo f in
  live_layout md lo needed -> In (IFunc f) md -> LocatedLive.ready f D (Enter l (Some p)) ->
  find_block l (fn_blocks f) = Some b -> polls_into f p l = true ->
  (st' = st \/ st' = after_poll st v) -> metadata_kept w u v ->
  (forall n d, In (n,P) (function_temps f) -> pm_lower pm n = HSlot d ->
    word_at v (get_reg S64 RBP v-d) = word_at u (get_reg S64 RBP u-d)) ->
  demands w md K m ro u (mkLFrame f st locals None (Exec l (b_insts b) (b_jump b))) (get_reg S64 RBP u) [] ->
  demands w md K m ro v (mkLFrame f st' locals None (Exec l (b_insts b) (b_jump b))) (get_reg S64 RBP v) [].
Proof.
  intros lo pm Live Fn Ready Found Polls End Meta Words Old n ptr Class Need Free Read d Slot.
  rewrite (Words n d Class Slot). eapply home_change; [apply (Old n ptr Class Need Free); [|exact Slot]|reflexivity|auto|auto|auto|exact Meta].
  assert (Spare : spares pm n (lo_poll lo f)).
  { pose proof (LocatedLive.poll _ _ _ Live _ _ _ _ _ _ Fn Ready (header _ _ _ _ Found) Need) as Safe.
    cbn [lost_after] in Safe. now rewrite Polls in Safe. }
  assert (Same : forall h, occupies pm n P h -> st' h = st h).
  { intros h H. destruct End as [->| ->]; [reflexivity|]. apply (poll_loses (Abi.module_symbols md) f).
    apply (Spare P); [unfold pm,lo,layout_of; now rewrite allocated_inventory|exact H]. }
  change (read_temp pm st' n P = Some (WPtr ptr)) in Read. unfold read_temp in Read.
  rewrite (Same _ (or_introl eq_refl)),(Same _ (or_intror (conj eq_refl eq_refl))) in Read. exact Read.
Qed.
