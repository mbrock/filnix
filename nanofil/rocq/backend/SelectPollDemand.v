(** A loop can rename a pointer as it enters a block. We follow the
    pointer through that [[phi]] and show that the runtime leaves its
    lower bound in the same slot when it returns from a [[poll]]. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts Gimso
  SelectRep SelectStack SelectDriver SelectRetained SelectRuntime SelectRuntimePoll.
From Backend Require SelectPhi SelectHomes SelectSuspended LivenessTotal.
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

(** A suspended caller keeps its frame above the current return
    address. We use the bounds for that particular call, so recursive
    calls need not have distinct return instructions. *)
Lemma waiting_after w md K m ro u v rt outer cs s ls :
  chain md outer cs s u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  metadata_kept w u v -> (forall x, stack s + 8 <= x < stack outer + 8 -> bytes v x = bytes u x) ->
  Forall2 (waiting w md K m ro u) cs ls -> Forall2 (waiting w md K m ro v) cs ls.
Proof.
  intro Chain. induction Chain as [u|lf pd cs parent before t addr u ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Base Regs Keep Args Bounds Link]; [constructor|].
  intros All Meta Same Wait. rewrite pushed_stack in Same by lia.
  remember (if rc_framed rc then frame_link rc parent :: ls else ls) as nodes eqn:Eq.
  destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
  destruct Head as (_ & _ & Framed & _). rewrite (Framed _ _ Plan Ctx) in Eq. injection Eq as -> ->.
  inversion Wait as [|? ? ? ? First Later]; subst. constructor.
  - intros pl' rc' Plan' Ctx' n ptr Class Need Free Read d Slot. cbn [fst] in Plan',Ctx',Slot.
    fold sy f in Plan',Ctx'. rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. injection Ctx' as <-.
    pose proof (First _ _ Plan Ctx n ptr Class Need Free Read d Slot) as Old.
    change (pm_lower (function_placement sy f) n = HSlot d) in Slot. unfold function_placement in Slot. rewrite Plan,Ctx in Slot.
    destruct (home_slot f pl rc n P d (or_intror (conj eq_refl (eq_sym Slot)))) as [key At].
    specialize (Bounds _ (or_introl (ex_intro _ key (ex_intro _ d (conj At eq_refl))))).
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    unfold word_at. rewrite (read_at_agree S64 (bytes v) (bytes u) (frame_link rc parent + cx_base (rc_cx rc) - d)).
    2: { intros i R. cbn in R. apply Same. unfold frame_link,at_slot in *. lia. }
    eapply home_change; [exact Old|reflexivity|auto|auto|exact Meta].
  - apply IH; try assumption. intros x R. apply Same. lia.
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
  rewrite (Words n d Class Slot). eapply home_change; [apply (Old n ptr Class Need Free); [|exact Slot]|reflexivity|auto|auto|exact Meta].
  assert (Spare : spares pm n (lo_poll lo f)).
  { pose proof (LocatedLive.poll _ _ _ Live _ _ _ _ _ _ Fn Ready (header _ _ _ _ Found) Need) as Safe.
    cbn [lost_after] in Safe. now rewrite Polls in Safe. }
  assert (Same : forall h, occupies pm n P h -> st' h = st h).
  { intros h H. destruct End as [->| ->]; [reflexivity|]. apply (poll_loses (Abi.module_symbols md) f).
    apply (Spare P); [unfold pm,lo,layout_of; now rewrite allocated_inventory|exact H]. }
  change (read_temp pm st' n P = Some (WPtr ptr)) in Read. unfold read_temp in Read.
  rewrite (Same _ (or_introl eq_refl)),(Same _ (or_intror (conj eq_refl eq_refl))) in Read. exact Read.
Qed.
