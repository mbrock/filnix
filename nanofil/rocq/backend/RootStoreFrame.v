(** A store in the private body must preserve both the adapter's
    stack and the public caller's [[root]] map. The private entry
    links the two chains even before the instruction saves its result. *)
From Backend Require RootSaved RootInstall ProviderRoot PacketRoot.
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectReturn SelectStoreForm SelectStoreLine SelectStoreSegment SelectStoreLinks SelectStoreRetained
  SelectLet SelectCompare SelectFootprint SelectInv SelectLiteral.
From Backend Require SelectMap SelectMapActive SelectMapOuter.
From Backend Require SelectSuspended LocatedCuts LocatedFrameDemand SelectLocalKeep SelectLocalHeapWrite.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.
Section Store.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)).
Let lo := layout_of md.

(** A scalar store changes the payload. A pointer store also writes
    the [[shadow]] array. Both preserve the frame links and the
    [[lower]] words of every suspended caller. *)
Lemma protected_before_result x c inner entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last mem represented :
  let f := fn x in let pm := lo_place lo f in let rc := context x in
  let cur := cursor f st locals cs b ins j m fuel in
  let next := cursor f last locals cs b rest j mem fuel in
  RootSaved.setup w md c inner -> surviving (call_machine c) (call_machine inner) ->
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  active_frame w md os a inner entry (cursor f st locals cs b (lead ++ ins) j m fuel) u -> body pm rc entry st u ->
  chain md (call_machine inner) cs entry u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  suspended_demands w md c cur u K ro ->
  SelectMap.mapped_slots w (call_machine c) K m u ->
  SelectMapOuter.covered_shape w (call_machine c) u (stack u) (top_link (call_machine c) u)
    (SelectRuntime.word_at u (top_link (call_machine c) u+8)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md (call_machine inner) cs entry v ls -> body pm rc entry represented v -> mapped v = mapped u ->
  m_regions mem = m_regions m -> keeps_rows K m mem ->
  (forall y, SelectRuntime.protected_word w (call_machine c) K m arrays u y -> bytes v y = bytes u y) ->
  (retained_on w md c next v K ro arrays /\
   SelectRuntime.lock_state w (bytes v) (tls (call_machine c)) = SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) /\
   SelectRuntime.metadata_kept w u v) ->
  body_demands w md next u K ro -> local_roots w md c cur u K ro ->
  (forall x n base, In (x,n) (local_objects f) -> lookup x locals = Some (Some base) ->
    forall i, 0 <= i -> 8*i+8 <= n -> m_aux mem (Values.addr base+8*i) = m_aux m (Values.addr base+8*i)) ->
  active_frame w md os a inner entry (cursor f represented locals cs b rest j mem fuel) v /\ resident w md c next v /\
  SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) entry u v.
Proof.
  intros f pm rc cur next Setup Prior Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved State Mapping Regions Rows Protected (New & Lock & Meta) [Live Forward] [Excluded Homes] Aux.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & Thread & Lim & Head & _) & _).
  pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  destruct Active as [Rep Paid Area Slots _ Links Cont Align Limit OriginAt].
  pose proof (Area _ _ Plan Ctx) as Room.
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Floor : limit (call_machine c) <= stack entry).
  { pose proof (exit_limit _ _ _ Room). pose proof (exit_nonneg _ _ _ Room).
    unfold at_slot in *. destruct Bounds. lia. }
  split.
  - constructor.
    + exists (lowered x),rc. exact (conj Plan (conj Ctx State)).
    + exact Paid.
    + intros pl r P C. destruct (Area pl r P C) as [A' B' D' E' F' G' Access' I' J'].
      constructor; try assumption. intros y Hy. unfold accessible. rewrite Mapping. now apply Access'.
    + intros pl r name cls off' f' pm' P C InT Occ. destruct (Slots pl r name cls off' P C InT Occ).
      constructor; try assumption. unfold accessible. now rewrite Mapping.
    + exists ls. split; [exact Saved|]. eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|].
      intros y Range. apply Protected. apply SelectRuntime.protect_reserved. unfold reserved,stack_slack. lia.
    + refine (keep_nodes_metadata w inner entry u v Meta Links _).
      intros p o z Node Range. apply Protected.
      destruct (Links _ _ Node) as (High & _ & _ & [Inside|Outside] & _).
      * apply SelectRuntime.protect_reserved. unfold reserved,stack_slack. lia.
      * assert (Eq : SelectRuntime.top (call_machine inner) = SelectRuntime.top (call_machine c)).
        { change (top_link (call_machine inner) (call_machine inner) = top_link (call_machine c) (call_machine c)).
          unfold top_link. rewrite Thread. exact Head. }
        unfold SelectRuntime.linked_frame,SelectRuntime.saved_origin in Outside. rewrite Eq in Outside.
        assert (NZ : SelectRuntime.top (call_machine c) <> 0) by (clear -Outside; induction Outside; assumption).
        rewrite (proj2 (Z.eqb_neq _ _) NZ) in Outside.
        pose proof (RootInstall.reverse _ _ Prior _ _ Outside) as Public.
        destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
          (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & ctx & K0 & ro0 & _ & _ & _ & _ & _ & _ & _ & (_ & Seen & _) & _).
        destruct (Seen p o Public) as (_ & _ & _ & _ & _ & Above & _).
        apply SelectRuntime.protect_frame. exists p,o. split; [exact Public|]. split; [exact Above|left; lia].
    + exact Cont.
    + exact Align.
    + rewrite <- Limit. apply read_at_agree. intros i I. cbn in I.
      apply Protected, SelectRuntime.protect_reserved. right.
      destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). lia.
    + intros pl r f' P C Framed. destruct (OriginAt _ _ P C Framed) as (which & Kind' & At').
      exists which. split; [exact Kind'|]. refine (eq_trans At' _). f_equal. symmetry. apply read_at_agree.
      intros i I. cbn in I. apply Protected, SelectRuntime.protect_reserved. left.
      pose proof (Area _ _ P C) as Exit. pose proof (proj1 (exit_link _ _ _ Exit Framed)).
      pose proof (exit_limit _ _ _ Exit). destruct Bounds. unfold frame_link,at_slot in *. unfold stack_slack. lia.
  - assert (Words : SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) entry u v).
    { intros d Slot _ _. unfold contents. apply read_at_agree. intros i I. apply Protected,SelectRuntime.protect_reserved.
      left. pose proof (slot_range _ _ _ _ Slot). pose proof (slot_limit _ _ _ _ Slot).
      cbn in I. destruct Bounds. unfold stack_slack,at_slot in *. lia. }
    split; [|exact Words]. exists K,ro,arrays. split; [exact New|]. split.
    { split; [exact Excluded|]. destruct (local_objects f) eqn:E; [apply SelectLocalHomes.absent; exact E|].
      rewrite <- E in Aux.
      refine (SelectLocalHomes.keep_homes w md c cur u K ro next v K ro entry (proj1 (body_frame _ _ _ _ _ Body)) (proj1 (body_frame _ _ _ _ _ State)) Homes eq_refl eq_refl _ Aux _).
      - intros pl r P C _. change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P.
        rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f (lowered x) = Some r) in C.
        rewrite Ctx in C. injection C as <-. exact (conj Room Words).
      - intros lw cap Old. eapply home_change; [exact Old|exact Regions|auto|auto|auto|exact Meta]. }
    split.
    + assert (Same : forall name off', In (name,P) (function_temps f) -> pm_lower pm name = HSlot off' ->
        SelectRuntime.word_at v (get_reg S64 RBP v - off') = SelectRuntime.word_at u (get_reg S64 RBP u - off')).
      { intros name off' Class' Slot'. rewrite (proj1 (body_frame _ _ _ _ _ Body)),(proj1 (body_frame _ _ _ _ _ State)).
        assert (SlotOK : slot_ok rc entry u off').
        { apply (Slots _ _ name P off' Plan Ctx); [exact Class'|].
          change (occupies (allocated_placement f (lowered x) rc) name P (HSlot off')).
          rewrite <- Pm. right. split; [reflexivity|exact (eq_sym Slot')]. }
        apply read_at_agree. intros i I. cbn in I. apply Protected, SelectRuntime.protect_reserved. left.
        pose proof (slot_range _ _ _ _ SlotOK). pose proof (slot_limit _ _ _ _ SlotOK).
        destruct Bounds. unfold at_slot in *. unfold stack_slack. lia. }
      split.
      * intros name ptr' Class' Need Not Read' off' Slot'. rewrite (Same _ _ Class' Slot').
        eapply home_change; [exact (Live name ptr' Class' Need Not Read' off' Slot')|reflexivity|auto|auto|auto|exact Meta].
      * split; [|exact (proj2 Forward)]. intros p q ptr Win off Low. cbn zeta.
        unfold SelectRuntime.word_at in Same. rewrite (Same _ _ (proj1 (proj2 Win)) Low). exact (proj1 Forward _ _ _ Win off Low).
    + split.
      2: { split; [|exact (eq_trans Lock Free)].
           eapply SelectMapActive.store_map; [exact Shape|exact Scanned|exact Mapping|exact Meta|exact Regions|].
           intros y [R|R]; apply Protected; [now apply SelectRuntime.protect_reserved|now apply SelectRuntime.protect_frame]. }
      assert (At : suspended_demands w md inner cur u K ro).
      { unfold suspended_demands in *. cbn zeta in *. unfold top_link in Head,Parents |- *. now rewrite Thread,Head. }
      pose proof (waiting_at _ _ inner (cursor f st locals cs b (lead ++ ins) j m fuel) _ _ _ _ _ Chain Rep Callers At) as Wait.
      enough (NewWait : suspended_demands w md inner (cursor f represented locals cs b rest j mem fuel) v K ro).
      { unfold suspended_demands in NewWait. cbn zeta in NewWait. unfold top_link in Head,NewWait. rewrite Thread,Head in NewWait. exact NewWait. }
      eapply waiting_intro; [exact Saved|exists (lowered x),rc; exact (conj Plan (conj Ctx State))|].
      eapply waiting_change; [exact Chain|exact Wait|exact Regions|exact Rows|exact Meta|].
      intros y Range. apply Protected, SelectRuntime.protect_reserved. left. unfold stack_slack. lia.
Qed.
End Store.
