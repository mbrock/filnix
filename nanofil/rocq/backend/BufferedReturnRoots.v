(** The caller can still read any pointer that was live across the call.
    The collector recorded those pointers before the child ran. *)
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Amd64Step Plan Layout Regs Amd64Memory Amd64Word Amd64Machine Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64File Located LocatedAllocation Gimso
  SelectLayout SelectFile SelectRep SelectFragment SelectEntry SelectCall SelectDriver
  SelectStack SelectReturn SelectMoves SelectReservation SelectRelease SelectMap SelectMapFlow SelectMapMove SelectMapLocal.
From Backend Require SelectMapOrigin SelectMapKeep SelectAuxPrivate SelectAuxRow.
From Backend Require Import SelectImportLane.
From Backend Require SelectSuspended SelectRuntime SelectHomes SelectInstall SelectWire SelectRetained SelectPoll LocatedNeed LocatedReplay SelectResult.
From Backend Require Import SelectLiveness SelectFlow SelectAdapterFrame.
From Backend Require SelectForwardWindow SelectForwardTrace SelectLocalState SelectLocalKeep SelectLocalHomes LocatedMemory.
From Backend Require Import SelectRouting Amd64Procedure Amd64LoopGuard.
From Backend Require SelectRun OpenLocated.
From Backend Require SelectBank SelectReleaseLocals SelectRest.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectInv SelectFramedCall SelectRetained.
From Backend Require RootSaved OpenReplay ProviderRoot ColdOrigin PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).
Let lo := layout_of md.
Lemma return_access b c s parent u v caller pl pd skip lf cs m fuel st fr K ro arrays links {prior : Memory.mem} :
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in let next := mkLConfig (with_store lf st) cs m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  BufferedAccess.setup w md c b -> body_history md l -> lstep ge lo l next ->
  chain md (call_machine b) ((lf,pd)::cs) s u links ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectRetained.retained_on w md c (mkLConfig fr ((lf,pd)::cs) m fuel) u K ro arrays ->
  (top_link (call_machine c) v = top_link s s -> SelectRuntime.metadata_kept w u v ->
    mapped_slots w (call_machine c) K m v) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_locals md c lf cs -> balance w true c lf cs m ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller -> rc_framed caller = true ->
  (forall n, In (n,P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n skip -> ~ In n (Single.result_names (pd_res pd))) ->
  (forall name pred, lf_at lf <> Enter name pred) ->
  top_link s s = frame_link caller parent -> tls parent = tls (call_machine c) ->
  (stack (call_machine b) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  mapped v = mapped u -> private_change (call_machine c) u v ->
  (forall p, (stack s + 8 <= p < stack (call_machine b) + 8)%Z -> bytes v p = bytes u p) ->
  (exists t, frame caller parent t /\ bytes t = bytes v /\ get_reg S64 RBP t = get_reg S64 RBP v) ->
  (SelectRuntime.metadata_kept w u v -> SelectRetained.demands w md K m ro v (with_store lf st) (get_reg S64 RBP v) skip ->
    SelectRetained.current_demands skip w md c next v K ro) -> SelectRetained.resident_with skip w md c next v /\ SelectLocalState.live w md c next v.
Proof.
  intros l next Valid Plain Keep Env Ready Path Step Chain Waiting Roots Slots Free Objects Bank Plan Ctx Framed Unique Point Head TLS
    Apart Map Private Same (t & Frame & SameBytes & SameBP) Finish.
  assert (BP : get_reg S64 RBP v = (stack parent - 8)%Z) by (rewrite <- SameBP; exact (proj1 Frame)).
  assert (Top : top_link (call_machine c) v = frame_link caller parent).
  { pose proof (frame_top _ _ _ Frame) as T. rewrite Framed in T. unfold top_link in *. now rewrite <- TLS,<- SameBytes. }
  assert (Pres : preservation w md c) by (exact (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready))).
  pose proof (private_metadata_by _ _ _ _ _ Pres Private) as Meta.
  pose proof (SelectRetained.waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Waiting eq_refl (SelectRetained.same_rows _ _) Meta Same) as Updated.
  pose proof (chain_links _ _ _ _ _ _ (SelectPoll.suspended_bytes _ _ _ _ _ _ _ Chain Same)) as Prefix.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & _ & BaseHead & _).
  assert (EqHead : top_link (call_machine b) (call_machine b) = top_link (call_machine c) (call_machine c)) by
    (unfold top_link in *; now rewrite Thread).
  rewrite EqHead in Prefix.
  destruct links as [|link tail]; [contradiction|]. destruct Updated as [Saved Rest].
  destruct Prefix as [Eq [_ Prefix]]. rewrite Head in Eq. subst link.
  assert (Base : SelectRest.linked_bp md (lf_fn lf) v (frame_link caller parent)).
  { intros p r P C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
    split; [exact Framed|unfold frame_link,at_slot; lia]. }
  assert (Init : SelectRuntime.local_requirements w md c).
  { destruct (BufferedAccess.public _ _ _ _ Ready) as (_ & _ & _ & _ & [G|[_ Body]]);
      [exact (PacketRoot.Generic.initial_locals _ _ _ G)|exact (BufferBody.local _ _ _ Body)]. }
  pose proof (SelectRest.resume_room w md c K m ro u lf pd cs _ _ _ _ _ pl caller
    Init (proj1 Objects) (balance_base w true _ _ _ _ Bank) Chain Waiting Plan Ctx) as Room.
  destruct (SelectRest.resume_local w md c next v K ro pd _ lf Point eq_refl eq_refl eq_refl
    Room (proj2 Objects) Base Saved) as (Live & Homes & Excluded).
  split; [|exact Live]. pose proof (proj1 Saved) as First.
  exists K,ro,arrays. split.
  - destruct (SelectRetained.retained_change_by _ _ _ _ _ _ _ _ _ Pres Roots Map Private). constructor; assumption.
  - split; [exact (conj Excluded Homes)|]. split; [|split].
    + apply (Finish Meta). intros n ptr Class Need Not Read off Low. cbn [lf_fn with_store lf_at lf_store] in Class,Need,Read,Low.
        rewrite <- (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        pose proof (Unique _ Class Not) as Old.
        rewrite (LocatedNeed.allocated_inventory (Abi.module_symbols md) (lf_fn lf)) in Class.
        rewrite BP. replace (stack parent - 8)%Z with (frame_link caller parent + cx_base (rc_cx caller))%Z by (unfold frame_link,at_slot; lia).
        pose proof (SelectLiveness.return_pointer_body md ge l next Valid Plain Keep Env Path Step lf pd eq_refl n Need Class Old) as ReadEq.
        unfold next in ReadEq. cbn [lf_store lc_frame with_store] in ReadEq. rewrite ReadEq in Read.
        exact (First _ _ Plan Ctx n ptr Class Need Old Read off Low).
    + unfold SelectRetained.caller_demands,next. cbn [lc_frame with_store lf_at].
      destruct (lf_at lf) as [|name pred|] eqn:E; [|now elim (Point _ _ eq_refl)|];
        exists tail; split; [exact Rest| |exact Rest|]; intros _ p q P Q; cbn [lc_frame lf_fn with_store] in P,Q;
        rewrite Plan in P; injection P as <-; rewrite Ctx in Q; injection Q as <-; rewrite Framed,Top; exact Prefix.
    + split; [exact (Slots (eq_trans Top (eq_sym Head)) Meta)|].
      exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Roots) Private)) Free).
Qed.
Definition adapter_return_roots b c s parent u v caller pl pd skip lf cs m fuel st fr K ro arrays links {prior : Memory.mem}
    valid plain reads env setup path :=
  return_access b c s parent u v caller pl pd skip lf cs m fuel st fr K ro arrays links (prior:=prior)
    valid plain reads env (BufferedAccess.prepared _ _ _ _ setup)
    (reached_body md ge c (mkLConfig fr ((lf,pd)::cs) prior fuel) valid plain reads env
      (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ setup)) path).
End File.
