(** A matching tag lets the caller enter another file with arguments in registers. The callee must return
    to the address that the call saved. *)

From Backend Require ColdRequest PointerMode PointerEdge Rows.
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Amd64Word Amd64Machine Amd64Step Amd64File SelectRuntime
  SelectImport SelectRep SelectFile SelectCrossEdge FunctionImage ImageViews FileCuts Located OpenLocated
  SelectDriver SelectRouting.
From Backend Require DirectManifest NextChoice BufferedOrigin SelectRun LinkedIR ImagePolicy JointInvariant
  JointFamilies Joint LibraryOffer PointerCut BufferEntry SelectCrossProtect SelectStack Amd64Compiled Regs
  PointerOffer HitCursor FastEvent SelectFramedSafety ImageExtended.
From Backend Require SendCut FixedSender Indirect.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Context {loader : option ColdRequest.snapshot}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide mark start first.
Hypothesis Runtime : PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first.
Variable evidence : @SendCut.evidence count.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Variable how : BufferedOrigin.binding.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate start first evidence Linked Services i D how).
Variable result : FileCall.exit_contract.
Variable cut : nat -> bool.
Variable rep : function_call -> lconfig -> nat -> machine -> Prop.
Variable owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Let run B := SelectRun.tree (addr B) E pol owned result (env A) (layout_of (program A)) c cut rep.
Lemma transfer B k os x off l p u j q d site b xs ys F thread :
  A = B -> address_of (addr B) (S p) = k ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how ->
  FixedSender.ready w (program A) c how ->
  (owned = FileCall.owned \/ owned = BufferEntry.owned) ->
  stack u <= stack (call_machine c) ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> p = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some fast_line ->
  PointerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c site xs (lc_mem l) ->
  ImageExtended.body_edge files L i j -> foreign files locate relocate i fast_line u = Some (j,q) ->
  pushable files i p u -> unique_line files locate i (S p) ->
  limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) ->
  JointInvariant.checked raw locate V providers i u ->
  FastEvent.fast_ask_roots extra L w A (files j) c how site b xs ys (lc_mem l) p u F thread d q ->
  compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result site)) ->
  (forall t o z, SelectCrossProtect.slots_at (BufferedOrigin.lender c) t ->
    SelectFramedSafety.delivered_open_with E F (rebind w d) (env (files j)) (invoke b ys (lc_mem l) u k) k t o z ->
    LinkedIR.accepted E (env A) site xs (lc_mem l) (LinkedIR.observed (site_result site) o) z ->
    Joint.receipt (extra:=extra) raw V providers i D l site xs (LinkedIR.observed (site_result site) o) z ->
    ImagePolicy.prefix files locate relocate i c (S p) t ->
    exists next, open_lreachable E (env A) (layout_of (program A)) l next /\ run B (cut (S p)) next (S p) t) ->
  run B false l p u.
Proof.
  intros <- <- Entry Ready Kind Top Built Member On Eq At Cut Sent Edge Away Push Unique Floor Checked Ask Match Resume.
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & (tag & _ & _ & Pin & _) & _ & _ & _ &
    (_ & _ & _ & [Prov _] & Line & _ & Enter) & Guard & _).
  assert (Physical : JointInvariant.physical ptr raw locate relocate V providers i D j q how c p fast_line u).
  { split; [right|split; [intros n; discriminate|auto]]. exists os,x,off. cbn zeta.
    repeat first [assumption|split]. left. split; [reflexivity|]. split; [exact Checked|].
    exact (FastEvent.guard_no_jump _ _ _ Guard). }
  set (base := get_reg S64 RSI u) in *.
  assert (Allow : permitted owned (addr A) (layout_of (program A)) c l u fast_line).
  { pose proof Entry as (_ & _ & _ & Honest & _).
    pose proof (proj1 (linked_functions _ _ Honest _ _ Pin)) as Object.
    assert (Addr : effective_address (mkAddress RSI 0) u = base).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
    exists (Extra (Indirect (mkAddress RSI 0))). split; [reflexivity|]. intros addr len rights [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists (site_name site),(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    - change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (addr,len,rights)) in Write.
      destruct Push as (_ & Enough & _). pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
      rewrite wrap_small in Write by lia. injection Write as <- <- <-.
      destruct Prov as (_ & _ & Base & _ & Less & _). pose proof Enter as (_ & Low & _ & _ & _ & Lim & _).
      rewrite Base in Lim. rewrite Lim in Low. unfold invoke in Less,Low. cbn [call_machine] in Less,Low.
      rewrite SelectStack.pushed_stack in Less,Low by assumption.
      destruct Kind as [->| ->]; left; left; intuition lia. }
  assert (Leaves : SelectRun.leaves pol fast_line u = true).
  { change (ImagePolicy.leaves files locate relocate i fast_line u = true). unfold ImagePolicy.leaves. now rewrite Away. }
  pose proof (PointerOffer.offer_with (loader:=loader) raw locate units relocate V providers library provide mark start first Gates Runtime evidence OrdinaryExit i D c how j q l site b xs ys p u F thread d Cut Sent Edge
    Ready Ask Match Push Unique Floor) as Offer.
  eapply SelectRun.transfer; [exact Line|exact Allow|exact Leaves| |].
  - exact (PointerMode.send (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate start first evidence i D how _ _ _ _ _ j q Away Push Physical Offer).
  - intros t (Slots & o & z & Done & Accepted & Paid) Prefix. exact (Resume t o z Slots Done Accepted Paid Prefix).
Qed.
End Image.
