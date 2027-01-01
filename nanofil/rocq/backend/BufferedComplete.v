(** A fixed adapter can call another file before its own return. We
    prove the child entries first so that a named call can use them
    without assuming the cursor that we are building. *)
From Backend Require JointFamilies JointCallProof BufferedOrigin LibraryOffer Rows FixedActivation
  BufferedBridge BufferedChildren BufferedNamed BufferedFree BufferedGetterRow JointReceipt
  JointPacketReceipt GetterVisit JointStaying LiveReturn SendCut PushPlan BufferedRestart JointInvariant SelectRun.
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout SelectTerms SelectCrossEdge FunctionImage ImageViews SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let pointer := JointFamilies.ptr arms.
(** Named calls enter their children with ordinary bindings. A getter
    visits a different file without entering a child, so it needs only
    permission to send the same request under the new policy. *)
Theorem external linked services evidence :
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  SendCut.ordinary (extra:=extra) raw V providers evidence ->
  (forall i D how c p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
    JointInvariant.request (extra:=extra) pointer raw locate units relocate V providers start first i D how c p line u accept ->
    SelectRun.request (policy_of (SendCut.mode (extra:=extra) raw V providers pointer locate units relocate start first evidence linked services i D how)) c p line u accept) ->
  BufferedRestart.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services evidence.
Proof.
  intros Early Ordinary Getter.
  pose proof Early as (Good & Place & _ & Targets & Laws & Scan & Check & Calls & _ & Load & Runtime & _).
  pose proof (BufferedChildren.children (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Calls Scan Good Place Load Laws Check Runtime) as Children.
  intros i D c how os A Entry Fixed Built a m Eq Policy.
  pose proof Entry as (_ & _ & Source & Honest & _).
  destruct (FixedActivation.activation _ _ _ _ Source Fixed) as [_ [[Rules _] _]].
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  pose proof (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first) as Offer.
  split.
  - exact (BufferedGetterRow.row_by (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first linked services
      i D c how os a m evidence (Getter i D how c) (provide i) Offer (Good i) Honest Test Rules Built Policy).
  - split.
    + exact (BufferedFree.row_by (extra:=extra) raw locate units relocate V providers i D c how linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy)).
    + assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
      { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
      exact (BufferedNamed.row (extra:=extra) (arms:=arms) raw locate units relocate V providers i D c how library provide marks start first
        evidence Ordinary linked services (Getter i D how c) Early
        (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Calls) Pop Offer
        (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first linked services)
        (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
        (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first)
        (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first linked services)
        Children Entry Fixed os a m Built Eq Policy).
Qed.
Theorem fixed :
  JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  (forall linked services, Rows.buffered (extra:=extra) pointer raw locate units relocate V providers start first linked services (JointFamilies.dyn arms)) ->
  JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first.
Proof.
  intros Early Dynamic.
  pose proof Early as (Good & Place & _ & _ & Laws & Scan & Check & (Calls & _) & Grants & Load & Runtime & Supply & _ & Free & _).
  refine (BufferedBridge.inputs (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Good (proj1 Calls) Grants Supply Free Dynamic _ _).
  - intros linked services. exact (external linked services (PushPlan.actual (extra:=extra) raw V providers)
      (SendCut.named_before (extra:=extra) (arms:=arms) raw V providers _ _ _ _ _ _ _ _ Early)
      (fun _ _ _ _ _ _ proof => proof) (fun _ _ _ _ _ _ _ _ request => request)).
  - exact (BufferedChildren.children (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      Calls Scan Good Place Load Laws Check Runtime).
Qed.
End Image.
