(** A fixed adapter can call another file before its own return. We
    prove the child entries first so that a named call can use them
    without assuming the cursor that we are building. *)
From Backend Require JointFamilies JointCallProof BufferedOrigin LibraryOffer Rows FixedActivation
  BufferedBridge BufferedChildren BufferedNamed BufferedFree BufferedGetterRow JointReceipt
  JointPacketReceipt GetterVisit JointStaying LiveReturn.
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews.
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
Theorem fixed :
  JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  (forall linked services, Rows.buffered (extra:=extra) pointer raw locate units relocate V providers start first linked services (JointFamilies.dyn arms)) ->
  JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first.
Proof.
  intros Early Dynamic.
  pose proof Early as (Good & Place & _ & Targets & Laws & Scan & Check & (Calls & _) & Grants & Load & Runtime & Supply & _ & Free & _).
  pose proof (BufferedChildren.children (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Calls Scan Good Place Load Laws Check Runtime) as Children.
  refine (BufferedBridge.inputs (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
    Good (proj1 Calls) Grants Supply Free Dynamic _ Children).
  intros linked services i D c how os A Entry Fixed Built a m Eq Policy.
  pose proof Entry as (_ & _ & Source & Honest & _).
  destruct (FixedActivation.activation _ _ _ _ Source Fixed) as [_ [[Rules _] _]].
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  pose proof (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first) as Offer.
  split.
  - exact (BufferedGetterRow.row (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first linked services
      i D c how os a m (provide i) Offer (Good i) Honest Test Rules Built Policy).
  - split.
    + exact (BufferedFree.row_by (extra:=extra) raw locate units relocate V providers i D c how linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy)).
    + assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
      { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
      exact (BufferedNamed.row (extra:=extra) (arms:=arms) raw locate units relocate V providers i D c how library provide marks start first linked services Early
        (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Calls) Pop Offer
        (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first linked services)
        (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
        (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first)
        (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first linked services)
        Children Entry Fixed os a m Built Eq Policy).
Qed.
End Image.
