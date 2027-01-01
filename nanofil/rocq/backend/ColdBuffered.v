(** A fixed packet caller can visit a relocated table, free a pointer
    or call a named function. Each branch returns to the private
    stack with the same loader snapshot and framed history. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout SelectTerms SelectCrossEdge FunctionImage ImageViews SelectRouting.
From Backend Require ColdRows ColdChosen ColdRequest ColdCrossing ColdLinked ColdAlternative ColdReply
  ColdBufferedGetter Frozen ImageEnvironment DirectGetter DirectManifest NextChoice Joint JointFamilies
  JointCallProof BufferedOrigin LibraryOffer FixedActivation BufferedChildren BufferedChildDirect
  BufferedNamed BufferedFree JointReceipt JointPacketReceipt JointGetter JointStaying LiveReturn
  SendCut JointInvariant SelectRun.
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
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let ptr := JointFamilies.ptr arms.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let E := ColdLinked.framed extra L.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.
Let plain := DirectGetter.provided files locate relocate V.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.

(** The runtime supplies the frame only for a helper that returns.
    The grant inside the reply identifies the instruction and target. *)
Definition replies := forall i D c how,
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  BufferedOrigin.fixed_buffer c = true -> forall kind, kind = Joint.thunk \/ kind = Joint.redirect -> forall x,
  In x (SelectDriver.items (program (files i))) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = kind ->
  ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how kind x.

Theorem packet Linked Services :
  SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  replies -> ColdRows.packet (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first
    T data hs storage frames gs Linked Services.
Proof.
  intros Early Reply i D c how os A Entry Fixed Built a m Eq Policy.
  pose proof Early as (Good & Place & _ & Targets & Laws & Scan & Check & Calls & _ & Load & Runtime & _).
  pose proof Entry as (_ & _ & Source & Honest & _).
  destruct (FixedActivation.activation _ _ _ _ Source Fixed) as [_ [[Rules _] _]].
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  split.
  - exact (ColdBufferedGetter.row (extra:=extra) (pointer:=ptr) raw locate units relocate V providers start first
      T data hs storage frames gs Linked Services actual i D c how os a m Entry (Good i) Honest Test Rules Built Policy).
  - split.
    + exact (BufferedFree.row_effect raw locate units relocate V providers i D c E how Linked Honest Test os a m Built Eq (f_equal SelectRun.leaves Policy)).
    + assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
      { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
      assert (Exit : SendCut.ordinary_by raw V providers E actual).
      { intros frame prev j d child t Done. exact (Done eq_refl). }
      pose proof (ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual how) as Promote.
      refine (BufferedNamed.row_with (extra:=extra) (arms:=arms) (loader:=loader) raw locate units relocate V providers i D c how library provide marks start first
        actual Linked Services true (policy i D) E (fun _ => eq_refl) (ColdLinked.linked extra L) (fun _ _ _ _ _ _ h => h) Exit Promote actual
        (fun p n u accept => Promote c p _ u accept) Early
        (JointPacketReceipt.framed_with (extra:=extra) raw locate units relocate V providers library provide marks start first Good Calls) Pop
        (JointGetter.give_chosen (extra:=extra) raw units V providers locate relocate start first true actual)
        (JointStaying.Generic (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
        (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
        (JointReceipt.framed_with (extra:=extra) raw locate units relocate V providers start first)
        (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks start first Linked Services)
        (fun kind Which x Member Route => or_intror (Reply i D c how Entry Fixed kind Which x Member Route)) _ Entry Fixed os a m Built Eq Policy).
      intros _ Buffer. split.
      * exact (BufferedChildDirect.direct_with (extra:=extra) raw locate units relocate V providers start first Good Place Laws Check Runtime i D c how Buffer).
      * exact (BufferedChildren.push_with (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
          Calls Scan Good Load Laws Check Runtime i D c how Buffer).
Qed.
End Image.
