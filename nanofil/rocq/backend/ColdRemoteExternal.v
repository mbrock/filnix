(** A variadic caller can send its converted arguments to a compiled
    function in another file. The caller keeps its original packet
    while the callee returns a receipt for the loader's frame. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdNestedRows ColdChosen ColdCrossing ColdRequest ColdLinked RemoteExternal
  DirectManifest NextChoice JointFamilies JointReceipt SendCut LiveReturn BufferedChildDirect
  BufferedOrigin Ownership Frozen ImageEnvironment LibraryOffer.

Section Image.
Context {extra : list Values.ptr} {count : nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let E := ColdLinked.framed extra L.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let ptr := JointFamilies.ptr arms.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.

Theorem external Linked Services provide marks :
  SendCut.named_with (extra:=extra) (arms:=arms) (loader:=loader) raw V providers locate units relocate library provide marks start first ->
  ColdNestedRows.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library start first T data hs storage frames gs Linked Services.
Proof.
  intros Named i D c ys incoming K flags words ctx.
  pose proof Named as (_ & _ & _ & Targets & _ & _ & Check & _).
  assert (Direct : BufferedChildDirect.targets raw V providers first i).
  { intros j site b q Outside Route. exact (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)). }
  assert (Pop : JointFamilies.Pop (extra:=extra) raw V providers).
  { intros j d b l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers j d b l site xs o t Targets). }
  assert (Exit : SendCut.ordinary_by raw V providers E actual).
  { intros frame prev j d child t Done. exact (Done eq_refl). }
  exact (RemoteExternal.row_with (extra:=extra) (arms:=arms) (loader:=loader) raw locate units relocate V providers i D c ys incoming
    library start first actual Linked Services Direct Pop true (policy i D) E (fun _ => eq_refl) (ColdLinked.linked extra L) Exit
    (ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual
      (BufferedOrigin.packet ys (call_arguments c)))
    (SendCut.named_image_with (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first Named)
    (JointReceipt.framed_with (extra:=extra) raw locate units relocate V providers start first) K flags words ctx).
Qed.
End Image.
