(** The loader identifies the provider of a [[getter]]. The waiting
    caller determines which result the provider must return. *)
From Backend Require ColdChosen ChosenCall.
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require BufferedOrigin BufferedGetter PacketRoot PacketTransfer BufferEntry SelectRetained PacketVisit ImageOrigin
  DirectManifest NextChoice BufferedVisit ImageGetter DirectProvider ColdVisit ImageCold.
From Backend Require JointFamilies JointInvariant PushPlan GetterState GetterMatch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Visit.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.

(** The getter saves the caller's binding. Its reply suffices to
    resume the caller even when the caller entered through an adapter. *)
Theorem chosen {loader} keep evidence : forall i D c how j q p x u n receive,
  getter_route files locate i j q n -> helper_form x = ins0 "call" [plt (getter_symbol (name_text n))] ->
  JointFamilies.Returns.requested raw V providers i D c how j n x u receive ->
  ChosenCall.offer_with (extra:=extra) (loader:=loader) keep raw locate units relocate V providers start first
    evidence i D j q how c p x u receive.
Proof.
  intros i D c how j q p x u n receive Route Form Request log rest v _ At Why _ _.
  exists receive,i,D,c,how. split; [|apply ChosenCall.keep; [intros; left; repeat split|now intros t Reply]].
  destruct Request as [Ordinary|[-> Buffered]].
  - eapply getter_call; eassumption.
  - eapply buffered_getter; eassumption.
Qed.

Definition offer_with {loader} := @chosen loader true.
End Visit.
End PrivateRoots.
