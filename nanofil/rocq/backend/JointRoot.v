(** The loader reserves space for local objects only when some function
    declares one. We show that each file that needs this space can use
    the reservation, even if the first function has no local objects. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require FixedActivation.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint Ownership EntryCarry SelectInvoke.
Import ListNotations.
Section Root.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Reserve : Joint.LocalRoot raw V providers start first.
Lemma local_file i f : In (IFunc f) (program (files i)) -> local_objects f <> [] -> Joint.locals raw V providers = true.
Proof.
  intros Member Has. apply existsb_exists. exists i. split; [apply Ownership.full|].
  apply existsb_exists. exists (IFunc f). split; [exact Member|].
  cbn. unfold SelectInvoke.no_local_objects. destruct (local_objects f); [contradiction|reflexivity].
Qed.
Lemma laws i : view_laws files V i.
Proof.
  split; intros [f [Member Has]]; destruct (Reserve (local_file i f Member Has)) as [Every _];
    destruct (Every i) as [High Stable]; [apply High|apply Stable]; now exists f.
Qed.
Lemma root : FixedActivation.admission (at_file V start) (files start) first -> globals files V (call_memory first) ->
  entry_account files V L first start first BufferedOrigin.ordinary.
Proof.
  intros Ready Rows. split.
  - split; [|exact Rows]. exact (room_of_requirements files V start (registered_frame (at_file V start)) first (FixedActivation.locals _ _ _ Ready)).
  - intro Need. assert (Local : Joint.locals raw V providers = true).
    { clear Reserve Ready. induction Need as [i f Member Has|i j Edge Need IH]; [exact (local_file i f Member Has)|exact IH]. }
    destruct (Reserve Local) as (_ & Space & Ids & Sources). exact (conj Space (conj Sources (conj Ids I))).
Qed.
End Root.
