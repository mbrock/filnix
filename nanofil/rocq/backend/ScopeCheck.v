(** The image and direct prefix proofs both identify which files a
    run visits. Each proof supplies compilation evidence for every
    file that receives a call, even in a partially checked image. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require Import ImageExtended.
From Backend Require ImageHistory ImagePoint DirectPrefix DirectHistory.
From Backend Require BufferEntry Amd64ByteOpenLookup Amd64WordFile.
From Backend Require BufferedOrigin BufferedEvent LinkedIR ImageViews PacketRoot FastEvent.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Accounts.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.
Hypothesis Good : forall i, scope i = true -> built (files i).
Lemma image_scope :
  (forall log i p u, reaches files locate relocate start first log i p u ->
    ImageHistory.stack files locate units relocate V L start first
      (ImagePoint.scoped_point files locate units relocate V L first scope) log i p u) ->
  built_at_calls files locate units relocate V L start first.
Proof.
  intros Prefix log i p u rest D c Run Why. specialize (Prefix _ _ _ _ Run).
  inversion Prefix as [???? _ Cover _]; subst. apply Good. exact (proj1 (Cover _ _ _ _ Why)).
Qed.
Lemma direct_scope sites :
  (forall log i p u, reaches files locate relocate start first log i p u ->
    DirectHistory.stack files locate units relocate V L start first
      (DirectPrefix.holds files locate units relocate V L start first scope sites) log i p u) ->
  built_at_calls files locate units relocate V L start first.
Proof.
  intros Prefix log i p u rest D c Run Why. specialize (Prefix _ _ _ _ Run).
  inversion Prefix as [???? _ Cover _]; subst. apply Good.
  destruct (Cover _ _ _ _ Why) as [(_ & Here & _)|[Bad _]]; [exact Here|contradiction].
Qed.
End Accounts.
