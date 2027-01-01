(** A getter suspends its caller without replacing the current record.
    A return restores the previous [[frame]], so the history must also
    retain the stack mapping of each suspended parent.
    No top-level theorem uses this history proof yet. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Values Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64File SelectTerms SelectRep SelectRuntime SelectContext
  SelectIndirectLink SelectRetained SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent FastEvent GenericMiss Refusal Amd64AuditWorld PacketRoot
  SelectCrossMap SelectLibrary LinkedIR.
From Backend Require Import BackingStep.
Import ListNotations.
Section Image.
Context {count : nat} (files : Fin.t count -> file) (V : @views count).

(** The initial mapping suffices for the entire call history. *)
Theorem carried_with {loader} {extra : list Values.ptr} locate units relocate L start first log rest j i D c how :
  stack_backed first ->
  explains_with (loader:=loader) (extra:=extra) files locate units relocate V L start first log rest j i D c how ->
  stack_backed c /\ Forall (fun pair => stack_backed (parent (fst pair))) rest.
Proof.
  intros Init Why. induction Why.
  - split; [exact Init|constructor].
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & Src & _) end.
    exact (push_fixed _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [(_ & _ & _ & _ & _ & _ & _ & Enter & Src) _] end.
    exact (push_fixed _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Src & Enter & _) end.
    exact (push_named _ _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [exact Here|constructor; assumption].
  - destruct IHWhy as [_ Tail]. inversion Tail; subst. split; assumption.
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : @FastEvent.fast_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask] end.
    destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Src & _ & _ & Enter) & _).
    exact (push_fast _ _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : GenericMiss.miss_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (raw & site & cfg & F & ys & words & fr & X & _ & -> & _) end.
    destruct X as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & Src & Enter & _).
    exact (BackingStep.push _ _ _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [exact Here|constructor; assumption].
  - destruct IHWhy as [Here Tail]. split; [|constructor; assumption].
    match goal with H : @BufferedEvent.buffered_call_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as
      [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask|? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask|
       ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask] end.
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & Src & _).
      exact (push_fast _ _ _ _ _ _ Here Src Enter).
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Enter & Src & _).
      exact (push_fast _ _ _ _ _ _ Here Src Enter).
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Src & Enter & _).
      exact (BackingStep.push _ _ _ _ _ _ _ Here Src Enter).
  - destruct IHWhy as [Here Tail]. split; [exact Here|constructor; assumption].
  - destruct IHWhy as [Here Tail]. split; [exact Here|constructor; assumption].
Qed.
Definition carried {extra} := @carried_with None extra.
End Image.
