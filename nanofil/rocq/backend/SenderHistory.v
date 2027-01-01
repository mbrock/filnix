(** A variadic function that received a converted packet may send another
    packet itself. To justify the second packet, we must know that the
    sender still has the stack limit and the loader's data that the first
    call of the image had. The record of a running function does not say
    so for the callers that wait beneath it. In this file we carry the fact
    through every call and every return, so that each waiting caller has it. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Values Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64File SelectTerms SelectRep SelectRuntime SelectContext
  SelectIndirectLink SelectRetained SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin BufferedEvent FastEvent GenericMiss Refusal DirectInventory ViewTransport
  SelectLibrary LinkedIR.
Import ListNotations.
Section Image.
Context {count : nat} (files : Fin.t count -> file) (V : @views count) (first : function_call).

(** ## One call

    The limit and the metadata belong to the image and not to one file. We
    therefore state the fact for every file at once. A call copies the limit
    and leaves the metadata alone, whichever convention it uses. *)
Definition anchored c := forall i D, DirectInventory.anchor (active_world V i D) first c.

Lemma down i D parent child : anchored parent ->
  limit (call_machine child) = limit (call_machine parent) ->
  metadata_kept (active_world V i D) (call_machine parent) (call_machine child) -> anchored child.
Proof.
  intros Old Limit Meta j E. destruct (Old j E) as [Lim Keep]. split; [congruence|]. intros x X.
  specialize (Keep x X). specialize (Meta x (ViewTransport.meta V D j i x X)).
  destruct Keep,Meta. split; congruence.
Qed.
Lemma named i D parent F child : anchored parent -> outer F = call_machine parent ->
  entered F (active_world V i D) child -> anchored child.
Proof.
  intros Old Base (_ & _ & _ & _ & _ & Limit & _ & _ & State & _). rewrite Base in Limit.
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta. exact (down i D _ _ Old Limit Meta).
Qed.
Lemma packet i D parent F child args : anchored parent -> outer F = call_machine parent ->
  entered_generic F (active_world V i D) child args -> anchored child.
Proof.
  intros Old Base (_ & _ & _ & _ & Limit & _ & _ & State & _). rewrite Base in Limit.
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta. exact (down i D _ _ Old Limit Meta).
Qed.

(** ## Every waiting caller

    A return restores the caller that waited, so the history must keep the
    fact for the whole stack and not only for the running function. *)
Theorem carried_with {loader} {extra : list Values.ptr} locate units relocate L start log rest j i D c how :
  explains_with (loader:=loader) (extra:=extra) files locate units relocate V L start first log rest j i D c how ->
  anchored c /\ Forall (fun pair => anchored (parent (fst pair))) rest.
Proof.
  intro Why. induction Why.
  { split; [|constructor]. intros k E. split; [reflexivity|]. intros x _. split; reflexivity. }
  5: { destruct IHWhy as [_ Tail]. inversion Tail; subst. split; assumption. }
  all: destruct IHWhy as [Here Tail]; split; [|constructor; assumption]; try exact Here.
  - match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & (_ & _ & Base & _) & _) end.
    exact (named _ _ _ _ _ Here Base Enter).
  - match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [(_ & _ & _ & _ & _ & _ & _ & Enter & (_ & _ & Base & _)) _] end.
    exact (named _ _ _ _ _ Here Base Enter).
  - match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Base & _) & Enter & _) end.
    exact (packet _ _ _ _ _ _ Here Base Enter).
  - match goal with H : @FastEvent.fast_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask] end.
    destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & [(_ & _ & Base & _) _] & _ & _ & Enter) & _).
    exact (named _ _ _ _ _ Here Base Enter).
  - match goal with H : GenericMiss.miss_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (raw & site & cfg & F & ys & words & fr & X & _ & -> & _) end.
    destruct X as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & Enter & _).
    exact (packet _ _ _ F raw _ Here Base Enter).
  - match goal with H : @BufferedEvent.buffered_call_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as
      [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask|? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask|
       ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Ask] end.
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & [(_ & _ & Base & _) _] & _).
      exact (named _ _ _ _ _ Here Base Enter).
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Enter & [(_ & _ & Base & _) _] & _).
      exact (named _ _ _ _ _ Here Base Enter).
    + destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & Enter & _).
      exact (packet _ _ _ _ _ _ Here Base Enter).
Qed.
Definition carried {extra} := @carried_with None extra.
End Image.
