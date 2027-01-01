(** A getter borrows the current frame. A return restores a suspended
    frame. In both cases we recover the same evidence about imported
    objects and space for locals that we had at entry. *)
From Stdlib Require Import List.
From Stdlib Require Fin.
From Backend Require FixedActivation.
From Backend Require Import SelectRuntime SelectTerms SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectInventory BufferedOrigin.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat} (files : Fin.t count -> file) (V : @views count).

Local Lemma carried_by {loader} locate units relocate L start first log rest j i D c how
    (P : Fin.t count -> function_call -> BufferedOrigin.binding -> Prop) :
  (forall k x b, entry_account files V L first k x b -> P k x b) ->
  P start first BufferedOrigin.ordinary ->
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest j i D c how ->
  P i c how /\ Forall (fun pair => P (owner (fst pair)) (parent (fst pair)) (snd pair)) rest.
Proof.
  intros Project Root Why. induction Why.
  { split; [exact Root|constructor]. }
  all: try match goal with H : child_account _ _ _ _ _ _ _ _ |- _ => apply child_facts in H as [? _] end.
  all: try solve [split; [first [apply Project; assumption | apply IHWhy]|constructor; apply IHWhy]].
  destruct IHWhy as [_ Tail]. inversion Tail; subst; auto.
Qed.

(** Each saved call keeps its own binding. Returning restores the
    original account even when the callee used a different convention. *)
Lemma carried {loader} locate units relocate L start first log rest j i D c how :
  entry_account files V L first start first BufferedOrigin.ordinary ->
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest j i D c how ->
  entry_account files V L first i c how /\ Forall (fun pair =>
    entry_account files V L first (owner (fst pair)) (parent (fst pair)) (snd pair)) rest.
Proof. exact (carried_by locate units relocate L start first log rest j i D c how
  (entry_account files V L first) (fun _ _ _ H => H)). Qed.

(** An ordinary root already supplies the space for its own file.
    Projecting just these facts does not require a larger root reserve. *)
Lemma facts {loader} locate units relocate L start first log rest j i D c how :
  FixedActivation.admission (at_file V start) (files start) first -> globals files V (call_memory first) ->
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest j i D c how ->
  entry_facts files V i c.
Proof.
  intros Ready Init Why. refine (proj1 (carried_by locate units relocate L start first log rest j i D c how
    (fun k x _ => entry_facts files V k x) (fun _ _ _ H => proj1 H) _ Why)).
  split; [|exact Init]. apply room_of_requirements with (D:=registered_frame (at_file V start)).
  exact (FixedActivation.locals _ _ _ Ready).
Qed.

Lemma pending i D c : globals files V (call_memory c) ->
  DirectInventory.pending (active_world V i D) (program (files i)) c.
Proof. intros G n g flag Value No Row _ _. exact (G i n g flag Value No Row). Qed.
End Image.
End PrivateRoots.
