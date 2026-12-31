(** A getter borrows the current frame. A return restores a suspended
    frame. In both cases we recover the same evidence about imported
    objects and space for locals that we had at entry. *)
From Stdlib Require Import List.
From Stdlib Require Fin.
From Backend Require Import SelectRuntime SelectTerms SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectInventory.
Section Image.
Context {count : nat} (files : Fin.t count -> file) (V : @views count).

Lemma carried locate units relocate L start first log rest j i D c how :
  ready (at_file V start) (program (files start)) first -> globals files V (call_memory first) ->
  explains_extended files locate units relocate V L start first log rest j i D c how ->
  entry_facts files V i c /\ Forall (fun pair => entry_facts files V (owner (fst pair)) (parent (fst pair))) rest.
Proof.
  intros Ready Init Why. induction Why.
  - split; [split; [|exact Init]|constructor].
    apply room_of_requirements with (D:=registered_frame (at_file V start)). exact (initial_locals _ _ _ Ready).
  - split; [apply H2|constructor; apply IHWhy].
  - split; [apply H2|constructor; apply IHWhy].
  - split; [apply H3|constructor; apply IHWhy].
  - split; [apply IHWhy|constructor; apply IHWhy].
  - destruct IHWhy as [_ Tail]. inversion Tail; subst; auto.
  - split; [apply H0|constructor; apply IHWhy].
  - split; [apply H0|constructor; apply IHWhy].
  - split; [apply IHWhy|constructor; apply IHWhy].
  - split; [apply H0|constructor; apply IHWhy].
  - split; [apply IHWhy|constructor; apply IHWhy].
Qed.

Lemma pending i D c : globals files V (call_memory c) ->
  DirectInventory.pending (active_world V i D) (program (files i)) c.
Proof. intros G n g flag Value No Row _ _. exact (G i n g flag Value No Row). Qed.
End Image.
