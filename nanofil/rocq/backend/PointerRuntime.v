(** A registration alone does not put the saved bytes on the stack.
    The child's history connects them to the reserve at program entry.
    The same argument covers an ordinary call and a converted packet. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Values.
From Backend Require Import Amd64ProcedureLoop SelectTerms SelectRuntime SelectImport
  SelectCrossEdge FunctionImage ImageViews.
From Backend Require DirectManifest NextChoice NativeEntry Indirect LinkedStack.

Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat)
  (relocate:id -> string -> option Z) (V : @views count) (providers:list (name * id))
  (start:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).

Definition reached_with {loader} := forall i j q D d child F thread how,
  let w := active_world V i D in honest w (rt (files i)) ->
  label_pc (code (files j)) (call_label child) = Some q ->
  (registered_at w thread child F d \/ registered_generic w thread child F d) ->
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child how ->
  honest (active_world V j d) (rt (files j)).
Definition reached := @reached_with None.

Lemma legacy : Indirect.child_runtime raw V providers -> reached.
Proof. intros H i j q D d child F thread how w Parent Pc Reg _. exact (H i j q D d child F thread Parent Pc Reg). Qed.

Lemma on_stack_with {loader} : LinkedStack.on_stack raw V providers start first -> reached_with (loader:=loader).
Proof.
  intros H i j q D d child F thread how w _ _ _ Called. apply H.
  exact (LinkedStack.reached_with (extra:=extra) raw units V providers locate relocate start first j d child how Called).
Qed.
Definition on_stack := @on_stack_with None.
End Image.
