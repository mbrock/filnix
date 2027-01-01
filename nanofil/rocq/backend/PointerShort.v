(** A short packet cannot supply all the arguments the callee expects.
    The adapter reaches the size reporter without entering the body. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice LibraryOffer JointInvariant JointFamilies SelectIndirectLink
  PointerChild PointerPath PointerRefusal Refusal GenericMiss.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide mark start first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Lemma path i p u j q D c how d a s cfg F :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  (List.length (site_args s) < List.length (Syntax.fn_params (call_function a)))%nat ->
  PointerPath.path files locate relocate j c q (call_machine a).
Proof.
  intros Ask Entry Short.
  pose proof (JointFamilies.bindings_before arms raw locate units relocate V providers library provide mark start first Gates) as Binding.
  destruct Gates as (Good & _ & _ & _ & _ & _ & _ & ([Pass _] & Local & _ & _ & Need) & _).
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof (PointerChild.sender raw locate units relocate V providers start first Binding _ _ _ _ Entry) as Ready.
  exact (PointerRefusal.short raw units V providers locate relocate library provide mark (JointFamilies.ptr arms) (JointFamilies.local arms)
    (JointFamilies.abort arms) Local Pass Need Good Linked Services _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Honest Ready Short).
Qed.
End Image.
End PrivateRoots.
