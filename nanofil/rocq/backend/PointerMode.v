(** A function pointer can cross a file boundary after the caller
    has read a relocated table. The call must extend that same
    history. The loader also lets the caller request a table later. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Values.
From Backend Require Import FileCuts SelectTerms SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdChosen ColdRequest DirectManifest JointInvariant JointPolicy NextChoice SendCut PointerEdge.

Section Image.
Context {extra : list ptr} {count : nat} {loader : option ColdRequest.snapshot}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable pointer : JointInvariant.test count.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Definition policy i D := match loader with
  | None => JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers root first evidence i D
  | Some (ColdRequest.Snapshot T data hs s frames gs) =>
      ColdChosen.policy (extra:=extra) raw locate units relocate V providers root first T data hs s frames gs i D pointer evidence
  end.
Definition mode linked (services : direct_services files locate V) i D how :=
  JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) linked (services i).

(** Both policies choose the same suspension. The loader also keeps
    the proof that this child received the caller's arguments. *)
Lemma send i D how c p x u accept j q :
  foreign files locate relocate i x u = Some (j,q) -> pushable files i p u ->
  JointInvariant.physical pointer raw locate relocate V providers i D j q how c p x u ->
  PointerEdge.offer (extra:=extra) (loader:=loader) raw locate units relocate V providers root first evidence i D j q how c p x u accept ->
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how (policy i D) c p x u accept.
Proof.
  intros Away Push Physical Offer. unfold policy. destruct loader as [[T data hs s frames gs]|].
  - left. right. exists j,q. split; [exact Away|]. split; [exact Push|]. left. now split.
  - left. right. exists j,q. split; [exact Away|]. split; [exact Push|]. split; [exact Physical|].
    intros log rest v Cross Line Why Entry Prefix.
    destruct (Offer log rest v Cross Line Why Entry Prefix) as (r & who & d & child & how' & Next & _ & Resume).
    exists r,who,d,child,how'. now split.
Qed.
End Image.
