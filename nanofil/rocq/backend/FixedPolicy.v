(** A snapshot adds the table service to the ordinary requests. The
    caller then saves the chosen frame and receives a framed effect. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values.
From Backend Require Import SelectCrossEdge ImageViews Gimso.
From Backend Require OpenIR LinkedIR ColdLinked ColdRequest ColdChosen ColdProduce
  ChosenCall JointPolicy JointInvariant SendCut LibraryMixed ColdReplyFixed.
Definition keep (loader : option ColdRequest.snapshot) := match loader with Some _ => true | None => false end.
Definition effect loader extra L := if keep loader then ColdLinked.framed extra L else LinkedIR.E_link_roots extra L.
Definition leaf loader extra := if keep loader then ColdProduce.leaf extra else OpenIR.E_roots extra.
Lemma erase loader extra L : LinkedIR.includes (effect loader extra L) (LinkedIR.E_link_roots extra L).
Proof. destruct loader; [apply ColdLinked.linked|intros ? ? ? ? ? ? H; exact H]. Qed.
Lemma bridge loader extra L : LibraryMixed.bridge (extra:=extra) L (leaf loader extra) (effect loader extra L).
Proof. destruct loader; [apply ColdReplyFixed.bridge|apply LibraryMixed.ordinary]. Qed.
Section Send.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable loader : option ColdRequest.snapshot.
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable pointer : JointInvariant.test count.
Variable evidence : @SendCut.evidence count.
Definition policy := match loader with
  | None => JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D
  | Some (ColdRequest.Snapshot t d h s f g) => ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first t d h s f g i D pointer evidence
  end.
Lemma previous how c p x u accept :
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) (keep loader) pointer raw locate units relocate V providers start first evidence i D) c p x u accept ->
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how policy c p x u accept.
Proof. unfold policy. destruct loader as [[]|]; [apply ColdChosen.previous|exact (fun H => H)]. Qed.
End Send.
