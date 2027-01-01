(** A translation unit can emit a function immediately or defer it
    until another item needs it. Both paths use the same function
    lowerer. Pending aliases contain only atoms, and data records
    contribute no executable operands. *)
From Stdlib Require Import List.
From Frontend Require Import CTypeAst CLower CKeys CTopKeys CGlobalTerms CGlobalCode.

Lemma pending_alias : aliases_obey code.
Proof. intros n l t k loc. unfold make_pending_alias. cbn [code]. assemble. Qed.

Lemma weak_alias a env i e : weak_alias_item a env = TOk (i,e) -> code i.
Proof. apply weak_item. exact pending_alias. Qed.

Section Functions.
Hypothesis Func : functions_obey code.

Lemma top fuel opts ext it env lg xs e g :
  top_item_f fuel opts ext it env lg = TOk (xs,e,g) -> Forall code xs.
Proof. apply top_items; [exact pending_alias|exact Func]. Qed.

Lemma used opts fs env lg xs e g : Forall code fs ->
  with_used_inlines opts fs env lg = TOk (xs,e,g) -> Forall code xs.
Proof. apply used_items; [intros; exact I|exact Func]. Qed.
End Functions.
