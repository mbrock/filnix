(** Cancellation can bring operands from earlier definitions into the
    current instruction. We track those operands in the arithmetic and
    comparison tables. Offset keys only guide lookups and never become
    operands themselves. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition main d := match d with
  | DefCmp _ ck a b => clean ck /\ clean a /\ clean b
  | DefNot b => clean b | DefNarrow _ => True end.
Definition arith (p : term * term * term * term) := clean (snd (fst p)) /\ clean (snd p).
Definition facts d := table main (sd_main d) /\ table arith (sd_arith d).
Definition names := Forall (fun p : term * term => clean (snd p)).
Definition booleans := table names.
Definition simplified_ok r := match r with SimpVal v => clean v | SimpOp o xs => clean o /\ Forall clean xs end.

Ltac branches := repeat match goal with
  | |- success _ (if ?b then _ else _) => destruct b
  | |- success _ (match ?x with _ => _ end) => destruct x
  end.
Lemma identity op k args bs : Forall clean args -> success simplified_ok (apply_identity op k args bs).
Proof.
  intro H. destruct op, args as [|x [|y [|]]]; try exact I. unpack. cbn [apply_identity].
  destruct (const_int y); [|destruct (tmp_name x) as [|? [|]], (tmp_name y) as [|? [|]]];
    branches; cbn [success simplified_ok]; assemble.
Qed.
Lemma both k ao a b op bo c d : clean a -> clean b -> clean c -> clean d ->
  success simplified_ok (cancel_pair k ao a b op bo c d).
Proof. intros. unfold cancel_pair. branches; cbn [success simplified_ok]; assemble. Qed.

Ltac lookup_arith A :=
  let E := fresh in let X := fresh in let Y := fresh in
  destruct (nm_find _ (sd_arith _)) as [[[[? ?] ?] ?]|] eqn:E;
  [destruct (A _ _ E) as [X Y]; cbn [fst snd] in X,Y|].
Lemma lhs k ao a b op y defs : table arith (sd_arith defs) -> clean a -> clean b ->
  success simplified_ok (cancel_left k ao a b op y defs).
Proof.
  intros A X Y. unfold cancel_left. repeat match goal with |- success _ (if ?u then _ else _) => destruct u; [first [exact X|exact Y]|] end.
  destruct (const_int b), (const_int y).
  { branches; cbn [success simplified_ok]; assemble. }
  all: destruct (tmp_name y) as [|t [|]]; try exact I; lookup_arith A; try exact I;
       destruct (term_eqb _ _); [now apply both|exact I].
Qed.
Lemma rhs op x bo a b : clean a -> clean b -> success simplified_ok (cancel_right op x bo a b).
Proof. intros. unfold cancel_right. branches; cbn [success simplified_ok]; assemble. Qed.

Lemma cancel k op args defs : table arith (sd_arith defs) -> success simplified_ok (cancel_arith k op args defs).
Proof.
  intros A. unfold cancel_arith. destruct (negb _); [exact I|]. destruct (negb _); [exact I|].
  destruct args as [|x [|y [|]]]; try exact I.
  match goal with |- success _ (match ?l with _ => _ end) => assert (L : success simplified_ok l); [|destruct l; [exact L|]] end.
  - destruct (tmp_name x) as [|t [|]]; try exact I. lookup_arith A; [|exact I]. destruct (term_eqb _ _); [now apply lhs|exact I].
  - destruct (is_int_class _); [|exact I]. destruct (tmp_name y) as [|t [|]]; try exact I.
    lookup_arith A; [|exact I]. destruct (term_eqb _ _); [now apply rhs|exact I].
Qed.
Lemma compare_args c ck args defs : table arith (sd_arith defs) -> success (Forall clean) (cancel_cmp c ck args defs).
Proof.
  intro A. unfold cancel_cmp. destruct (negb _); [exact I|]. destruct args as [|x [|y [|]]]; try exact I.
  destruct (tmp_name x) as [|a [|]], (tmp_name y) as [|b [|]]; try exact I.
  lookup_arith A; [|exact I]. clear H. lookup_arith A; [|exact I]. branches; cbn [success]; assemble.
Qed.
