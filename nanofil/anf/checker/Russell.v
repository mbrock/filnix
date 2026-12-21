(** This file proves the two facts behind the course's chapter
    [The letter](https://filnix.org/course/the-letter/). The first is
    Russell's discovery that some descriptions of a class describe
    nothing. The second is what his repair, sorting things into
    [[type|types]], does for the proof checker of [Checker.v]: a proof
    cannot be used on itself.

    The story tells the first fact with catalogues. Some catalogues list
    themselves and some do not, and somebody asks for the catalogue of
    exactly those that do not. *)

From Stdlib Require Import String List Bool.
From Checker Require Import Checker.

(** ## The catalogue nobody can write

    A shelf is any collection of catalogues with a relation [lists] that
    says which catalogue lists which. Nothing else is assumed about it,
    so the theorems hold for a shelf of six and for an endless one. *)

(** No catalogue on the shelf lists exactly the ones that do not list
    themselves. The proof asks the one question that matters, whether
    that catalogue lists itself. *)
Theorem no_such_catalogue (shelf : Type) (lists : shelf -> shelf -> Prop) :
  ~ exists r, forall c, lists r c <-> ~ lists c c.
Proof.
  intros [r H]. specialize (H r).
  assert (no : ~ lists r r) by (intros yes; exact (proj1 H yes yes)).
  exact (no (proj2 H no)).
Qed.

(** When the shelf is written as a table of ticks, every row differs from
    the flipped diagonal, and it differs at its own column. *)
Theorem every_row_differs_at_itself (shelf : Type) (ticked : shelf -> shelf -> bool) :
  forall r, ticked r r <> negb (ticked r r).
Proof. intros r. destruct (ticked r r); discriminate. Qed.

(** ## The repair

    In the checker of the page Is it proved? every assumption has a
    statement for its type. To use [x] on itself, [x] would have to prove
    both A → B and A, and no statement contains itself. *)

(** An implication is never its own premise. *)
Lemma no_statement_contains_itself A B : Imp A B <> A.
Proof.
  revert B. induction A as [a | A1 IH1 A2 _]; intros B H; [discriminate H|].
  injection H as H _. exact (IH1 _ H).
Qed.

(** The careful checker rejects every use of an assumption on itself. *)
Theorem no_use_on_itself G x : check true G (Use (Var x) (Var x)) = None.
Proof.
  simpl. destruct (assumed x G) as [[a | A B]|]; try reflexivity.
  destruct (same (A) (Imp A B)) eqn:E; [|reflexivity].
  apply same_is_equal in E. destruct (no_statement_contains_itself A B (eq_sym E)).
Qed.
