(** This file is a complete proof checker for a logic whose only
    connective is "if", together with the proof that the checker can be
    trusted. A proof is a small program, a statement is its type, and
    [check] works out which statement a proof proves. The page
    [Is it proved?](https://filnix.org/course/is-it-proved/) runs this
    same [check], compiled to WebAssembly by CertiRocq and SfiWasm.v.

    The checker takes a switch. With the switch on it compares every
    argument with what the function asked for, and [careful_is_sound]
    says that whatever it accepts is true. With the switch off it skips
    that one comparison, and [careless_proves_anything] says that it
    then accepts a proof of every statement, including False. *)

From Stdlib Require Import String List Bool.
Import ListNotations.
Local Open Scope string_scope.

(** ## Statements and proofs

    The logic has named statements and implications between them, and a
    proof is a variable, a function or the use of one proof on another.
    This is the reading of proofs as programs that Curry, Howard and de
    Bruijn arrived at. *)

(** A statement is a name, or it says that one statement implies
    another. *)
Inductive prop : Type :=
| Atom (name : string)
| Imp (A B : prop).

(** A proof names an assumption, assumes [A] under the name [x] to
    prove something else, or uses the proof [f] of an implication on the
    proof [a] of its premise. *)
Inductive proof : Type :=
| Var (x : string)
| Fun (x : string) (A : prop) (b : proof)
| Use (f a : proof).

(** The assumptions in force, latest first. *)
Definition assumptions : Type := list (string * prop).

(** ## The checker

    These three functions are the whole of what has to be trusted. The
    parser, the messages and the drawing live elsewhere, and a mistake
    in them cannot make [check] accept a bad proof. *)

(** Two statements are the same when they are built the same way from the
    same names. *)
Fixpoint same (A B : prop) : bool :=
  match A, B with
  | Atom a, Atom b => String.eqb a b
  | Imp A1 A2, Imp B1 B2 => same A1 B1 && same A2 B2
  | _, _ => false
  end.

(** The statement that was assumed under the name [x]. *)
Fixpoint assumed (x : string) (G : assumptions) : option prop :=
  match G with
  | [] => None
  | (y, A) :: G' => if String.eqb x y then Some A else assumed x G'
  end.

(** The statement that [p] proves under the assumptions [G], or [None]
    when it proves nothing. A [careful] checker compares the argument of
    each use with the premise it is used for. *)
Fixpoint check (careful : bool) (G : assumptions) (p : proof) : option prop :=
  match p with
  | Var x => assumed x G
  | Fun x A b =>
      match check careful ((x, A) :: G) b with
      | Some B => Some (Imp A B)
      | None => None
      end
  | Use f a =>
      match check careful G f, check careful G a with
      | Some (Imp A B), Some A' =>
          if negb careful || same A A' then Some B else None
      | _, _ => None
      end
  end.

(** ## The rules

    The checker is code, and the logic is usually written as rules. The
    relation [proves] states the three rules, and [check_is_the_rules]
    says that the careful checker accepts exactly what they allow. *)

Lemma same_is_equal A B : same A B = true <-> A = B.
Proof.
  revert B. induction A as [a | A1 IH1 A2 IH2]; intros [b | B1 B2]; simpl; try (split; discriminate).
  - rewrite String.eqb_eq. split; congruence.
  - rewrite andb_true_iff, IH1, IH2. split; [intros [-> ->]; reflexivity | intros [= -> ->]; auto].
Qed.

(** The three rules of the logic. *)
Inductive proves (G : assumptions) : proof -> prop -> Prop :=
| by_assumption x A :
    assumed x G = Some A ->
    proves G (Var x) A
| by_assuming x A b B :
    proves ((x, A) :: G) b B ->
    proves G (Fun x A b) (Imp A B)
| by_using f a A B :
    proves G f (Imp A B) ->
    proves G a A ->
    proves G (Use f a) B.

(** The careful checker accepts a proof of [A] exactly when the rules
    give one. *)
Theorem check_is_the_rules p G A : check true G p = Some A <-> proves G p A.
Proof.
  split.
  - revert G A. induction p as [x | x T b IH | f IHf a IHa]; simpl; intros G A H.
    + constructor. exact H.
    + destruct (check true ((x, T) :: G) b) as [B|] eqn:E; [|discriminate].
      injection H as <-. constructor. apply IH, E.
    + destruct (check true G f) as [[n | T B]|] eqn:Ef; try discriminate.
      destruct (check true G a) as [T'|] eqn:Ea; [|discriminate].
      destruct (same T T') eqn:Es; [|discriminate].
      injection H as <-. apply same_is_equal in Es as <-.
      econstructor; [apply IHf, Ef | apply IHa, Ea].
  - induction 1 as [G x A H | G x A b B _ IH | G f a A B _ IHf _ IHa]; simpl.
    + exact H.
    + rewrite IH. reflexivity.
    + rewrite IHf, IHa. rewrite (proj2 (same_is_equal A A) eq_refl). reflexivity.
Qed.

(** ## What a statement means

    To say that the checker is right, we have to say what the statements
    mean without mentioning the checker. A world [w] decides which names
    are true, and an implication is true when its premise being true
    makes its conclusion true. *)

(** The truth of a statement in the world [w]. *)
Fixpoint means (w : string -> Prop) (A : prop) : Prop :=
  match A with
  | Atom a => w a
  | Imp A B => means w A -> means w B
  end.

(** Every assumption is true in the world [w]. *)
Definition all_true (w : string -> Prop) (G : assumptions) : Prop :=
  forall x A, assumed x G = Some A -> means w A.

(** A checker is [sound] when everything it accepts is true in every
    world where the assumptions are. *)
Definition sound (careful : bool) : Prop :=
  forall w p G A, check careful G p = Some A -> all_true w G -> means w A.

(** ## The one step that matters

    The proof of soundness goes through a proof line by line. Variables
    and functions take care of themselves. At a use, the checker has a
    proof of A → B and a proof of A′, and it is about to announce B. That
    step is right only if A′ is A, and the comparison is how the checker
    knows. *)

(** From a true implication A → B and a true A′, the checker may
    conclude B. *)
Definition use_is_safe (careful : bool) : Prop :=
  forall (w : string -> Prop) (A A' B : prop),
    negb careful || same A A' = true ->
    means w (Imp A B) ->
    means w A' ->
    means w B.

(** With the comparison the step is safe, because A′ is A. *)
Lemma careful_use_is_safe : use_is_safe true.
Proof.
  intros w A A' B H f a. simpl in H. apply same_is_equal in H as <-. exact (f a).
Qed.

(** Without the comparison the step is wrong. The proof gives a world
    where the implication and A′ are true and B is not. *)
Lemma careless_use_is_not_safe : ~ use_is_safe false.
Proof.
  intros H. set (w := fun a : string => a = "A'").
  assert (implication : means w (Imp (Atom "A") (Atom "B"))) by (intros E; discriminate E).
  assert (other : means w (Atom "A'")) by reflexivity.
  pose proof (H w (Atom "A") (Atom "A'") (Atom "B") eq_refl implication other) as E. discriminate E.
Qed.

(** Soundness needs nothing else: a checker whose uses are safe is
    sound. *)
Theorem safe_uses_suffice careful : use_is_safe careful -> sound careful.
Proof.
  intros safe w p. induction p as [x | x T b IH | f IHf a IHa]; simpl; intros G A H HG.
  - exact (HG x A H).
  - destruct (check careful ((x, T) :: G) b) as [B|] eqn:E; [|discriminate].
    injection H as <-. intros HT. apply (IH _ _ E).
    intros y C. simpl. destruct (String.eqb y x); [intros [= <-]; exact HT | apply HG].
  - destruct (check careful G f) as [[n | T B]|] eqn:Ef; try discriminate.
    destruct (check careful G a) as [T'|] eqn:Ea; [|discriminate].
    destruct (negb careful || same T T') eqn:Es; [|discriminate].
    injection H as <-. exact (safe w T T' B Es (IHf _ _ Ef HG) (IHa _ _ Ea HG)).
Qed.

(** ## The verdict on both checkers *)

(** Whatever the careful checker accepts is true. *)
Theorem careful_is_sound : sound true.
Proof. exact (safe_uses_suffice true careful_use_is_safe). Qed.

(** The careful checker accepts no proof of False, whoever wrote it. The
    world in the proof makes every name true except that one. *)
Theorem careful_never_proves_false p : check true [] p <> Some (Atom "False").
Proof.
  intros H.
  apply (careful_is_sound (fun a => a <> "False") p [] _ H); [discriminate | reflexivity].
Qed.

(** The careless checker accepts a proof of every statement. *)
Theorem careless_proves_anything A : exists p, check false [] p = Some A.
Proof.
  exists (Use (Fun "x" A (Var "x")) (Fun "a" (Atom "A") (Var "a"))). reflexivity.
Qed.

(** So the careless checker is not sound. *)
Corollary careless_is_not_sound : ~ sound false.
Proof.
  intros H. destruct (careless_proves_anything (Atom "False")) as [p Hp].
  exact (H (fun _ => False) p [] _ Hp ltac:(discriminate)).
Qed.
