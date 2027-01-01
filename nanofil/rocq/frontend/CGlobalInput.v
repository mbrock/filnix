(** A structural property of functions implies the operand conditions
    on decoded copies and on stores that promotion might turn into
    copies. The separate key proof covers definitions and aliases. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Transport Semantics.
From Backend Require Import Pizlonate Promote GetterSource.
From Backend Require GetterPromotion.
From Frontend Require Import CKeys COptFunctions CGetterInput CGlobalTerms CGlobalCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Ltac decode E := repeat match type of E with
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end.

Lemma operand v : clean v -> GetterPromotion.operand atom v.
Proof.
  intros H n E. unfold dvalue in E. decode E. injection E as <-. unpack.
  match goal with G : "global" = "global" -> _ |- _ => exact (G eq_refl _ eq_refl) end.
Qed.

Lemma copy i : clean i -> original atom i.
Proof.
  intros H d n E. unfold dinst in E.
  repeat match type of E with
  | (match map_option dvalue ?args with _ => _ end) = _ => fail 1
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end.
  destruct (map_option dvalue _) eqn:D; [|discriminate]. injection E as _ _ _ ->.
  match type of D with map_option _ ?xs = _ => destruct xs as [|v xs]; [discriminate|] end.
  cbn [map_option] in D. destruct (dvalue v) eqn:V; [|discriminate]. destruct (map_option _ _); [|discriminate].
  injection D as -> _. unpack. exact (operand v ltac:(assumption) _ V).
Qed.

Lemma instruction opt i : clean i -> needed opt i.
Proof.
  intro H. destruct opt; [now apply copy|]. split; [now apply copy|].
  intros w v a E. destruct i as [| |f [|x [|y [|z [|]]]]|]; try discriminate.
  cbn [store_parts] in E. destruct (String.eqb _ _); [|discriminate]. injection E as <- <- <-. unpack. now apply operand.
Qed.

(** Each instruction in an encoded block inherits the property of
    the whole function. The two uses below ask different questions
    about the same list of instructions. *)
Lemma block (P : term -> Prop) (step : forall i, clean i -> P i) b :
  clean b -> in_block P b.
Proof.
  destruct b as [| |g [|l [|ph [|[| | |ins] [|j [|]]]]]|]; try easy.
  intro B. unpack. eapply Forall_impl; [apply step|assumption].
Qed.

Theorem input opt m : named m -> program m -> source atom (needed opt) m.
Proof.
  destruct m as [| |f [|[| | |xs] [|]]|]; try easy. intros K A. apply Forall_forall. intros i I.
  pose proof (proj1 (Forall_forall _ _) K i I) as N. pose proof (proj1 (Forall_forall _ _) A i I) as C.
  destruct i as [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try easy.
  intro. split; [exact N|]. cbn [code] in C. unpack. eapply Forall_impl with (P:=clean); [|assumption].
  exact (block _ (instruction opt)).
Qed.

(** Only an operation in a let instruction can introduce a staged
    check. A function or variable may have the same name. *)
Lemma operation i : clean i -> GetterSource.unstaged i.
Proof.
  destruct i as [| |h xs|]; try easy. intro H. unfold GetterSource.unstaged.
  repeat match goal with
  | |- match xs with _ => _ end => fail 1
  | |- match ?v with _ => _ end => destruct v; try exact I
  end.
  destruct xs as [|d [|k [|[| |f args|] [|vs [|]]]]]; try exact I.
  unpack. intro Member.
  assert (S : staged f = true) by (apply existsb_exists; exists f; now rewrite String.eqb_refl).
  congruence.
Qed.

Theorem unstaged m : program m -> source (fun _ => True) GetterSource.unstaged m.
Proof.
  destruct m as [| |f [|[| | |xs] [|]]|]; try easy. intro A.
  eapply Forall_impl; [|exact A]. intros i C.
  destruct i as [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try easy.
  intro. split; [exact I|]. cbn [code] in C. unpack.
  eapply Forall_impl; [apply block; exact operation|assumption].
Qed.
