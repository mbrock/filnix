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

Theorem input opt m : named m -> program m -> source atom (needed opt) m.
Proof.
  destruct m as [| |f [|[| | |xs] [|]]|]; try easy. intros K A. apply Forall_forall. intros i I.
  pose proof (proj1 (Forall_forall _ _) K i I) as N. pose proof (proj1 (Forall_forall _ _) A i I) as C.
  destruct i as [| |h [|n [|lk [|r [|ps [|[| | |bs] [|]]]]]]|]; try easy.
  intro. split; [exact N|]. cbn [code] in C. unpack. eapply Forall_impl with (P:=clean); [|assumption].
  intros [| |g [|l [|ph [|[| | |ins] [|j [|]]]]]|] B; try easy.
  unpack. eapply Forall_impl; [apply instruction|assumption].
Qed.
