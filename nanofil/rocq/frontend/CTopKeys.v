(** A C translation unit may defer a function, rewrite an old-style
    declaration or add an alias. Each path gives the same guarantee
    about the names at the head of its items. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Backend Require Import GetterSource.
From Frontend Require Import CAst CPp CTypeAst CTypes CLaunder CLowerState CLowerInit CLowerAsm CLower CKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Top.
Variable P : term -> Prop.
Hypothesis Alias : aliases_obey P.
Hypothesis Func : functions_obey P.

Local Ltac top_step E :=
  match type of E with
  | TOk (_,_,_) = _ => injection E as <- _ _; first [constructor | assumption]
  | TErr _ = _ => discriminate
  | sema_err _ _ = _ => discriminate
  | alias_decl_g _ _ _ _ _ _ = _ => eapply (alias_items P Alias); exact E
  | lower_function _ _ _ _ _ _ _ _ = _ => eapply Func; exact E
  | (match lower_function _ _ _ _ _ _ _ _ with _ => _ end) = _ =>
    let F := fresh in destruct (lower_function _ _ _ _ _ _ _ _) as [[[? ?] ?]|] eqn:F;
    [pose proof (Func _ _ _ _ _ _ _ _ _ _ _ F)|]
  | (match ?step ?fuel ?opts ?ext ?it ?env ?lg with _ => _ end) = _ =>
    match goal with IH : forall _ _ _ _ _ _, step fuel opts ext _ _ _ = _ -> _ |- _ =>
      let T := fresh in destruct (step fuel opts ext it env lg) as [[[? ?] ?]|] eqn:T;
      [pose proof (IH _ _ _ _ _ _ T)|] end
  | (match ?x with _ => _ end) = _ => destruct x
  end.

Lemma top_items fuel opts ext it env lg xs e g : top_item_f fuel opts ext it env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  unfold top_item_f. generalize decl_types global_decl_g init_decl_g overload_wrapper_info
    static_assert_check knr_definition vector_abi is_overload_skip.
  intros decl global init wrapper assertion knr vector skip.
  revert it env lg xs e g. induction fuel as [|f IH]; intros it env lg xs e g E; [discriminate|].
  destruct it; cbn beta iota zeta in E.
  - repeat top_step E.
  - match type of E with context [if skip ?specs ?d ?env then ?a else ?b] =>
      set (ordinary := if skip specs d env then a else b) in E end.
    assert (O : ordinary = TOk (xs,e,g) -> Forall P xs).
    { clear E. unfold ordinary. intro E. repeat top_step E. }
    clearbody ordinary. repeat top_step E. all: now apply O.
  - repeat top_step E.
  - repeat top_step E.
  - repeat top_step E.
Qed.
End Top.

Lemma top fuel opts ext it env lg xs e g : top_item_f fuel opts ext it env lg = TOk (xs,e,g) -> keys xs.
Proof. apply top_items; [exact alias_names|exact function_keys]. Qed.
