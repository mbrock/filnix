(** A call argument can become a copy when the optimizer inlines a
    function. We therefore follow every global reference in a function,
    including references in return values and phi inputs. Temporary
    names and integer literals can still be integers. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Transport Semantics.
From Backend Require Import Pizlonate TermCfg Promote GetterSource GetterCopies.
From Opt Require Import Inline.
From Frontend Require Import CKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Only the backend may introduce these checks. We exclude their
    application heads even inside arguments that inlining can copy. *)
Definition staged f := existsb (String.eqb f) GetterSource.staged_heads.

Inductive clean : term -> Prop :=
| integer z : clean (TInt z)
| symbol s : clean (TAtom s)
| compound f xs : (f = "global" -> forall n, xs = [n] -> atom n) ->
    staged f = false -> Forall clean xs -> clean (TApp f xs)
| sequence xs : Forall clean xs -> clean (TList xs).

Ltac unpack := repeat match goal with
  | H : clean (TApp _ _) |- _ => inversion H; subst; clear H
  | H : clean (TList _) |- _ => inversion H; subst; clear H
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  end.
Ltac assemble := repeat first [assumption | solve [intros; discriminate] | constructor].

Lemma deep (P : term -> Prop) : (forall t, (match t with TApp _ xs | TList xs => Forall P xs | _ => True end) -> P t) ->
  forall t, P t.
Proof.
  intro Step. fix IH 1. intro t. apply Step. destruct t as [| |f xs|xs]; try exact I;
    induction xs; constructor; auto.
Qed.

Lemma prefixed p x : clean x -> clean (prefix_name p x).
Proof. destruct x; intro H; first [exact H|constructor]. Qed.

Lemma renamed p t : clean t -> clean (rename_temps p t).
Proof.
  induction t as [t A] using deep. destruct t as [| |f xs|xs]; try solve [intro; constructor].
  - cbn in A. intro H. inversion H as [| |? ? G S B|]; subst.
    assert (M : Forall clean (map (rename_temps p) xs)).
    { apply Forall_map. rewrite Forall_forall in *. auto. }
    destruct xs as [|x [|y rest]]; [assemble| |constructor; [intros; discriminate|exact S|exact M]].
    cbn [rename_temps]. destruct (String.eqb f "tmp").
    + unpack. constructor; [discriminate|reflexivity|]. constructor; [now apply prefixed|constructor].
    + constructor; [|exact S|exact M]. intros E n [= <-]. specialize (G E x eq_refl).
      destruct x; try discriminate. reflexivity.
  - cbn in A. intro H. unpack. constructor. apply Forall_map. rewrite Forall_forall in *. auto.
Qed.

Definition body b := clean (tb_label b) /\ Forall clean (tb_phis b) /\ Forall clean (tb_insts b) /\ clean (tb_jump b).
Lemma blocks xs bs : Forall clean xs -> map_option term_block xs = Some bs -> Forall body bs.
Proof.
  apply mapped. intros [| |f [|l [|[| | |ps] [|[| | |ins] [|j [|]]]]]|] b H E; try discriminate.
  cbn [term_block] in E. destruct (String.eqb _ _); [|discriminate]. injection E as <-.
  unpack. unfold body. cbn. auto.
Qed.

Lemma param_copies ps args copies : Forall clean ps -> Forall clean args ->
  make_param_copies ps args = Some copies -> Forall clean copies.
Proof.
  revert args copies. induction ps as [|pr ps IH]; intros args copies P A E.
  { destruct args; [injection E as <-; constructor|discriminate]. }
  destruct pr as [| |f [|k [|d [|]]]|]; try discriminate.
  destruct args as [|[| |g [|ty [|v [|]]]|] args]; try discriminate.
  cbn [make_param_copies] in E. destruct (_ && _); [|discriminate].
  destruct (make_param_copies ps args) eqn:C; [|discriminate]. injection E as <-. unpack.
  apply Forall_cons.
  - unfold let_term. assemble.
  - exact (IH args l ltac:(assumption) ltac:(assumption) C).
Qed.
