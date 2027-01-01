(** A C declaration gives the compiler a string, even when the
    programmer chooses a different assembler name. We follow the
    first field of every item, including deferred definitions and
    aliases, without assuming anything about function bodies. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Backend Require Import Layout GetterSource.
From Frontend Require Import CAst CPp CTypeAst CTypes CLaunder CLowerState CLowerInit CLowerAsm CLower.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition atom n := n = TAtom (name_text n).
Definition key i := match i with TApp _ (n :: _) => atom n | _ => True end.
Definition keys := Forall key.

Local Ltac branch E :=
  match type of E with
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end.
Local Ltac finish E := injection E as <-; repeat constructor.

Lemma function_keys opts loc name ty dcl body env lg xs e g :
  lower_function opts loc name ty dcl body env lg = TOk (xs,e,g) -> keys xs.
Proof.
  intro E. unfold lower_function in E. repeat branch E. all: finish E.
Qed.

(** The same traversal checks definition names and references inside
    functions. Each proof supplies its own rule for the items that
    the frontend can add to the list. *)
Definition functions_obey (P : term -> Prop) := forall opts loc name ty dcl body env lg xs e g,
  lower_function opts loc name ty dcl body env lg = TOk (xs,e,g) -> Forall P xs.
Definition aliases_obey (P : term -> Prop) := forall n l t k loc, P (make_pending_alias n l t k loc).

Section Items.
Variable P : term -> Prop.
Hypothesis Alias : aliases_obey P.
Hypothesis Data : forall s l a items, P (ir_data s l a items).
Hypothesis Func : functions_obey P.

Lemma alias_items loc specs inits target env lg xs e g :
  alias_decl_g loc specs inits target env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  intro E. unfold alias_decl_g in E. repeat branch E. injection E as <- _ _.
  destruct (cd_storage _); repeat constructor; apply Alias.
Qed.

Lemma weak_item a env i e : weak_alias_item a env = TOk (i,e) -> P i.
Proof. intro E. unfold weak_alias_item in E. repeat branch E. injection E as <- _. apply Alias. Qed.

Lemma global_item opts sym gd env lg i e g : global_item_g opts sym gd env lg = TOk (i,e,g) -> P i.
Proof.
  unfold global_item_g. generalize static_items type_size_align. intros init size E.
  repeat branch E; injection E as <- _ _; apply Data.
Qed.

Lemma global_items fuel opts done env lg acc xs e g : Forall P acc ->
  global_items_loop fuel opts done env lg acc = TOk (xs,e,g) -> Forall P xs.
Proof.
  revert done env lg acc. induction fuel as [|f IH]; intros done env lg acc A E.
  - injection E as <- _ _. now apply Forall_rev.
  - cbn [global_items_loop] in E.
    destruct (filter _ _) as [|s ss] eqn:S; [injection E as <- _ _; now apply Forall_rev|].
    match type of E with context [ ?batch ss env lg acc ] =>
      assert (Batch : forall syms e0 g0 acc0 ys e1 g1, Forall P acc0 -> batch syms e0 g0 acc0 = TOk (ys,e1,g1) -> Forall P ys) end.
    + clear E. intros syms. induction syms as [|a rest Next]; intros e0 g0 acc0 ys e1 g1 K R.
      * injection R as <- _ _. exact K.
      * cbn beta iota zeta in R. destruct (smap_find a _); [|eapply Next; eassumption].
        destruct (global_item_g _ _ _ _ _) as [[[d e2] nextg]|] eqn:D; [|discriminate].
        eapply Next; [|exact R]. constructor; [eapply global_item; exact D|exact K].
    + match type of E with (match ?run with _ => _ end) = _ => destruct run as [[[ys e1] g1]|] eqn:B; [|discriminate] end.
      eapply IH; [exact (Batch (s::ss) env lg acc _ _ _ A B)|exact E].
Qed.

Lemma data_items opts env lg xs e g : global_data_g opts env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  unfold global_data_g. destruct (global_items_loop _ _ _ _ _ _) as [[[ds e1] g1]|] eqn:D; [|discriminate].
  intros [= <- _ _]. rewrite Forall_app. split; [eapply global_items; [|exact D]; constructor|].
  rewrite Forall_app. split.
  - apply Forall_flat_map,Forall_forall. intros s _. destruct (smap_find _ _); [|constructor].
    constructor; [|constructor]. unfold literal_data_item.
    match goal with |- P (match ?p with _ => _ end) => destruct p as [[al w] vs] end. apply Data.
  - apply Forall_map,Forall_forall. intros; apply Data.
Qed.

Lemma deferred_items opts sym env lg xs e g : lower_deferred_sym opts sym env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  unfold lower_deferred_sym. destruct (smap_find _ _); [|intros [= <- _ _]; constructor].
  destruct (lower_function _ _ _ _ _ _ _ _) as [[[fs ef] gf]|] eqn:F; [|discriminate].
  intros [= <- _ _]. eapply Func; exact F.
Qed.

Lemma inline_items fuel opts scan defs env lg xs e g : used_inlines_f fuel opts scan defs env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  unfold used_inlines_f. generalize global_data_g. intro data.
  revert scan defs env lg xs e g. induction fuel as [|f IH]; intros scan defs env lg xs e g E.
  - injection E as <- _ _. constructor.
  - cbn beta iota zeta in E. revert E. generalize (data opts env lg).
    intros [[[ds ed] gd]|] E; [|discriminate].
    match type of E with context [filter ?p ?ys] => revert E; generalize (filter p ys) end.
    intros names E.
    match type of E with context [?batch names env lg []] =>
      assert (Batch : forall syms e0 g0 acc ys e1 g1, Forall P acc -> batch syms e0 g0 acc = TOk (ys,e1,g1) -> Forall P ys) end.
    + clear E. intros syms. induction syms as [|a rest Next]; intros e0 g0 acc ys e1 g1 K R.
      * injection R as <- _ _. exact K.
      * cbn beta iota zeta in R. destruct (lower_deferred_sym _ _ _ _) as [[[fs ef] gf]|] eqn:F; [|discriminate].
        eapply Next; [|exact R]. apply Forall_app. split; [exact K|eapply deferred_items; exact F].
    + match type of E with context [?batch names env lg []] => destruct (batch names env lg []) as [[[ys e1] g1]|] eqn:B end;
        [pose proof (Batch names env lg [] _ _ _ (Forall_nil _) B) as K|];
        destruct names; try discriminate; try solve [injection E as <- _ _; constructor].
      match type of E with (match ?rec with _ => _ end) = _ => destruct rec as [[[zs ez] gz]|] eqn:Z; [|discriminate] end.
      injection E as <- _ _. apply Forall_app. split; [exact K|eapply IH; exact Z].
Qed.

Lemma used_items opts fs env lg xs e g : Forall P fs -> with_used_inlines opts fs env lg = TOk (xs,e,g) -> Forall P xs.
Proof.
  unfold with_used_inlines. generalize inline_items data_items. generalize used_inlines_f global_data_g.
  intros inline data I G A E.
  destruct (inline _ _ _ _ _ _) as [[[ys ey] gy]|] eqn:Y; [|discriminate].
  destruct (data _ _ _) as [[[ds ed] gd]|] eqn:D; [|discriminate].
  injection E as <- _ _. apply Forall_app. split; [apply Forall_app; split; [exact A|eapply I; exact Y]|].
  apply filtered. eapply G; exact D.
Qed.
End Items.

Lemma alias_names : aliases_obey key.
Proof. intros n l t k loc. reflexivity. Qed.

Lemma alias_keys loc specs inits target env lg xs e g :
  alias_decl_g loc specs inits target env lg = TOk (xs,e,g) -> keys xs.
Proof. apply alias_items. exact alias_names. Qed.

Lemma weak_key a env i e : weak_alias_item a env = TOk (i,e) -> key i.
Proof. apply weak_item. exact alias_names. Qed.

Lemma global_key opts sym gd env lg i e g : global_item_g opts sym gd env lg = TOk (i,e,g) -> key i.
Proof. apply global_item. intros; reflexivity. Qed.

Lemma global_keys fuel opts done env lg acc xs e g : keys acc ->
  global_items_loop fuel opts done env lg acc = TOk (xs,e,g) -> keys xs.
Proof. apply global_items. intros; reflexivity. Qed.

Lemma data_keys opts env lg xs e g : global_data_g opts env lg = TOk (xs,e,g) -> keys xs.
Proof. apply data_items. intros; reflexivity. Qed.

Lemma deferred opts sym env lg xs e g : lower_deferred_sym opts sym env lg = TOk (xs,e,g) -> keys xs.
Proof. apply deferred_items. exact function_keys. Qed.

Lemma inlines fuel opts scan defs env lg xs e g : used_inlines_f fuel opts scan defs env lg = TOk (xs,e,g) -> keys xs.
Proof. apply inline_items. exact function_keys. Qed.

Lemma used opts fs env lg xs e g : keys fs -> with_used_inlines opts fs env lg = TOk (xs,e,g) -> keys xs.
Proof. apply used_items; [intros; reflexivity|exact function_keys]. Qed.
