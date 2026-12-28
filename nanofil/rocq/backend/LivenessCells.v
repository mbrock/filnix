(** The live set in one block is stored as a sorted
    list without duplicates. Lists in this form differ
    only if a temporary belongs to one and is absent
    from the other. We use this fact to justify a
    solver that compares lists to detect changes. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Backend Require Import LivenessSweep.
Import ListNotations.
Local Open Scope list_scope.

Section Lists.
Context {A : Type}.
Variable R : A -> A -> Prop.
Hypothesis Asym : forall x y, R x y -> R y x -> False.

Lemma live_lists_equal xs ys :
  StronglySorted R xs -> StronglySorted R ys ->
  (forall t, In t xs <-> In t ys) -> xs = ys.
Proof.
  intros X. revert ys.
  induction X as [|x xs Tail IH Head]; intros ys Y Agree.
  - destruct ys as [|y ys]; [reflexivity|]. specialize (Agree y). cbn in Agree. tauto.
  - destruct Y as [|y ys More Larger].
    + specialize (Agree x). cbn in Agree. tauto.
    + rewrite Forall_forall in Head, Larger.
      assert (Same : x = y).
      { destruct (proj1 (Agree x) (or_introl eq_refl)) as [E|InX]; [exact (eq_sym E)|].
        destruct (proj2 (Agree y) (or_introl eq_refl)) as [E|InY]; [exact E|].
        exact (False_rect _ (Asym _ _ (Head y InY) (Larger x InX))). }
      subst y. f_equal. apply IH; [exact More|]. intro t.
      specialize (Agree t). cbn [In] in Agree.
      split; intro H.
      * destruct (proj1 Agree (or_intror H)) as [<-|Rest]; [|exact Rest].
        now destruct (Asym x x (Head x H) (Head x H)).
      * destruct (proj2 Agree (or_intror H)) as [<-|Rest]; [|exact Rest].
        now destruct (Asym x x (Larger x H) (Larger x H)).
Qed.


Variable decide : forall x y : A, {x = y} + {x <> y}.

Definition contains (xs : list A) (t : A) :=
  if in_dec decide t xs then true else false.

Lemma contains_spec xs t : contains xs t = true <-> In t xs.
Proof.
  unfold contains. destruct (in_dec _ _ _); intuition discriminate.
Qed.

Lemma live_lists_compare (xs ys : list A) :
  incl xs ys \/ exists t, In t xs /\ ~ In t ys.
Proof.
  induction xs as [|x xs IH]; [left; intros t H; contradiction|].
  destruct IH as [Sub|[t [Member Miss]]].
  - destruct (in_dec decide x ys) as [Member|Miss].
    + left. now apply incl_cons.
    + right. exists x. split; [now left|exact Miss].
  - right. exists t. split; [now right|exact Miss].
Qed.

Lemma live_lists_differ xs ys :
  StronglySorted R xs -> StronglySorted R ys -> xs <> ys ->
  exists t, contains xs t <> contains ys t.
Proof.
  intros X Y Diff.
  assert (Test : forall us vs t, In t us -> ~ In t vs -> contains us t <> contains vs t).
  { intros us vs t Here Absent Same. apply Absent, contains_spec.
    rewrite <- Same. now apply contains_spec. }
  destruct (live_lists_compare xs ys) as [Sub|[t [Here Miss]]].
  - destruct (live_lists_compare ys xs) as [Back|[t [Here Miss]]].
    + exfalso. apply Diff, live_lists_equal; [exact X|exact Y|]. intro t. split; [apply Sub|apply Back].
    + exists t. intro Same. exact (Test _ _ _ Here Miss (eq_sym Same)).
  - exists t. exact (Test _ _ _ Here Miss).
Qed.

End Lists.

(** ## Updating a block

    We state the update once for both kinds of
    temporary. Each solver supplies its own table,
    lookup, equality test and liveness equation. *)

Section Cells.
Context {node key state temp : Type}.
Variable order : list node.
Variable index : node -> key.
Variable read : state -> key -> list temp.
Variable put : state -> key -> list temp -> state.
Variable canonical : list temp -> Prop.
Variable decide : forall t u : temp, {t = u} + {t <> u}.
Variable equal : list temp -> list temp -> bool.
Variable equation : node -> state -> list temp.

Definition live s i t := contains decide (read s i) t.
Definition ready s := forall i, canonical (read s i).

Definition replace a s :=
  let k := index a in
  let next := equation a s in
  if equal (read s k) next then (s,false) else (put s k next,true).

Record cells : Prop := {
  read_put : forall s i xs, read (put s i xs) i = xs;
  read_other : forall s i j xs, j <> i -> read (put s i xs) j = read s j;
  cell_eq : forall xs ys, equal xs ys = true <-> xs = ys;
  cell_diff : forall xs ys, canonical xs -> canonical ys -> xs <> ys ->
    exists t, contains decide xs t <> contains decide ys t;
  equation_ready : forall a s, In a order -> ready s -> canonical (equation a s);
  equation_incl : forall a b s u t, In a order -> In b order -> index a = index b ->
    ready s -> ready u -> (forall i, In t (read s i) -> In t (read u i)) ->
    In t (equation a s) -> In t (equation b u)
}.

Variable compare : forall i j : key, {i = j} + {i <> j}.
Hypothesis Rules : cells.

Lemma replaced a s : read (fst (replace a s)) (index a) = equation a s.
Proof.
  unfold replace. destruct (equal _ _) eqn:Same.
  - now apply (cell_eq Rules).
  - apply (read_put Rules).
Qed.

Lemma untouched a s i :
  i <> index a -> read (fst (replace a s)) i = read s i.
Proof.
  intro Other. unfold replace. destruct (equal _ _); [reflexivity|].
  exact (read_other Rules _ _ _ _ Other).
Qed.

Theorem replacement_rules : visit_rules order index live ready replace.
Proof.
  constructor.
  - intros a s Member Good i. destruct (compare i (index a)) as [->|Other].
    + rewrite replaced. exact (equation_ready Rules _ _ Member Good).
    + rewrite untouched by exact Other. exact (Good i).
  - intros a s i Member Other t. unfold live. now rewrite untouched.
  - intros a b s u t First Second Same Good Ready Before i.
    unfold live. rewrite !contains_spec. destruct (compare i (index a)) as [->|Other].
    + rewrite replaced, Same, replaced. apply (equation_incl Rules _ _ _ _ _ First Second Same Good Ready).
      intros j Member. apply contains_spec with (decide := decide).
      apply Before. now apply contains_spec.
    + rewrite !untouched by congruence. specialize (Before i). unfold live in Before.
      now rewrite !contains_spec in Before.
  - intros a s Member Good Change.
    assert (Diff : read s (index a) <> equation a s).
    { intro Eq. unfold replace in Change. rewrite (proj2 (cell_eq Rules _ _) Eq) in Change.
      discriminate. }
    unfold live. rewrite replaced.
    exact (cell_diff Rules _ _ (Good _) (equation_ready Rules _ _ Member Good) Diff).
  - intros a s Member Good Same t. unfold replace in *.
    destruct (equal _ _); [apply included_refl|discriminate].
Qed.

End Cells.
