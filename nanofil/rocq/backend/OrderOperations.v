(** A liveness round builds sets by merging sorted
    input lists and subtracting the names defined by
    the current block. The two operations take the
    same comparison path through their inputs, so
    we prove both results in the same induction. *)

From Stdlib Require Import List Bool PeanoNat Lia Sorting.Sorted Sorting.Permutation.
From Nanofil Require Import Term.
From Backend Require Import Order OrderProof OrderLaws Liveness OrderNames.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma before_excludes n xs :
  Forall (before n) xs -> ~ In n xs.
Proof.
  intros Earlier Here. rewrite Forall_forall in Earlier.
  exact (before_asym _ _ (Earlier _ Here) (Earlier _ Here)).
Qed.

Lemma earlier_union n xs ys zs :
  (forall z, In z zs <-> In z xs \/ In z ys) ->
  Forall (before n) xs -> Forall (before n) ys -> Forall (before n) zs.
Proof.
  intros Both X Y. rewrite Forall_forall in X,Y|-*. intros z Here.
  apply Both in Here as [Here|Here]; [now apply X|now apply Y].
Qed.

Lemma earlier_subtraction n xs ys zs :
  (forall z, In z zs <-> In z xs /\ ~ In z ys) ->
  Forall (before n) xs -> Forall (before n) zs.
Proof.
  intros Remove X. rewrite Forall_forall in X|-*. intros z Here.
  apply Remove in Here as [Here _]. now apply X.
Qed.

Definition merged xs ys both less :=
  canonical both /\ (forall z, In z both <-> In z xs \/ In z ys) /\
  canonical less /\ (forall z, In z less <-> In z xs /\ ~ In z ys).

Lemma merged_same x xs ys both less :
  Forall (before x) xs -> Forall (before x) ys -> merged xs ys both less ->
  merged (x :: xs) (x :: ys) (x :: both) less.
Proof.
  intros X Y [Good [Union [Sorted Remove]]].
  split; [constructor; [exact Good|exact (earlier_union _ _ _ _ Union X Y)]|].
  split; [intro z; cbn [In]; rewrite Union; tauto|].
  split; [exact Sorted|]. intro z. rewrite Remove. cbn [In].
  destruct (term_eqb x z) eqn:Same.
  - apply term_eqb_eq in Same. subst z. pose proof (before_excludes _ _ X). tauto.
  - assert (x <> z) by (intro Eq; subst z; now rewrite term_eqb_refl in Same). tauto.
Qed.

Lemma merged_left x xs ys both less :
  Forall (before x) xs -> Forall (before x) ys -> merged xs ys both less ->
  merged (x :: xs) ys (x :: both) (x :: less).
Proof.
  intros X Y [Good [Union [Sorted Remove]]].
  split; [constructor; [exact Good|exact (earlier_union _ _ _ _ Union X Y)]|].
  split; [intro z; cbn [In]; rewrite Union; tauto|].
  split; [constructor; [exact Sorted|exact (earlier_subtraction _ _ _ _ Remove X)]|].
  intro z. cbn [In]. rewrite Remove.
  assert (Missing : x = z -> ~ In z ys) by (intros <-; now apply before_excludes).
  tauto.
Qed.

Lemma merged_right y xs ys both less :
  Forall (before y) xs -> Forall (before y) ys -> merged xs ys both less ->
  merged xs (y :: ys) (y :: both) less.
Proof.
  intros X Y [Good [Union [Sorted Remove]]].
  split; [constructor; [exact Good|exact (earlier_union _ _ _ _ Union X Y)]|].
  split; [intro z; cbn [In]; rewrite Union; tauto|].
  split; [exact Sorted|]. intro z. cbn [In]. rewrite Remove.
  assert (Missing : y = z -> ~ In z xs) by (intros <-; now apply before_excludes).
  tauto.
Qed.


Lemma merge_operations fuel xs ys :
  length xs + length ys <= fuel -> canonical xs -> canonical ys ->
  merged xs ys (union_steps term_compare fuel xs ys) (subtract_steps term_compare fuel xs ys).
Proof.
  revert xs ys. induction fuel as [|fuel IH]; intros [|x xs] [|y ys] Size X Y;
    cbn [length] in Size; cbn [union_steps subtract_steps]; try lia.
  all: try solve [unfold merged; repeat split; try assumption; cbn [In] in *; tauto].
  destruct (StronglySorted_inv X) as [Tail Earlier].
  destruct (StronglySorted_inv Y) as [Rest Prior].
  destruct (term_compare x y) eqn:Pick.
  - apply term_compare_eq in Pick. subst y. apply merged_same; [exact Earlier|exact Prior|].
    apply IH; [lia|exact Tail|exact Rest].
  - apply merged_left; [exact Earlier|exact (earlier_all _ _ _ Pick Prior)|].
    apply IH; [cbn [length]; lia|exact Tail|exact Y].
  - apply merged_right; [exact (earlier_all _ _ _ (reverse_after _ _ Pick) Earlier)|exact Prior|].
    apply IH; [cbn [length]; lia|exact X|exact Rest].
Qed.

Theorem name_union xs ys :
  canonical xs -> canonical ys -> canonical (nunion xs ys) /\
  forall t, In t (nunion xs ys) <-> In t xs \/ In t ys.
Proof.
  intros X Y. destruct (merge_operations _ _ _ (Nat.le_refl _) X Y) as [Good [Union _]].
  exact (conj Good Union).
Qed.

Theorem name_subtract xs ys :
  canonical xs -> canonical ys -> canonical (nsubtract xs ys) /\
  forall t, In t (nsubtract xs ys) <-> In t xs /\ ~ In t ys.
Proof.
  intros X Y. exact (proj2 (proj2 (merge_operations _ _ _ (Nat.le_refl _) X Y))).
Qed.

Lemma names_equal xs ys : names_eqb xs ys = true <-> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn [names_eqb]; try intuition discriminate.
  rewrite andb_true_iff, IH. split.
  - intros [Eq ->]. apply term_eqb_eq in Eq. now subst y.
  - intro Eq. injection Eq as <- <-. split; [apply term_eqb_refl|reflexivity].
Qed.
