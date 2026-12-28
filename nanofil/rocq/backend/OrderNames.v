(** Liveness represents a set by a sorted list
    without duplicates. We prove that sorting a
    list of arbitrary temporary names produces
    this representation and retains every name. *)

From Stdlib Require Import List Bool Lia Sorting.Sorted Sorting.Permutation.
From Nanofil Require Import Term.
From Backend Require Import Order OrderProof OrderLaws Liveness.
From Backend Require CheckRenewProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition before x y := term_compare x y = Lt.
Definition no_later x y := term_compare x y <> Gt.
Definition canonical := StronglySorted before.

Lemma before_asym x y : before x y -> before y x -> False.
Proof. unfold before. rewrite (term_reverse x y). intros H K. rewrite K in H. discriminate. Qed.

Lemma reverse_after x y : term_compare x y = Gt -> before y x.
Proof. unfold before. rewrite (term_reverse y x). intros ->. reflexivity. Qed.

Lemma earlier_chain x y z : no_later x y -> no_later y z -> no_later x z.
Proof.
  intros X Y. unfold no_later. rewrite (proj2 (term_ordered x) y z X Y).
  unfold no_later in X,Y. now destruct (term_compare x y).
Qed.

Lemma earlier_all x y ys :
  before x y -> Forall (before y) ys -> Forall (before x) (y :: ys).
Proof.
  intros First More. constructor; [exact First|]. rewrite Forall_forall in More |- *.
  intros z Here. exact (term_earlier _ _ _ First (More _ Here)).
Qed.

Lemma no_later_all x y ys :
  no_later x y -> Forall (no_later y) ys -> Forall (no_later x) (y :: ys).
Proof.
  intros First More. constructor; [exact First|]. rewrite Forall_forall in More |- *.
  intros z Here. exact (earlier_chain _ _ _ First (More _ Here)).
Qed.

Lemma before_merge x fuel xs ys :
  length xs + length ys <= fuel ->
  Forall (no_later x) xs -> Forall (no_later x) ys ->
  Forall (no_later x) (merge_steps term_compare fuel xs ys).
Proof.
  intros Size X Y. rewrite Forall_forall in X,Y|-*. intros t Here.
  apply (Permutation_in _ (CheckRenewProof.merge_elements term_compare _ _ _ Size)) in Here.
  apply in_app_or in Here as [Here|Here]; [now apply X|now apply Y].
Qed.

Lemma merge_sorted fuel xs ys :
  length xs + length ys <= fuel ->
  StronglySorted no_later xs -> StronglySorted no_later ys ->
  StronglySorted no_later (merge_steps term_compare fuel xs ys).
Proof.
  revert xs ys. induction fuel as [|fuel IH]; intros [|x xs] [|y ys] Size X Y;
    cbn [length] in Size; cbn [merge_steps]; try assumption; try lia.
  pose proof (StronglySorted_inv X) as [Tail Earlier].
  pose proof (StronglySorted_inv Y) as [Rest Prior].
  destruct (term_compare x y) eqn:Pick; constructor.
  all: try solve [apply IH; cbn [length]; try lia; assumption].
  all: apply before_merge; cbn [length]; try lia; try assumption.
  all: apply no_later_all; try assumption; unfold no_later.
  - congruence.
  - congruence.
  - rewrite (term_reverse y x), Pick. discriminate.
Qed.

Lemma sorted_names xs : StronglySorted no_later (msort term_compare xs).
Proof.
  apply (CheckRenewProof.msort_invariant term_compare (StronglySorted no_later)).
  - constructor.
  - intro x. repeat constructor.
  - intros us vs X Y. now apply merge_sorted.
Qed.


(** ## Retaining one occurrence

    When two adjacent names compare equal they
    really are the same name. Otherwise the first
    precedes every name in the remaining list. *)

Lemma dedup_names xs :
  StronglySorted no_later xs ->
  canonical (dedup term_compare xs) /\
  forall n, In n (dedup term_compare xs) <-> In n xs.
Proof.
  intro Sorted. induction Sorted as [|x xs Tail [Strict Same] Earlier].
  - split; [constructor|intro n; reflexivity].
  - destruct xs as [|y ys].
    + split; [repeat constructor|intro n; reflexivity].
    + pose proof (Forall_inv Earlier) as First. unfold no_later in First.
      assert (Remove : dedup term_compare (x :: y :: ys) =
          match term_compare x y with
          | Eq => dedup term_compare (y :: ys)
          | _ => x :: dedup term_compare (y :: ys)
          end) by reflexivity.
      rewrite Remove. destruct (term_compare x y) eqn:Pick; [| |contradiction].
      * apply term_compare_eq in Pick. subst x. split; [exact Strict|].
        intro n. rewrite Same. cbn [In]. tauto.
      * split.
        -- constructor; [exact Strict|]. rewrite Forall_forall. intros z Here.
           apply Same in Here as [<-|InTail]; [exact Pick|].
           destruct (StronglySorted_inv Tail) as [_ All]. rewrite Forall_forall in All.
           unfold before. rewrite (proj2 (term_ordered x) y z
             ltac:(congruence) (All _ InTail)), Pick. reflexivity.
        -- intro n. change (x = n \/ In n (dedup term_compare (y :: ys)) <->
                            x = n \/ In n (y :: ys)). now rewrite Same.
Qed.

Theorem names_sorted xs : canonical (nsort xs).
Proof. exact (proj1 (dedup_names _ (sorted_names xs))). Qed.

Theorem names_present xs t : In t (nsort xs) <-> In t xs.
Proof.
  unfold nsort, sort. rewrite (proj2 (dedup_names _ (sorted_names xs)) t).
  pose proof (CheckRenewProof.msort_perm term_compare xs) as Sorted.
  split; [exact (Permutation_in _ Sorted)|exact (Permutation_in _ (Permutation_sym Sorted))].
Qed.
