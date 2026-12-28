(** A loop may load into the same temporary many
    times. The backend sorts and removes duplicates
    before it assigns slots. We can predict the result
    by listing the distinct temporaries in order and
    proving that the input contains exactly those names.

    We only compare elements that occur in the list.
    This lets the same proof work for temporary names,
    register classes and live ranges. *)

From Stdlib Require Import List Lia Sorting.Sorted Sorting.Permutation.
From Backend Require Import Order Amd64EmitOrder.
From Backend Require CheckRenewProof.
Import ListNotations.
Local Open Scope list_scope.

Section Sorting.
Context {A : Type} (cmp : A -> A -> comparison).

Fixpoint strict_order (xs : list A) : Prop :=
  match xs with
  | [] => True
  | x :: rest =>
      cmp x x = Eq /\
      Forall (fun y => cmp x y = Lt /\ cmp y x = Gt) rest /\
      strict_order rest
  end.

Local Definition below x y := cmp x y <> Gt.

Lemma reverse_below order :
  strict_order order ->
  forall x y, In x order -> In y order -> ~ below x y -> below y x.
Proof.
  induction order as [|a rest IH]; [contradiction|].
  intros (Same & First & Tail) x y [<-|X] [<-|Y].
  - unfold below. congruence.
  - rewrite Forall_forall in First. destruct (First y Y). intro No. exfalso. apply No. unfold below. congruence.
  - rewrite Forall_forall in First. destruct (First x X). unfold below. congruence.
  - exact (IH Tail _ _ X Y).
Qed.

Lemma transitive_below order :
  strict_order order ->
  forall x y z, In x order -> In y order -> In z order ->
    below x y -> below y z -> below x z.
Proof.
  induction order as [|a rest IH].
  - intros _ x y z [].
  - intros (Same & First & Tail) x y z X Y Z XY YZ.
    rewrite Forall_forall in First. unfold below in *.
    destruct X as [<-|X].
    + destruct Z as [<-|Z]; [congruence|]. destruct (First _ Z). congruence.
    + destruct Y as [<-|Y]; [destruct (First _ X); congruence|].
      destruct Z as [<-|Z]; [destruct (First _ Y); congruence|].
      exact (IH Tail _ _ _ X Y Z XY YZ).
Qed.

(** ## Merging sorted runs

    Both inputs lie in the same list of expected
    values. The merge takes the smaller head. That
    head precedes every element still to be emitted,
    including the rest of the other run. *)

Lemma merge_below order n xs ys :
  strict_order order -> length xs + length ys <= n ->
  incl xs order -> incl ys order -> in_order cmp xs -> in_order cmp ys ->
  in_order cmp (merge_steps cmp n xs ys).
Proof.
  intro Strict. revert xs ys. induction n as [|n IH]; intros [|x xs] [|y ys] L U V X Y;
    cbn [length] in L; cbn [merge_steps]; try assumption; try lia.
  apply incl_cons_inv in U as [Here U]. apply incl_cons_inv in V as [There V].
  pose proof (StronglySorted_inv X) as [Sx Ax].
  pose proof (StronglySorted_inv Y) as [Sy Ay].
  assert (Keep : forall z u v, length u + length v <= n ->
      Forall (below z) u -> Forall (below z) v -> Forall (below z) (merge_steps cmp n u v)).
  { intros z u v Size B C. rewrite Forall_forall in B,C|-*. intros t T.
    apply (Permutation_in _ (CheckRenewProof.merge_elements cmp n u v Size)) in T.
    apply in_app_or in T as [T|T]; auto. }
  assert (Left : below x y -> Forall (below x) (y :: ys)).
  { intro Le. constructor; [exact Le|].
    rewrite Forall_forall in Ay|-*. intros z Seen.
    exact (transitive_below order Strict _ _ _ Here There (V _ Seen) Le (Ay _ Seen)). }
  assert (Right : below y x -> Forall (below y) (x :: xs)).
  { intro Le. constructor; [exact Le|].
    rewrite Forall_forall in Ax|-*. intros z Seen.
    exact (transitive_below order Strict _ _ _ There Here (U _ Seen) Le (Ax _ Seen)). }
  destruct (cmp x y) eqn:Pick; constructor.
  all: try (apply IH; cbn [length]; auto using incl_cons; lia).
  all: apply Keep; cbn [length]; try lia; try assumption.
  all: first [apply Left; unfold below; congruence|apply Right].
  apply (reverse_below order Strict _ _ Here There). unfold below. congruence.
Qed.


Lemma within_order order xs :
  strict_order order -> incl xs order -> in_order cmp (msort cmp xs).
Proof.
  intro Strict.
  assert (Sorted : forall us, incl (msort cmp us) order -> in_order cmp (msort cmp us)).
  { apply (CheckRenewProof.msort_invariant cmp (fun us => incl us order -> in_order cmp us)).
    - intros _. constructor.
    - intros u _. repeat constructor.
    - intros u v IHu IHv Members.
      assert (Both : incl (u ++ v) order).
      { intros x Seen. apply Members.
        exact (Permutation_in _ (Permutation_sym (CheckRenewProof.merge_perm cmp u v)) Seen). }
      apply incl_app_inv in Both as [U V].
      apply (merge_below order); auto. }
  intro Members. apply Sorted. intros x Seen. apply Members.
  exact (Permutation_in _ (CheckRenewProof.msort_perm cmp xs) Seen).
Qed.

(** ## Removing duplicates

    Every occurrence of the first expected element
    precedes every distinct element. We remove that
    first group and apply the same argument to the
    remaining elements. *)

Lemma first_group x order xs :
  strict_order (x :: order) ->
  in_order cmp xs -> incl xs (x :: order) -> incl (x :: order) xs ->
  exists rest, dedup cmp xs = x :: dedup cmp rest /\
    in_order cmp rest /\ incl rest order /\ incl order rest.
Proof.
  intros (Same & First & Tail). rewrite Forall_forall in First.
  induction xs as [|a xs IH]; intros Sorted Only All.
  - destruct (All x (or_introl eq_refl)).
  - apply StronglySorted_inv in Sorted as [Later Bound]. rewrite Forall_forall in Bound.
    apply incl_cons_inv in Only as [Member Only].
    apply incl_cons_inv in All as [Present All].
    assert (Top : a = x).
    { destruct Member as [<-|LaterA]; [reflexivity|].
      destruct Present as [->|X]; [reflexivity|].
      exact (False_rect _ (Bound _ X (proj2 (First a LaterA)))). }
    subst a.
    assert (More : incl order xs).
    { intros y Y. destruct (All _ Y) as [<-|Found]; [|exact Found].
      destruct (First x Y). congruence. }
    destruct xs as [|b xs].
    + exists []. repeat split; auto using incl_nil_l.
    + destruct (Only b (or_introl eq_refl)) as [<-|B].
      * cbn [dedup]. rewrite Same. apply IH; [exact Later|exact Only|].
        apply incl_cons; [now left|exact More].
      * exists (b :: xs). split.
        { cbn [dedup]. now rewrite (proj1 (First b B)). }
        split; [exact Later|]. split; [|exact More].
        intros y Y. destruct (Only _ Y) as [<-|Has]; [|exact Has].
        destruct Y as [->|Y].
        -- destruct (First _ B). congruence.
        -- apply StronglySorted_inv in Later as [_ H]. rewrite Forall_forall in H.
           exfalso. exact (H x Y (proj2 (First b B))).
Qed.


Lemma dedup_order order xs :
  strict_order order -> in_order cmp xs -> incl xs order -> incl order xs ->
  dedup cmp xs = order.
Proof.
  revert xs. induction order as [|x order IH]; intros xs Strict Sorted Only All.
  - destruct xs as [|x xs]; [reflexivity|]. destruct (Only x (or_introl eq_refl)).
  - destruct (first_group x order xs Strict Sorted Only All)
      as (rest & Head & Tail & Sub & Sup).
    rewrite Head, (IH rest (proj2 (proj2 Strict)) Tail Sub Sup). reflexivity.
Qed.

Theorem sort_support order xs :
  strict_order order -> incl xs order -> incl order xs ->
  sort cmp xs = order.
Proof.
  intros Strict Only All. unfold sort. apply dedup_order.
  - exact Strict.
  - exact (within_order order xs Strict Only).
  - intros x Seen. apply Only.
    exact (Permutation_in _ (CheckRenewProof.msort_perm cmp xs) Seen).
  - intros x Seen.
    exact (Permutation_in _ (Permutation_sym (CheckRenewProof.msort_perm cmp xs)) (All _ Seen)).
Qed.

End Sorting.
