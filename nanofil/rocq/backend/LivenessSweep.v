(** The two liveness solvers visit blocks in different
    orders and use different representations of a set.
    We give a common proof for an arbitrary visit order.
    One visit may change the live set of its own block.
    It cannot change whether another temporary is live
    by changing the membership of this one. *)

From Stdlib Require Import List Bool ZArith Lia.
From Backend Require Import LivenessRounds.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Sweeps.
Context {node key state temp : Type}.
Variable order : list node.
Variable index : node -> key.
Variable bit : state -> key -> temp -> bool.
Variable good : state -> Prop.
Variable visit : node -> state -> state * bool.

Definition included t s u := forall i, bit s i t = true -> bit u i t = true.

Lemma included_refl t s : included t s s.
Proof. firstorder. Qed.

Lemma included_trans t s u v : included t s u -> included t u v -> included t s v.
Proof. firstorder. Qed.

Definition increasing s :=
  good s /\ forall a, In a order -> forall t, included t s (fst (visit a s)).

(** A block's index determines its equation. When
    the current table contains more occurrences of
    one temporary, updating the block can only give
    more occurrences of that same temporary. *)
Record visit_rules : Prop := {
  visit_good : forall a s, In a order -> good s -> good (fst (visit a s));
  visit_local : forall a s k, In a order -> k <> index a ->
    forall t, bit (fst (visit a s)) k t = bit s k t;
  visit_monotone : forall a b s u t, In a order -> In b order -> index a = index b ->
    good s -> good u -> included t s u ->
    included t (fst (visit a s)) (fst (visit b u));
  visit_changed : forall a s, In a order -> good s -> snd (visit a s) = true ->
    exists t, bit s (index a) t <> bit (fst (visit a s)) (index a) t;
  visit_same : forall a s, In a order -> good s -> snd (visit a s) = false ->
    forall t, included t (fst (visit a s)) s
}.

Variable compare : forall i j : key, {i = j} + {i <> j}.
Hypothesis Rules : visit_rules.

Lemma increasing_visit a s :
  In a order -> increasing s -> increasing (fst (visit a s)).
Proof.
  intros Member [Ok Before].
  pose proof (visit_good Rules a s Member Ok) as Next.
  split; [exact Next|]. intros b Here t i Live.
  destruct (compare i (index a)) as [Same|Other].
  - assert (After : included t s (fst (visit a s))) by now apply Before.
    destruct (compare (index a) (index b)) as [Eq|Diff].
    + exact (visit_monotone Rules _ _ _ _ t Member Here Eq Ok Next After i Live).
    + rewrite (visit_local Rules b _ i Here) by congruence. exact Live.
  - rewrite (visit_local Rules a _ i Member Other) in Live.
    apply (visit_monotone Rules b b _ _ t Here Here eq_refl Ok Next (Before a Member t)).
    exact (Before b Here t i Live).
Qed.

(** ## Counting the blocks

    A changed flag must reflect an actual change in
    membership. We count the indices in the visit order
    where a given temporary is live. Repeated visits
    are harmless because they increase the bound too. *)

Definition count xs s t := Zlength (filter (fun a => bit s (index a) t) xs).
Definition height s t := count order s t.

Lemma count_range xs s t : 0 <= count xs s t <= Zlength xs.
Proof.
  unfold count. rewrite !Zlength_correct.
  pose proof (filter_length_le (fun a => bit s (index a) t) xs). lia.
Qed.

Lemma count_mono xs s u t :
  included t s u -> count xs s t <= count xs u t.
Proof.
  intro Sub. induction xs as [|a xs IH]; [reflexivity|].
  unfold count in *. cbn [filter]. specialize (Sub (index a)).
  destruct (bit s (index a) t), (bit u (index a) t); try congruence;
    rewrite ?Zlength_cons; lia.
Qed.

Lemma count_grows xs s u t a :
  included t s u -> In a xs ->
  bit s (index a) t <> bit u (index a) t -> count xs s t < count xs u t.
Proof.
  intro Sub. induction xs as [|b xs IH]; [contradiction|].
  intros [<-|Later] Diff.
  - pose proof (count_mono xs _ _ t Sub) as Mono. specialize (Sub (index b)).
    unfold count in *. cbn [filter].
    destruct (bit s (index b) t), (bit u (index b) t); try congruence;
      rewrite ?Zlength_cons; lia.
  - specialize (IH Later Diff). specialize (Sub (index b)).
    unfold count in *. cbn [filter].
    destruct (bit s (index b) t), (bit u (index b) t); try congruence;
      rewrite ?Zlength_cons; lia.
Qed.

Definition update pair a :=
  let r := visit a (fst pair) in (fst r,if snd r then true else snd pair).

Definition sweep xs s flag := fold_left update xs (s,flag).
Definition pass s := sweep order s false.


Local Lemma rest_incl {A : Type} (a : A) xs ys : incl (a :: xs) ys -> incl xs ys.
Proof. intros Sub y Member. apply Sub. now right. Qed.

Lemma sweep_cons a rest s flag :
  sweep (a :: rest) s flag = sweep rest (fst (visit a s))
    (if snd (visit a s) then true else flag).
Proof. reflexivity. Qed.

Lemma sweep_increasing xs s flag :
  incl xs order -> increasing s ->
  increasing (fst (sweep xs s flag)) /\
  forall t, included t s (fst (sweep xs s flag)).
Proof.
  revert s flag. induction xs as [|a rest IH]; intros s flag Sub Up.
  - split; [exact Up|intros; apply included_refl].
  - assert (Member : In a order) by (apply Sub; now left).
    rewrite sweep_cons.
    destruct (IH _ (if snd (visit a s) then true else flag)
      (rest_incl _ _ _ Sub) (increasing_visit _ _ Member Up)) as [Good Grows].
    split; [exact Good|]. intro t. exact (included_trans _ _ _ _ (proj2 Up _ Member t) (Grows t)).
Qed.

Lemma sweep_monotone xs s u left right t :
  incl xs order -> good s -> good u -> included t s u ->
  included t (fst (sweep xs s left)) (fst (sweep xs u right)).
Proof.
  revert s u left right. induction xs as [|a rest IH];
    intros s u left right Sub Good Ready Le; [exact Le|].
  assert (Member : In a order) by (apply Sub; now left).
  rewrite !sweep_cons. apply IH.
  - exact (rest_incl _ _ _ Sub).
  - exact (visit_good Rules _ _ Member Good).
  - exact (visit_good Rules _ _ Member Ready).
  - exact (visit_monotone Rules _ _ _ _ _ Member Member eq_refl Good Ready Le).
Qed.

Lemma sweep_still xs s flag t :
  incl xs order -> increasing s ->
  height (fst (sweep xs s flag)) t <= height s t ->
  included t (fst (sweep xs s flag)) s.
Proof.
  revert s flag. induction xs as [|a rest IH]; intros s flag Sub Up Still.
  - apply included_refl.
  - assert (Member : In a order) by (apply Sub; now left).
    pose proof (rest_incl _ _ _ Sub) as Tail.
    rewrite sweep_cons in *.
    pose proof (increasing_visit _ _ Member Up) as Next.
    pose proof (proj2 Up _ Member t) as Increase.
    pose proof (count_mono order _ _ _ Increase) as First.
    pose proof (proj2 (sweep_increasing _ _ (if snd (visit a s) then true else flag)
      Tail Next) t) as Rest.
    pose proof (count_mono order _ _ _ Rest) as More.
    unfold height in *. apply (included_trans _ _ (fst (visit a s)) _).
    + apply IH; [exact Tail|exact Next|]. unfold height. lia.
    + intros i Has. destruct (compare i (index a)) as [->|Other].
      * destruct (bit s (index a) t) eqn:Here; [reflexivity|].
        pose proof (count_grows _ _ _ _ _ Increase Member ltac:(congruence)). lia.
      * now rewrite (visit_local Rules _ _ _ Member Other) in Has.
Qed.


Lemma sweep_changed xs s :
  incl xs order -> increasing s -> snd (sweep xs s false) = true ->
  exists t, height s t < height (fst (sweep xs s false)) t.
Proof.
  revert s. induction xs as [|a rest IH]; intros s Sub Up; [discriminate|].
  assert (Member : In a order) by (apply Sub; now left).
  pose proof (rest_incl _ _ _ Sub) as Tail.
  pose proof (increasing_visit _ _ Member Up) as Next.
  rewrite sweep_cons. destruct (snd (visit a s)) eqn:Change.
  - intros _. destruct (visit_changed Rules _ _ Member (proj1 Up) Change) as [t Diff].
    exists t. unfold height. apply (Z.lt_le_trans _ (count order (fst (visit a s)) t)).
    + exact (count_grows _ _ _ _ _ (proj2 Up _ Member t) Member Diff).
    + exact (count_mono order _ _ _ (proj2 (sweep_increasing _ _ true Tail Next) t)).
  - intro Flag. destruct (IH _ Tail Next Flag) as [t More]. exists t.
    apply (Z.le_lt_trans _ _ _ (count_mono order _ _ _ (proj2 Up _ Member t)) More).
Qed.

Lemma sweep_same xs s flag :
  incl xs order -> good s -> snd (sweep xs s flag) = false ->
  flag = false /\ forall t, included t (fst (sweep xs s flag)) s.
Proof.
  revert s flag. induction xs as [|a rest IH]; intros s flag Sub Ok.
  - intro Same. split; [exact Same|intros; apply included_refl].
  - assert (Member : In a order) by (apply Sub; now left).
    rewrite sweep_cons. intro Same.
    destruct (IH _ _ (rest_incl _ _ _ Sub) (visit_good Rules _ _ Member Ok) Same)
      as [Start End].
    destruct (snd (visit a s)) eqn:Change; [discriminate|].
    split; [exact Start|]. intro t.
    exact (included_trans _ _ _ _ (End t) (visit_same Rules _ _ Member Ok Change t)).
Qed.

Theorem pass_properties : round_properties pass increasing height.
Proof.
  constructor.
  - intros s Up. exact (proj1 (sweep_increasing _ _ false (incl_refl _) Up)).
  - intros s Up. exact (sweep_changed _ s (incl_refl _) Up).
  - intros s Up Done t. destruct (sweep_same order s false (incl_refl _) (proj1 Up) Done)
      as [_ End]. apply Z.le_ngt. exact (count_mono order _ _ t (End t)).
  - intros s t Up Later. unfold advances, pass in *.
    destruct (Z_lt_ge_dec (height s t) (height (fst (sweep order s false)) t))
      as [Change|Same]; [exact Change|].
    pose proof (sweep_still order s false t (incl_refl _) Up ltac:(lia)) as Stable.
    pose proof (proj1 (sweep_increasing _ _ false (incl_refl _) Up)) as End.
    pose proof (sweep_monotone order _ _ false false t (incl_refl _)
      (proj1 End) (proj1 Up) Stable) as Next.
    pose proof (count_mono order _ _ _ Next). unfold height in *. lia.
Qed.

Theorem sweep_finishes fuel s :
  good s -> (forall k t, bit s k t = false) -> Zlength order < 2 ^ Z.of_nat fuel ->
  snd (iterate pass fuel s) = false.
Proof.
  intros Good Empty Enough.
  assert (Up : increasing s).
  { split; [exact Good|]. intros a _ t k Has. now rewrite Empty in Has. }
  apply (iteration_finishes _ _ _ pass_properties _ _ _ Up Enough).
  intros u t _. apply count_range.
Qed.

End Sweeps.
