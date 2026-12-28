(** The frame and register allocators both compute
    [[live|liveness]] by iteration. They double the
    allowed number of rounds at each level of recursion.
    We prove that the budget suffices by counting blocks
    for one temporary at a time.

    Once a round leaves a temporary's live set unchanged,
    that set cannot change again. A temporary added in
    the last round must therefore have gained at least
    one block in every earlier round. *)

From Stdlib Require Import List Bool ZArith Lia.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Rounds.
Context {state temp : Type}.
Variable step : state -> state * bool.

Fixpoint iterate (fuel : nat) (s : state) :=
  match fuel with
  | O => step s
  | S k => let r := iterate k s in
           if snd r then iterate k (fst r) else r
  end.

Lemma iterate_preserves (P : state -> Prop) fuel :
  (forall s, P s -> P (fst (step s))) ->
  forall s, P s -> P (fst (iterate fuel s)).
Proof.
  intro Round. induction fuel as [|k IH]; intros s Good; [now apply Round|].
  cbn [iterate]. destruct (snd (iterate k s)); auto.
Qed.

Variable regular : state -> Prop.
Variable height : state -> temp -> Z.

Definition advances s t := height s t < height (fst (step s)) t.

Record round_properties : Prop := {
  regular_step : forall s, regular s -> regular (fst (step s));
  changed : forall s, regular s -> snd (step s) = true -> exists t, advances s t;
  finished : forall s, regular s -> snd (step s) = false -> forall t, ~ advances s t;
  propagates : forall s t, regular s -> advances (fst (step s)) t -> advances s t
}.

(** ## Progress across two halves

    A round either finishes all the sets or makes
    progress on at least one of them. We count the
    rounds paid for by a single set if it changes
    again after the first half. *)

Record progress s (r : state * bool) (rounds : Z) : Prop := {
  preserved : regular (fst r);
  began : forall t, height s t < height (fst r) t -> advances s t;
  continues : forall t, advances (fst r) t -> height s t + rounds <= height (fst r) t;
  changing : snd r = true -> exists t, height s t + rounds <= height (fst r) t;
  complete : snd r = false -> forall t, ~ advances (fst r) t
}.

Hypothesis Rules : round_properties.

Lemma one_round s : regular s -> progress s (step s) 1.
Proof.
  intro Ok. constructor.
  - exact (regular_step Rules s Ok).
  - intros t H. exact H.
  - intros t Next. pose proof (propagates Rules s t Ok Next) as Earlier.
    unfold advances in Earlier. lia.
  - intro Flag. destruct (changed Rules _ Ok Flag) as [t More].
    unfold advances in More. exists t. lia.
  - intros Stop t Later.
    exact (finished Rules _ Ok Stop t (propagates Rules _ t Ok Later)).
Qed.

Lemma two_halves s r u rounds :
  0 < rounds -> progress s r rounds -> progress (fst r) u rounds ->
  progress s u (2 * rounds).
Proof.
  intros Positive [First Begin Continue Change Done] [Last Begin' Continue' Change' Done'].
  assert (Across : forall t, height (fst r) t + rounds <= height (fst u) t ->
    height s t + 2 * rounds <= height (fst u) t).
  { intros t H. specialize (Continue t (Begin' t ltac:(lia))). lia. }
  constructor.
  - exact Last.
  - intros t More. apply Begin.
    destruct (Z_lt_ge_dec (height (fst r) t) (height (fst u) t)) as [Later|Same].
    + specialize (Continue t (Begin' t Later)). lia.
    + lia.
  - intros t Later. exact (Across t (Continue' _ Later)).
  - intro Flag. destruct (Change' Flag) as [t More]. exists t. now apply Across.
  - exact Done'.
Qed.

Lemma stopped_early s r rounds :
  progress s r rounds -> snd r = false -> progress s r (2 * rounds).
Proof.
  intros [Ok Begin _ _ Done] Stop.
  constructor; try assumption.
  - intros t Later. now destruct (Done Stop t Later).
  - congruence.
Qed.

Theorem iteration_progress fuel s :
  regular s -> progress s (iterate fuel s) (2 ^ Z.of_nat fuel).
Proof.
  revert s. induction fuel as [|k IH]; intros s Good; [now apply one_round|].
  cbn [iterate]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  pose proof (IH _ Good) as First.
  destruct (snd (iterate k s)) eqn:Change.
  - apply (two_halves _ _ _ _ (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) First).
    exact (IH _ (preserved _ _ _ First)).
  - exact (stopped_early _ _ _ First Change).
Qed.

Theorem iteration_finishes fuel s bound :
  regular s -> bound < 2 ^ Z.of_nat fuel ->
  (forall u t, regular u -> 0 <= height u t <= bound) ->
  snd (iterate fuel s) = false.
Proof.
  intros Ok Enough Range. pose proof (iteration_progress fuel s Ok) as Progress.
  destruct (snd (iterate fuel s)) eqn:Change; [|reflexivity].
  destruct (changing _ _ _ Progress Change) as [t More].
  pose proof (Range _ t (preserved _ _ _ Progress)).
  pose proof (Range _ t Ok). lia.
Qed.

End Rounds.
