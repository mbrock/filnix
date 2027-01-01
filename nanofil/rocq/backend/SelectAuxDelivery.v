(** A callee leaves the arrays in the caller's [[frame]] intact, but a
    collection can change the heap during the call. We check that
    the collector still knows each object the arrays point to. *)
From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Machine Amd64Word Amd64Memory SelectRep SelectRuntime SelectRetained
  SelectMap SelectMapKeep SelectAuxKeep SelectFramedSafety.
Local Open Scope Z_scope.

Lemma resume_arrays w base s K m v K' m' W :
  tls s = tls base -> stack s <= stack base -> surviving s v -> metadata_kept w base s -> metadata_kept w base v ->
  context_slots w base K m s (stack s+8) -> top_link base v = top_link base s ->
  kept_entries W s K m K' m' ->
  mapped_aux w base K' m' v (top_link base v) (word_at v (top_link base v+8)).
Proof.
  intros TLS Low Kept Init Done Before Head [More Handles]. unfold context_slots in Before.
  assert (Meta : metadata_kept w s v).
  { intros x X. destruct (Init x X), (Done x X). split; congruence. }
  rewrite Head. set (h := top_link base s) in *.
  destruct Before as (((ls & End) & Frames) & _ & Rows & Cover).
  assert (Same : forall p o, frame_chain s h (word_at s (h+8)) p o -> linked_frame s (saved_origin s) p o).
  { intros p o L. assert (NZ : h <> 0) by (clear -L; induction L; assumption).
    assert (Top : top s = h) by (change (top_link s s = top_link base s); unfold top_link; now rewrite TLS).
    unfold saved_origin,linked_frame. rewrite Top,(proj2 (Z.eqb_neq _ _) NZ). exact L. }
  destruct (same_chain s v h (word_at s (h+8)) ls End) as [_ Lift].
  { intros p o L. destruct (Kept _ _ (Same _ _ L)) as (A & B & _). auto. }
  assert (Back : forall p o, frame_chain v h (word_at v (h+8)) p o -> frame_chain s h (word_at s (h+8)) p o).
  { intros p o L. assert (NZ : h <> 0) by (clear -L; induction L; assumption).
    rewrite (proj1 (proj2 (Kept _ _ (Same _ _ (current _ _ _ NZ))))) in L. now apply Lift. }
  split; intros p o L; pose proof (Back _ _ L) as Old;
    destruct (Frames _ _ Old) as (_ & _ & _ & _ & _ & _ & List & _);
    destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C);
    destruct (Rows _ _ Old) as [Bound Prior]; unfold aux_index; cbn zeta;
    rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))).
  1: split; [exact Bound|].
  all: intros i I; destruct (Prior i I) as (Valid & Away & Items);
    assert (Keep : forall q, aux_locations s (p+16+8*i) q -> same_word s v q) by
      (intros q Q; apply (proj2 (proj2 (Kept _ _ (Same _ _ Old)))); exists i; split; [exact I|];
       split; [eapply lower_floor; [|exact Valid]; lia|exact Q]);
    destruct (array_kept _ _ _ _ _ _ (proj1 (C 16 ltac:(auto))) Valid Keep) as [Good Loc].
  2: { intros q Q. exact (Cover _ _ Old i I q (proj1 (Loc _) Q)). }
  split; [exact Good|]. split; [intros q Q; exact (Away _ (proj1 (Loc _) Q))|].
  rewrite (proj1 (Keep _ (or_introl eq_refl))). intro NZ.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))). intros j Range.
  rewrite (proj1 (Keep _ (or_intror (conj NZ (or_intror (ex_intro _ j (conj Range eq_refl))))))).
  destruct (Items NZ j Range) as [Z|[(id & obj & EqId & Live & At)|[Fn|[[E Header]|[Opaque|(k & id & Held & EqId)]]]]].
  - now left.
  - right. left. exists id. assert (Pin : frozen (private (registered_frame W)) s (addr id)).
    { exists p,o. split; [exact (Same _ _ Old)|]. exists i. right. split; [exact I|]. split; [exact NZ|].
      exists j. split; [exact Range|now rewrite EqId]. }
    destruct (More _ Pin id obj eq_refl Live At) as [KeptId [r R]]. exists r. auto.
  - right. right. now left.
  - right. right. right. left. split; [exact E|]. rewrite E in Header |- *. now apply (keep_singleton w s).
  - right. right. right. right. left. exact (keep_opaque _ _ _ _ Meta Opaque).
  - right. right. right. right. right. exists k,id. split; [|exact EqId]. apply Handles; [|exact Held].
    exists p,o. split; [exact (Same _ _ Old)|]. exists i. right. split; [exact I|]. split; [exact NZ|].
    exists j. split; [exact Range|now rewrite EqId].
Qed.
