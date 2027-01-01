(** The frame allocator can reuse storage across a function, but all
    parameters are live together at entry. Each incoming word therefore
    needs a different register or stack slot. A pointer needs two homes
    because its [[capability]] stays in a root. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Semantics.
From Backend Require Import Plan FrameSlots Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedOverlap Amd64AllocatedOffsets Amd64AllocatedPoints
  Amd64AllocatedTouches Amd64AllocatedCoverage Amd64EmitFrame Amd64EmitAllocation
  Amd64AllocatedState Amd64EmitEdges Amd64EmitPools LocatedSharedCaps.
From Backend Require LocatedBindings LocatedSlots Amd64WordCompiler SelectPollLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition input f n := In n (map snd (fn_params f)).

Lemma together f n m : input f n -> input f m ->
  overlap f 0 (fun a => a = n \/ a = m).
Proof.
  intros N M bs rs _ _ R. split; [exact (ranges_ordered _ _ _ R)|].
  intros r I E. destruct (Liveness.temp_liveness bs) as [[lin lout]|] eqn:Live.
  2: { unfold temp_ranges in R. rewrite Live in R. discriminate. }
  eapply ranges_cover_point; [exact Live|exact R|exact I|]. apply spans_here, parameter_touch.
  unfold body_params. destruct (variadic_func f); [rewrite map_app; apply in_or_app; left|];
    destruct E as [->| ->]; assumption.
Qed.

Lemma no_copy f n q : input f n -> ~ copies f n q.
Proof.
  intros N [_ (op & args & Only)]. apply in_map_iff in N as (p & <- & I).
  assert (In (snd p,DParam) (all_defs f)) as A by
    (apply in_or_app; left; apply in_map_iff; exists p; auto).
  pose proof (only_def _ _ _ _ Only A). discriminate.
Qed.

Inductive belongs (f : func) : key -> Prop :=
| payload n : input f n -> belongs f (KTmp n)
| root n : In (P,n) (fn_params f) -> belongs f (KLower (KTmp n))
| thread : belongs f KThread.

Lemma pointer f n : In (P,n) (fn_params f) -> input f n /\ In (n,P) (temp_defs f).
Proof.
  intro I. split; [apply in_map_iff|apply in_or_app; left; apply in_map_iff]; exists (P,n); auto.
Qed.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.

Lemma separated a b d : belongs f a -> belongs f b ->
  slot (rc_cx rc) a = Some d -> slot (rc_cx rc) b = Some d -> a = b.
Proof.
  intros A B X Y. pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & _ & _ & _ & Eq).
  pose proof (thread_at _ _ Ready) as T.
  assert (Only : slot (rc_cx rc) KThread = Some d -> a = b).
  { intro H. rewrite T in H. injection H as <-. rewrite (thread_only _ _ Ready _ X). symmetry. now apply (thread_only _ _ Ready). }
  destruct A as [n N|n N|], B as [m D|m D|]; try (apply Only; assumption).
  all: rewrite Eq in X,Y.
  - destruct (allocated_offset_source _ (rev' ns) cm rm _ _ _ (entry_locals _ _ _ _ V M L) X Y)
      as (src & U & W). f_equal. exact (lowered_sources _ _ _ _ _ L (together _ _ _ N D) n m src
        (or_introl eq_refl) (or_intror eq_refl) U W).
  - destruct (pointer _ _ D) as [_ Def]. destruct (pointer_slots _ _ _ _ (rev' ns) cm rm _ V M L Def)
      as (off & E & Apart & _). exfalso. apply (Apart n). change (slot (rc_cx (build_rctx (entry_plan f pl) (rev' ns) cm rm)) (KLower (KTmp m)) = Some d) in Y.
    rewrite E in Y. injection Y as <-. exact X.
  - destruct (pointer _ _ N) as [_ Def]. destruct (pointer_slots _ _ _ _ (rev' ns) cm rm _ V M L Def)
      as (off & E & Apart & _). exfalso. apply (Apart m). change (slot (rc_cx (build_rctx (entry_plan f pl) (rev' ns) cm rm)) (KLower (KTmp n)) = Some d) in X.
    rewrite E in X. injection X as <-. exact Y.
  - destruct (name_eqb n m) eqn:E; [apply term_eqb_eq in E; now subst m|].
    assert (Ne : n <> m) by (intros ->; unfold name_eqb in E; now rewrite term_eqb_refl in E).
    destruct (allocated_offset_source _ (rev' ns) cm rm _ _ _ (entry_locals _ _ _ _ V M L) X Y)
      as (src & U & W). apply pointer in N as [N _]. apply pointer in D as [D _].
    destruct (classify_sources _ _ _ _ _ _ L Ne U W) as [Pool|[Q|[Q|(q & Q & _)]]].
    + exact (False_rect _ (Ne (pooled_apart _ _ _ _ _ _ L (together _ _ _ N D) Pool))).
    + contradiction (no_copy _ _ _ N Q).
    + contradiction (no_copy _ _ _ D Q).
    + contradiction (no_copy _ _ _ N Q).
Qed.

Lemma defined n : input f n -> exists k, In (n,k) (temp_defs f) /\ proof_class k = false.
Proof.
  intro N. apply in_map_iff in N as ([k a] & <- & I). exists k. split.
  - apply in_or_app. left. apply in_map_iff. exists (k,a). auto.
  - destruct (LocatedBindings.restrictions _ _ V M) as [R _]. apply andb_true_iff in R as [R _].
    apply forallb_forall with (x:=(k,a)) in R; [now apply negb_true_iff in R|exact I].
Qed.

Lemma registers n m r : input f n -> input f m ->
  nm_find n (rc_reg rc) = Some r -> nm_find m (rc_reg rc) = Some r -> n = m.
Proof.
  intros N D. destruct (name_eqb n m) eqn:E; [intros; now apply term_eqb_eq|].
  assert (Ne : n <> m) by (intros ->; unfold name_eqb in E; now rewrite term_eqb_refl in E).
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Num & _ & Pass & Eq).
  pose proof (any_assignment _ _ _ _ _ _ _ _ _ (rc_framed rc) V M L Num Pass) as Facts.
  destruct (defined _ N) as (k & I & K), (defined _ D) as (h & J & H).
  destruct (checked_home _ _ _ _ _ _ _ Facts _ _ I K) as (i & A & _),
    (checked_home _ _ _ _ _ _ _ Facts _ _ J H) as (j & B & _).
  rewrite Eq at 1 2. rewrite (assigned_registers _ _ _ _ _ _ _ _ _ _ _ Num A),
    (assigned_registers _ _ _ _ _ _ _ _ _ _ _ Num B). intros X Y. exfalso.
  eapply (parameter_registers _ _ _ _ _ _ _ _ _ V M L Num Pass n m i j r); try eassumption.
  all: unfold body_params; destruct (variadic_func f); [rewrite map_app; apply in_or_app; left|]; assumption.
Qed.

Definition place (k : key) (x : hreg + Z) := match x with
  | inl r => exists n, k = KTmp n /\ nm_find n (rc_reg rc) = Some r
  | inr d => slot (rc_cx rc) k = Some d end.

Lemma exists_place k : belongs f k -> exists x, place k x.
Proof.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Num & _ & Pass & Eq).
  intros [n N|n N|].
  - destruct (defined _ N) as (h & I & H).
    pose proof (proj2 (assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) _ _ V M L Num Pass I H)) as Home.
    rewrite <- Eq in Home. unfold usable_home in Home. destruct (nm_find _ _) as [r|] eqn:R.
    + exists (inl r),n. auto.
    + destruct Home as (d & S & _). now exists (inr d).
  - destruct (pointer_slots _ _ _ _ (rev' ns) cm rm _ V M L (proj2 (pointer _ _ N))) as (d & S & _).
    exists (inr d). cbn [place]. rewrite Eq. exact S.
  - exists (inr (thread_offset rc)). exact (thread_at _ _ (SelectPollLayout.ready _ _ _ _ _ V M L C)).
Qed.

Lemma unique a b x : belongs f a -> belongs f b -> place a x -> place b x -> a = b.
Proof.
  destruct x as [r|d]; [|exact (separated _ _ d)].
  intros A B (n & -> & X) (m & -> & Y). inversion A; inversion B; subst. f_equal. eapply registers; eassumption.
Qed.
End Function.
