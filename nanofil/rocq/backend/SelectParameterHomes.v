(** The frame allocator can reuse storage across a function, but all
    parameters are live together at entry. Each incoming word therefore
    needs a different register or stack slot. A pointer needs two homes
    because its [[capability]] stays in a root. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Semantics.
From Backend Require Import Plan FrameSlots Abi Layout Regs Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedOverlap Amd64AllocatedOffsets Amd64AllocatedPoints
  Amd64AllocatedTouches Amd64AllocatedCoverage Amd64EmitFrame Amd64EmitAllocation
  Amd64AllocatedState Amd64EmitEdges Amd64EmitPools LocatedSharedCaps LocatedAllocation Amd64AllocatedChoice Amd64AllocatedDefs.
From Backend Require LocatedCuts Amd64AllocatedClasses Amd64AllocatedDestination LocatedBindings LocatedSlots Amd64WordCompiler SelectPollLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition input f n := In n (map snd (body_params f)).

Lemma together f n m : input f n -> input f m ->
  overlap f 0 (fun a => a = n \/ a = m).
Proof.
  intros N M bs rs _ _ R. split; [exact (ranges_ordered _ _ _ R)|].
  intros r I E. destruct (Liveness.temp_liveness bs) as [[lin lout]|] eqn:Live.
  2: { unfold temp_ranges in R. rewrite Live in R. discriminate. }
  eapply ranges_cover_point; [exact Live|exact R|exact I|]. apply spans_here, parameter_touch.
  destruct E as [->| ->]; assumption.
Qed.


Inductive belongs (f : func) : key -> Prop :=
| payload n : input f n -> belongs f (KTmp n)
| root n : In (P,n) (body_params f) -> belongs f (KLower (KTmp n))
| thread : belongs f KThread.

Lemma pointer f n : In (P,n) (body_params f) -> input f n /\ In (n,P) (function_temps f).
Proof.
  intro I. split; [apply in_map_iff|apply in_or_app; left; apply in_map_iff]; exists (P,n); auto.
Qed.

Section Function.
Context (md : Syntax.module) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function (module_symbols md) f = Some pl.
Hypothesis C : allocated_context (module_symbols md) f pl = Some rc.

Local Lemma no_copy n q : input f n -> ~ copies f n q.
Proof.
  intros N Copy. assert (D : In n (map snd (fn_params f)) \/ n = va_snapshot).
  { unfold input,body_params in N. destruct (variadic_func f) in N; [|now left].
    rewrite map_app,in_app_iff in N. cbn in N. intuition congruence. }
  destruct (initial_history _ _ [] V M _ _ Copy D) as (a & b & c & Bad & _). discriminate.
Qed.

Local Lemma roots names cm rm n : In (n,P) (function_temps f) ->
  let cx := rc_cx (build_rctx (entry_plan f pl) names cm rm) in
  exists d, slot cx (KLower (KTmp n)) = Some d /\ forall m, slot cx (KTmp m) <> Some d.
Proof.
  intro I. pose proof (LocatedSlots.body_root _ _ _ _ _ V M L I) as Root.
  destruct (Amd64AllocatedDestination.allocated_root _ names cm rm _ Root) as [d S].
  exists d. split; [exact S|]. intros m H. exact (Amd64AllocatedDestination.address_apart _ _ _ _ _ _ _
    (entry_locals _ _ _ _ V M L) Root H S).
Qed.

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
  - destruct (pointer _ _ D) as [_ Def]. destruct (roots (rev' ns) cm rm _ Def)
      as (off & E & Apart). exfalso. apply (Apart n). change (slot (rc_cx (build_rctx (entry_plan f pl) (rev' ns) cm rm)) (KLower (KTmp m)) = Some d) in Y.
    rewrite E in Y. injection Y as <-. exact X.
  - destruct (pointer _ _ N) as [_ Def]. destruct (roots (rev' ns) cm rm _ Def)
      as (off & E & Apart). exfalso. apply (Apart m). change (slot (rc_cx (build_rctx (entry_plan f pl) (rev' ns) cm rm)) (KLower (KTmp n)) = Some d) in X.
    rewrite E in X. injection X as <-. exact Y.
  - destruct (name_eqb n m) eqn:E; [apply term_eqb_eq in E; now subst m|].
    assert (Ne : n <> m) by (intros ->; unfold name_eqb in E; now rewrite term_eqb_refl in E).
    destruct (allocated_offset_source _ (rev' ns) cm rm _ _ _ (entry_locals _ _ _ _ V M L) X Y)
      as (src & U & W). apply pointer in N as [N _]. apply pointer in D as [D _].
    destruct (classify_sources _ _ _ _ _ _ L Ne U W) as [Pool|[Q|[Q|(q & Q & _)]]].
    + exact (False_rect _ (Ne (pooled_apart _ _ _ _ _ _ L (together _ _ _ N D) Pool))).
    + contradiction (no_copy _ _ N Q).
    + contradiction (no_copy _ _ D Q).
    + contradiction (no_copy _ _ N Q).
Qed.

Lemma defined n : input f n -> exists k, In (n,k) (function_temps f) /\ proof_class k = false.
Proof.
  intro N. apply in_map_iff in N as ([k a] & <- & I). exists k. split.
  - apply in_or_app. left. apply in_map_iff. exists (k,a). auto.
  - unfold body_params in I. destruct (variadic_func f) in I; [apply in_app_iff in I as [I|[E|[]]]; [|injection E as <- <-; reflexivity]|].
    all: destruct (LocatedBindings.restrictions _ _ V M) as [R _]; apply andb_true_iff in R as [R _];
      apply forallb_forall with (x:=(k,a)) in R; [now apply negb_true_iff in R|exact I].
Qed.

Local Lemma index tm cm ns count : numbering f = (tm,cm,ns,count) -> forall n, input f n ->
  exists i, nm_find n tm = Some i /\ nth_error (rev' ns) i = Some n /\ value_index cm i.
Proof.
  intros Num n N. destruct (defined _ N) as (k & I & K).
  pose proof (Amd64AllocatedClasses.numbered_definition f n k I) as D. unfold numbering in Num. rewrite Num in D.
  destruct D as (i & j & Id & At & T & J). exists i. split; [exact Id|]. split; [exact At|].
  pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) I J) as E. subst j. now exists k.
Qed.

Lemma registers n m r : input f n -> input f m ->
  nm_find n (rc_reg rc) = Some r -> nm_find m (rc_reg rc) = Some r -> n = m.
Proof.
  intros N D. destruct (name_eqb n m) eqn:E; [intros; now apply term_eqb_eq|].
  assert (Ne : n <> m) by (intros ->; unfold name_eqb in E; now rewrite term_eqb_refl in E).
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Num & _ & Pass & Eq).
  destruct (index _ _ _ _ Num _ N) as (i & A & _), (index _ _ _ _ Num _ D) as (j & B & _).
  rewrite Eq at 1 2. rewrite (assigned_registers _ _ _ _ _ _ _ _ _ _ _ Num A),
    (assigned_registers _ _ _ _ _ _ _ _ _ _ _ Num B). intros X Y. exfalso.
  eapply (parameter_registers _ _ _ _ _ _ _ _ _ V M L Num Pass n m i j r); try eassumption.
Qed.

Definition place (k : key) (x : hreg + Z) := match x with
  | inl r => exists n, k = KTmp n /\ nm_find n (rc_reg rc) = Some r
  | inr d => slot (rc_cx rc) k = Some d end.

Lemma exists_place k : belongs f k -> exists x, place k x.
Proof.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Num & _ & Pass & Eq).
  intros [n N|n N|].
  - destruct (index _ _ _ _ Num _ N) as (i & Id & Name & Typed).
    pose proof (Amd64AllocatedDefs.live_homes _ _ _ rm [i] L) as Homes. unfold numbering in Num. rewrite Num in Homes.
    destruct (Homes ltac:(intros j [<-|[]]; exact Typed) i (or_introl eq_refl)) as (m & At & Home).
    rewrite Name in At. injection At as <-. unfold numbered_home,numbered_location,key_pm_loc in Home.
    destruct (nm_find n (rc_reg rc)) as [r|] eqn:R.
    + exists (inl r),n. auto.
    + rewrite Eq in R. change (nm_find n (rc_reg (build_rctx (entry_plan f pl) (rev' ns) cm rm)) = None) in R.
      unfold entry_plan in R. rewrite R in Home. destruct (slot _ _) as [d|] eqn:S; [exists (inr d); cbn [place]; rewrite Eq; exact S|discriminate].
  - destruct (roots (rev' ns) cm rm _ (proj2 (pointer _ _ N))) as (d & S & _).
    exists (inr d). cbn [place]. rewrite Eq. exact S.
  - exists (inr (thread_offset rc)). exact (thread_at _ _ (SelectPollLayout.ready _ _ _ _ _ V M L C)).
Qed.

Lemma unique a b x : belongs f a -> belongs f b -> place a x -> place b x -> a = b.
Proof.
  destruct x as [r|d]; [|exact (separated _ _ d)].
  intros A B (n & -> & X) (m & -> & Y). inversion A; inversion B; subst. f_equal. eapply registers; eassumption.
Qed.
End Function.
