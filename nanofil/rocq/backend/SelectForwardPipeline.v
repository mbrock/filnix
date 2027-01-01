(** A reused access may rely on a later read or on the homes saved
    at a [[check]]. Both default pipelines produce checks that can
    start the second test. Three optional passes introduce checks
    that cannot start it. Neither result guarantees that the homes
    survive until the access. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate Transport Evidence Dominance.
From Backend Require Import Checks CheckReuse CheckRenew HalfCheck Schedule CheckGuard CheckHoist
  FreshChecks SelectForwardWindow.
From Backend Require CheckReuseProof CheckRenewProof HalfCheckProof ScheduleProof CheckGuardProof
  CheckHoistProof Pizlonate PizlonateProof PizlonateEvidenceProof SelectForwardSource LocatedForward LocatedAllocation.
Import ListNotations.

Definition allowed mode i : Prop := match i with
  | Let _ _ (CheckAhead _ _ _ _ _) _ => mode = CMSchedule
  | Let _ _ (SpanTest _ _ | RenewIf _ _ _ _) _ => mode = CMGuard
  | Let _ _ (Limit _ | CheckLimit _ _ _ _) _ => mode = CMHoist
  | _ => True end.

Definition body mode f := forall b i, In b (fn_blocks f) -> In i (b_insts b) -> allowed mode i.

Lemma back {X : Type} (R : X -> X -> Prop) xs ys y : Forall2 R xs ys -> In y ys ->
  exists x, In x xs /\ R x y.
Proof.
  intro P. induction P as [|a b xs ys H P IH]; [contradiction|]. intros [<-|Y].
  - exists a. split; [now left|exact H].
  - destruct (IH Y) as (x & I & E). exists x. split; [now right|exact E].
Qed.

Lemma paired mode f g rel : ScheduleProof.paired_func rel f g ->
  (forall i t, rel i t -> allowed mode i -> allowed mode t) -> body mode f -> body mode g.
Proof.
  intros (_ & _ & _ & _ & Bs) Keep Old c t C T.
  destruct (back _ _ _ _ Bs C) as (b & B & _ & _ & _ & Is).
  destruct (back _ _ _ _ Is T) as (i & I & E). exact (Keep i t E (Old b i B I)).
Qed.

Lemma renew mode dist f : body mode f -> body mode (renew_checks_func dist f).
Proof.
  apply (paired _ _ _ CheckRenewProof.shape (CheckRenewProof.func_shape dist f)).
  intros i t [<-|(q & ahi & lo & hi & r & al & a & p & _ & ->)] H; [exact H|destruct a; exact I].
Qed.

Lemma half mode f : body mode f -> body mode (half_checks_func f).
Proof.
  apply (paired _ _ _ half_refines_inst (HalfCheckProof.half_checks_func_refines f)).
  intros i t [<-|(q & bd & lo & hi & r & al & src & p & _ & ->)] H; [exact H|exact I].
Qed.

(** Each loop pass appends a computation to the preheader. Only
    the checks inside the loop can become new proof producers. *)
Lemma guard f : body CMGuard f -> body CMGuard (guard_checks_func f).
Proof.
  destruct (CheckGuardProof.function_plan f) as [->|(doms & sites & guards & _ & _ & _ & _ & ->)]; [auto|].
  intros Old c t C T. apply in_map_iff in C as (b & <- & B). apply in_app_or in T as [T|T].
  - destruct (back _ _ _ _ (CheckGuardProof.guarded_shape _ _ _ _) T) as (i & At & [<-|(? & ? & ? & ? & ? & ? & ? & _ & ->)]).
    + exact (Old b i B At).
    + reflexivity.
  - apply in_map_iff in T as (gd & <- & _). reflexivity.
Qed.

Lemma hoist f : body CMHoist f -> body CMHoist (hoist_checks_func f).
Proof.
  destruct (CheckHoistProof.function_plan f) as [->|(doms & sites & limits & _ & _ & _ & _ & ->)]; [auto|].
  intros Old c t C T. apply in_map_iff in C as (b & <- & B). apply in_app_or in T as [T|T].
  - destruct (back _ _ _ _ (CheckHoistProof.limited_shape _ _ _ _) T) as (i & At & [<-|(? & ? & ? & ? & ? & ? & ? & _ & ->)]).
    + exact (Old b i B At).
    + reflexivity.
  - apply in_map_iff in T as (ld & <- & _). reflexivity.
Qed.

(** The scheduler can restore a widened check after trying a renewal.
    Either choice keeps the restrictions of the widened function. *)
Lemma schedule f : body CMSchedule f -> body CMSchedule (schedule_checks_func f).
Proof.
  intro Old. assert (Wide : body CMSchedule (widened_func f)).
  { eapply paired; [exact (ScheduleProof.widened_layout f)| |exact Old].
    intros i t [<-|(? & ? & ? & ? & ? & ? & ? & _ & -> & _)] H; [exact H|reflexivity]. }
  unfold schedule_checks_func,repointed_func. set (g := widened_func f) in *.
  destruct (moved_pairs_blocks _ _) as [|pair pairs]; [now apply renew|].
  intros c t C T. cbn [fn_blocks] in C.
  destruct (ScheduleProof.renewal_layout RNAny g ltac:(discriminate)) as (_ & _ & _ & _ & Bs).
  revert C. clear Old. unfold body in Wide.
  match goal with |- In _ (repointed_or_restored_blocks ?m ?n ?r _ _) -> _ =>
    generalize r; generalize m; generalize n end. intros fuel bad moved.
  revert Wide. induction Bs as [|b d xs ys (_ & _ & _ & Is) Bs IH]; intros Wide.
  - contradiction.
  - cbn [repointed_or_restored_blocks]. intros [Eq|More].
    + subst c. cbn [b_insts] in T. specialize (Wide b). revert T.
      assert (All : forall i, In i (b_insts b) -> allowed CMSchedule i) by (intros i At; apply Wide; auto; now left).
      clear Wide IH. revert All. induction Is as [|i u ins us R Is Next]; [intros _; contradiction|].
      intros All [Eq|Rest]; [|exact (Next (fun j J => All j (or_intror J)) Rest)].
      change (ScheduleProof.restored_point bad fuel moved i u = t) in Eq. subst t.
      destruct (ScheduleProof.restored_choice bad fuel moved i u) as [-> | ->]; [exact (All i (or_introl eq_refl))|].
      destruct R as [<-|(? & ? & ? & ? & ? & ? & ? & ? & _ & _ & ->)]; [|exact I].
      specialize (All i (or_introl eq_refl)). destruct i; try exact All. destruct k; try exact All.
      destruct o; try exact All. destruct args as [|[| |] [|v [|]]]; exact I.
    + apply IH; [intros b' j B J; exact (Wide b' j (or_intror B) J)|exact More].
Qed.

(** Reuse removes checks before any of the other passes run. It
    leaves the remaining instructions free of staged checks. *)
Lemma initial mode md f : unstaged_checks_module md = true -> In (IFunc f) md -> body mode f.
Proof.
  intros U F b i B At. unfold unstaged_checks_module in U. rewrite forallb_forall in U.
  specialize (U _ F). change (unstaged_checks_func f = true) in U.
  unfold unstaged_checks_func in U. rewrite forallb_forall in U. specialize (U _ B).
  rewrite forallb_forall in U. specialize (U _ At). destruct i; try exact I. destruct o; discriminate || exact I.
Qed.

Theorem pipeline mode md f : unstaged_checks_module md = true ->
  In (IFunc f) (checks_module mode md) -> body mode f.
Proof.
  intros U F. destruct mode; cbv beta iota delta [checks_module combined_module forwarded_module renewed_module reused_module] in F.
  all: repeat match type of F with
    | In _ (half_checks_module _) => apply in_map_iff in F as ([g| | |] & E & F); try discriminate; injection E as <-; apply half
    | In _ (guard_checks_module _) => apply in_map_iff in F as ([g| | |] & E & F); try discriminate; injection E as <-; apply guard
    | In _ (hoist_checks_module _) => apply in_map_iff in F as ([g| | |] & E & F); try discriminate; injection E as <-; apply hoist
    | In _ (schedule_checks_module _) => apply in_map_iff in F as ([g| | |] & E & F); try discriminate; injection E as <-; apply schedule
    | In _ (renew_checks_module _ _) => apply in_map_iff in F as ([h| | |] & E & F); try discriminate; injection E as <-; apply renew
    end.
  all: eapply initial; [|exact F]; first [exact U|now apply CheckRenewProof.reuse_checks_preserves_unstaged].
Qed.

(** Lowering can discard a span test or a limit calculation, or
    replace a check that reads its result. Only the guard and hoist
    passes introduce those instructions. All other pipelines retain
    the reads that the allocation proof expects. *)
Theorem retained mode md : unstaged_checks_module md = true ->
  mode <> CMGuard -> mode <> CMHoist -> LocatedAllocation.no_dropped_reads (checks_module mode md).
Proof.
  intros U Guard Hoist f pl rc bs b i F _ _ _ B At.
  pose proof (pipeline _ _ _ U F b i B At) as Kind.
  destruct i; try exact I. destruct o; try contradiction; destruct k; exact I.
Qed.

(** The lookup here is the one that identifies the donor of a reused
    access. Its proof name cannot pick up a seed from a different
    check on the same pointer. *)
Theorem producer mode md f p q d : unstaged_checks_module md = true ->
  let out := checks_module mode md in
  valid out = Some true -> In (IFunc f) out -> LocatedForward.source f q p = true ->
  lookup q (single_definitions f) = Some (DInst d) ->
  allowed mode d /\ starts_check p q d = match d with Let _ _ o _ => seed_op o | _ => false end.
Proof.
  intros U out V M S D. destruct (CheckReuseProof.once_instruction _ _ _ D) as (b & B & At).
  split; [exact (pipeline _ _ _ U M b d B At)|]. unfold LocatedForward.source in S. cbv zeta in S.
  rewrite D in S. destruct (check_fact d) as [fa|] eqn:Fact; [|discriminate].
  destruct (f_p fa) eqn:Ptr; try discriminate. rewrite !andb_true_iff,!name_eqb_true in S.
  destruct S as [[<- <-] _]. exact (proj2 (proj2 (SelectForwardSource.producer _ _ _ _ _ _ V M B At Fact Ptr))).
Qed.

Theorem defaults input checked md level f p q d :
  PizlonateEvidenceProof.valid_unchecked_module input -> Pizlonate.pizlonate_module input = Some checked ->
  decode_module checked = Some md -> let out := checks_module (opt_checks level) md in
  valid out = Some true -> In (IFunc f) out -> LocatedForward.source f q p = true ->
  lookup q (single_definitions f) = Some (DInst d) -> starts_check p q d = true.
Proof.
  intros Input Run Dec out V M S D.
  pose proof (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec) as U.
  destruct (producer _ _ _ _ _ _ U V M S D) as [Mode ->].
  unfold LocatedForward.source in S. cbv zeta in S. rewrite D in S.
  destruct d; try discriminate. destruct k; try discriminate. destruct o; try reflexivity; try discriminate.
  all: destruct level; discriminate Mode.
Qed.
