(** The [[validator]] can accept a check that covers more bytes
    than the first access needs. Fusion tests the entire span.
    Later loads or stores can then use the same proof at other
    offsets in the object.

    A scheduled [[check_ahead]] also records how many bytes the
    first access needs. If only the extra bytes fail, the native
    code branches immediately. The IR binds the proof and marks
    the current frame for a deferred [[trap]]. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate Coverage Doomed.
From Backend Require Fuse.
From Backend Require Import Plan Layout Amd64Machine Amd64Checks Amd64Access
  Amd64Flow Amd64IR Amd64Pair Amd64ReusedEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The validated span

    A heap access fused with its check starts at byte zero. The
    validator tells us how many bytes it can transfer, which
    rights it has and whether its alignment follows from the
    original check. *)

Lemma emitted_span side n rights al :
  Fuse.emitted_check (aligned_check side n rights al) = true <-> supported_check n al.
Proof.
  destruct side; cbn [Fuse.emitted_check aligned_check];
    rewrite !andb_true_iff, !orb_true_iff, !Z.eqb_eq, Z.ltb_lt, Z.leb_le;
    unfold supported_check; intuition lia.
Qed.

Definition covers_operand x need n rights al :=
  let sz := Validate.access_size_align x in
  fst sz <= n /\ Validate.rights_allow rights need = true /\ al mod snd sz = 0.

Local Lemma proof_covers raw q x need n rights al :
  Validate.raw_access raw = Some (q,x,0,need) ->
  Validate.proof_use raw q 0 n rights al = true ->
  covers_operand x need n rights al.
Proof.
  intros Access Use.
  assert (Covered : Validate.covered_access raw q 0 n rights al = true).
  { unfold Validate.proof_use in Use. destruct raw; try discriminate Access;
      now apply andb_true_iff in Use as [Use _]. }
  unfold Validate.covered_access in Covered. rewrite Access in Covered.
  unfold covers_operand. destruct (Validate.access_size_align x) as [size align].
  repeat rewrite andb_true_iff in Covered.
  destruct Covered as [[[[[_ _] Size] Al] _] Right].
  apply Z.leb_le in Size. apply Z.eqb_eq in Al. cbn [fst snd]. auto.
Qed.

(** Both full and half checks require a proof use in the next
    instruction. The backend further restricts the size of the
    immediate and the alignments it can test. *)
Lemma accepted_span src p q earlier side n rights al raw rest live out x need :
  Validate.checked_inst_rest src (aligned_test p q earlier side n rights al)
    (raw :: rest) live = Some out ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.emitted_check (aligned_check side n rights al) = true ->
  supported_check n al /\ covers_operand x need n rights al.
Proof.
  intros Valid Raw Emits. split; [now apply emitted_span in Emits|].
  apply (proof_covers _ _ _ _ _ _ _ Raw).
  destruct side; cbn [aligned_test aligned_check Validate.checked_inst_rest] in Valid.
  - match type of Valid with (if ?cond then _ else _) = _ => destruct cond end;
      [discriminate|].
    destruct (Validate.proof_use raw q 0 n rights al); [reflexivity|discriminate].
  - destruct (Validate.proof_use raw q 0 n rights al); [reflexivity|discriminate].
Qed.

Definition scheduled_test p q n rights al own :=
  Let q A (CheckAhead 0 n rights al own) [Tmp p].

(** The immediate access fits inside the shorter range. Its
    rights and alignment are the same as for the whole range. *)
Lemma accepted_schedule src p q n rights al own raw rest live out x need :
  Validate.valid_op (CheckAhead 0 n rights al own) = true ->
  Validate.checked_inst_rest src (scheduled_test p q n rights al own)
    (raw :: rest) live = Some out ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  Fuse.emitted_check (Check 0 n rights al) = true ->
  supported_check n al /\ 0 < own < n /\ ahead_transparent raw = true /\
  covers_operand x need own rights al /\ covers_operand x need n rights al.
Proof.
  intros Valid Accepted Raw Emits.
  split; [exact (proj1 (emitted_span None n rights al) Emits)|].
  cbn [Validate.valid_op] in Valid. rewrite !andb_true_iff, !Z.ltb_lt in Valid.
  cbn [scheduled_test Validate.checked_inst_rest] in Accepted.
  match type of Accepted with (if ?cond then _ else _) = _ => destruct cond end;
    [discriminate|].
  destruct (Validate.proof_use raw q 0 own rights al && ahead_transparent raw)
    eqn:Used; [|discriminate].
  apply andb_true_iff in Used as [Use Clear].
  pose proof (proof_covers _ _ _ _ _ _ _ Raw Use) as Own.
  split; [lia|]. split; [exact Clear|]. split; [exact Own|].
  destruct Own as [N Rest]. split; [lia|exact Rest].
Qed.

(** ## When only the extra bytes fail

    The IR tests the shorter range first. The wider range can
    introduce a bounds failure, even when the shorter range
    already failed its alignment or permission test. We keep
    the two reasons separate in that case. *)

Lemma span_outcomes m a c n rights al own :
  own <= n ->
  let first := access_res m a c own rights al in
  match access_res m a c n rights al with
  | Some (RVal _) => first = Some ok
  | Some (RTrap why) =>
      (first = Some ok /\ why = OutOfBounds) \/
      exists reason, first = Some (RTrap reason) /\ (reason = why \/ why = OutOfBounds)
  | _ => True
  end.
Proof.
  intro Size. unfold access_res, cap_access_res, readonly_access_res, aligned_res.
  destruct c as [|base|base|fn|ext|token|]; try (right; eexists; split; [reflexivity|auto]);
    try exact I.
  all: destruct (object_region base (m_regions m)) as [r|]; [|exact I].
  all: destruct ((addr base <=? a) && (a + n <=? r_end r)) eqn:Whole;
    destruct ((addr base <=? a) && (a + own <=? r_end r)) eqn:First.
  all: try solve [rewrite andb_true_iff, !Z.leb_le in Whole;
                  rewrite andb_false_iff, !Z.leb_gt in First; lia].
  all: destruct rights, (a mod al =? 0); first
    [reflexivity | left; split; reflexivity | right; eexists; split; [reflexivity|auto]].
Qed.

Definition deferred_code cfg b rest j e m why :=
  mkConfig (Semantics.mkFrame (fr_fn (c_frame cfg)) e (fr_locals (c_frame cfg))
                    (Some why) (Exec b rest j)) (c_callers cfg) m (c_fuel cfg).

(** The scheduler changes the time of a failed check. The IR
    records a failure on the extra bytes in the current frame
    and keeps executing the following instructions. *)
Lemma scheduled_step ge cfg b rest j e m p q a c n rights al own :
  lookup p e = Some (WPtr (mkPtr a c)) -> raw_address a 0 = a ->
  own <= n ->
  let start := at_code cfg b (scheduled_test p q n rights al own :: rest) j e m in
  let e' := put q (WPtr (mkPtr a c)) e in
  match access_res m a c n rights al with
  | Some (RVal _) => step ge start = Next (at_code cfg b rest j e' m)
  | Some (RTrap why) =>
      match access_res m a c own rights al with
      | Some (RVal _) => why = OutOfBounds /\
          step ge start = Next (deferred_code cfg b rest j e' m why)
      | Some (RTrap reason) => (reason = why \/ why = OutOfBounds) /\
          step ge start = Done (Trap reason)
      | _ => False
      end
  | _ => True
  end.
Proof.
  intros P W N start e'.
  pose proof (span_outcomes m a c n rights al own N) as Compare.
  unfold start, scheduled_test.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals
       op_arg_classes map2_option value_x].
  rewrite P. cbn [word_at_class Ops.op_res Ops.op_res_int ptr_addr ptr_cap].
  rewrite !Z.sub_0_r, W.
  destruct (access_res m a c n rights al) as [[[]|why|why]|] eqn:Whole; try exact I.
  - rewrite Compare. reflexivity.
  - destruct Compare as [[First Fail]|[reason [First Cause]]]; rewrite First.
    + split; [exact Fail|]. cbn [doomed_result value_x fr_env]. rewrite P. reflexivity.
    + split; [exact Cause|]. destruct reason; try reflexivity.
      exfalso. eapply Doomed.access_res_not_early; [exact First|reflexivity].
Qed.

(** ## Preparing the pair for fusion

    The backend changes the scheduled check to a full check of the
    wider range. The raw instruction and the proof it uses survive
    this preparation. The compiler can then fuse the pair exactly
    as it does for an ordinary check. *)

Definition prepared_pair rt hs cx b i s first raw rest single proofs :=
  match Fuse.prepared_insts (first :: raw :: rest) with
  | check :: access :: tail =>
      emitted_pair rt hs cx b i s check access tail single proofs
  | _ => None
  end.

Lemma prepared_schedule p q n rights al own raw rest :
  Validate.raw_access raw <> None ->
  Fuse.prepared_insts (scheduled_test p q n rights al own :: raw :: rest) =
    aligned_test p q q None n rights al :: raw :: Fuse.prepared_insts rest.
Proof.
  intro Raw.
  assert (Kept : Fuse.prepared_insts (raw :: rest) = raw :: Fuse.prepared_insts rest).
  { destruct raw as [d cls o args| | | | | | | | | | ]; try reflexivity;
      try (exfalso; apply Raw; reflexivity).
    destruct o; try (exfalso; apply Raw; reflexivity); destruct cls; reflexivity. }
  change (aligned_test p q q None n rights al :: Fuse.prepared_insts (raw :: rest) =
          aligned_test p q q None n rights al :: raw :: Fuse.prepared_insts rest).
  now rewrite Kept.
Qed.

Lemma prepare_schedule rt hs cx b i s p q n rights al own raw rest single proofs :
  Validate.raw_access raw <> None ->
  prepared_pair rt hs cx b i s (scheduled_test p q n rights al own) raw rest single proofs =
  emitted_pair rt hs cx b i s (aligned_test p q q None n rights al) raw rest single proofs.
Proof.
  intro Raw. unfold prepared_pair. rewrite prepared_schedule by exact Raw. reflexivity.
Qed.

(** The successful path has the same two IR steps, machine state
    and call trace as a full check. On either failure path the
    native branch skips the access without changing any bytes.
    A deferred trap leaves the next IR instruction pending. *)
Definition scheduled_agreement ge cfg b rest j e m p q n rights al own raw a c
    (native : flow_result) s failure out m' (post : machine -> calls -> Prop) :=
  let check := scheduled_test p q n rights al own in
  let start := at_code cfg b (check :: raw :: rest) j e m in
  match access_res m a c n rights al with
  | Some (RVal _) =>
      two_steps ge start = Next (at_code cfg b rest j out m') /\
      exists t trace, native = Some (None,t,trace) /\ post t trace
  | Some (RTrap why) =>
      (match access_res m a c own rights al with
       | Some (RVal _) =>
           why = OutOfBounds /\
           step ge start = Next (deferred_code cfg b (raw :: rest) j
             (put q (WPtr (mkPtr a c)) e) m why)
       | Some (RTrap reason) =>
           (reason = why \/ why = OutOfBounds) /\ step ge start = Done (Trap reason)
       | _ => False
       end) /\
      exists t, native = Some (Some failure,t,[]) /\
        bytes t = bytes s /\ scratch_only s t
  | _ => False
  end.

(** Once we know how the emitted code handles a full check, the
    comparison with a scheduled check depends only on the IR. *)
Lemma schedule_agree ge cfg b rest j e m p q n rights al own raw a c native s
    failure out m' post :
  lookup p e = Some (WPtr (mkPtr a c)) -> raw_address a 0 = a ->
  0 < own < n ->
  agree (access_res m a c n rights al)
    (two_steps ge (at_code cfg b (aligned_test p q q None n rights al :: raw :: rest) j e m))
    native s failure (at_code cfg b rest j out m') post ->
  scheduled_agreement ge cfg b rest j e m p q n rights al own raw a c native s
    failure out m' post.
Proof.
  intros P W N Pair. unfold scheduled_agreement. unfold agree in Pair.
  pose proof (scheduled_step ge cfg b (raw :: rest) j e m p q a c n rights al own
    P W ltac:(lia)) as Ahead.
  destruct (access_res m a c n rights al) as [[[]|why|why]|] eqn:Whole; try contradiction.
  - destruct Pair as [IR Native]. split; [|exact Native].
    unfold two_steps in IR |- *. rewrite Ahead.
    rewrite (test_step ge cfg b (raw :: rest) j e m p q q None a c n rights al ok
      (conj P I) W ltac:(lia) I Whole) in IR. exact IR.
  - exact (conj Ahead (proj2 Pair)).
Qed.

Theorem scheduled_pair ge cfg b rest j e m p q n rights al own raw rt hs cx i s
    a c out m' post :
  lookup p e = Some (WPtr (mkPtr a c)) -> raw_address a 0 = a ->
  0 < own < n -> Validate.raw_access raw <> None ->
  pair_agrees ge cfg b rest j e m (aligned_test p q q None n rights al) raw rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) out m' post ->
  forall single proofs,
    scheduled_agreement ge cfg b rest j e m p q n rights al own raw a c
      (prepared_pair rt hs cx b i s (scheduled_test p q n rights al own) raw rest single proofs)
      s (failure_label_aligned cx n rights al) out m' post.
Proof.
  intros P W N Raw Pair single proofs. rewrite prepare_schedule by exact Raw.
  now apply schedule_agree.
Qed.

(** Once the whole span has passed, a later instruction can reuse
    that evidence. Intervening stores may change the data but must
    preserve the region table. The later instruction will read the
    new bytes. *)
Lemma reuse_after_span m m' a c n rights al raw q :
  raw_address a 0 = a ->
  access_res m a c n rights al = Some ok ->
  m_regions m' = m_regions m ->
  Validate.covered_access raw q 0 n rights al = true ->
  reuse_evidence m' (mkPtr a c) raw q.
Proof.
  intros W Pass Regions Cover.
  eapply SingleRange; [|exact Cover].
  unfold Coverage.check_passes. cbn [ptr_addr ptr_cap].
  rewrite W, Z.sub_0_r. unfold access_res. now rewrite Regions.
Qed.
