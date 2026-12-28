(** We prove the calling convention for the local
    [[getter]]. The call writes one return word on
    the stack. The getter reads it back and returns the
    two cache words in RAX and RDX.

    We account for the pushed word separately from
    the cache. The reserved stack and the cache must
    occupy disjoint intervals. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopGuard Amd64AuditWorld Amd64AuditTransfer Amd64AuditRegisters
  Amd64AuditABI Amd64FipStack Amd64FipPush Amd64FipCheck Amd64FipModel
  Amd64GetterLayout Amd64GetterCache Amd64GetterLeaf.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Registers and memory

    The fast path has no stack frame of its own.
    Only the return instruction changes RSP. We keep
    the exact results as well as the ordinary ABI
    guarantee so that the caller can use the pointer. *)

Lemma cache_pop_keeps base s first last :
  kept_regs s (cache_pop base s first last) (RSP :: caller_saved).
Proof.
  intros r Saved. unfold cache_pop, cache_state, cache_test, cache_pair.
  cbn [caller_saved In] in Saved.
  assert (r <> RSP) by intuition congruence.
  assert (r <> RAX) by intuition congruence.
  assert (r <> RDX) by intuition congruence.
  rewrite get_set_reg_other by assumption.
  rewrite !get_reg_set_flags. now rewrite !get_set_reg_other by assumption.
Qed.

Lemma cache_pop_results base s first last :
  wrap S64 base = base ->
  let t := cache_pop base s first last in
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Word t. unfold t, cache_pop, cache_state, cache_test, cache_pair.
  split; rewrite get_set_reg_other by discriminate; rewrite !get_reg_set_flags.
  - rewrite get_set_reg_other by discriminate. now rewrite get_set_reg_same by reflexivity.
  - now rewrite get_set_reg_same by reflexivity.
Qed.

Theorem getter_result file d start rt gp base s link summaries target t area w a :
  getter_at file d start -> warm_cache d rt gp base s ->
  finishes file rt link summaries (local_getter d) s target t ->
  rooted_result area a (enter w s) target t /\
  mapped t = mapped s /\ bytes t = bytes s /\ x87 t = x87 s /\
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Found Warm Done.
  destruct (getter_finishes Found Warm _ _ Done)
    as (_ & -> & first & last & ->).
  split.
  - split; [constructor|].
    + apply preserves_same; reflexivity.
    + reflexivity.
    + unfold cache_pop. rewrite get_set_reg_same by reflexivity. reflexivity.
    + apply cache_pop_keeps.
    + intros x Old. reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply cache_pop_results. exact (proj1 (warm_value _ _ _ _ _ Warm)).
Qed.

(** ## The push and the return

    The caller stores its continuation below its
    current stack pointer. The cache contents survive
    this store because both words lie outside the
    reserved stack. *)

Definition separate_cache area gp :=
  gp + 16 <= floor area \/ ceiling area <= gp.

Lemma pushed_cache area a n w d rt gp base v address :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  separate_cache area gp -> warm_cache d rt gp base v ->
  warm_cache d rt gp base (pushed v address).
Proof.
  intros [Layout _] Ready Apart Warm.
  destruct (push_location _ _ _ _ _ Layout Ready) as (_ & Low & High & _).
  eapply warm_stable; [exact Warm|reflexivity|].
  intros x Here. apply push_outside. unfold separate_cache in Apart. lia.
Qed.

Theorem getter_resumes file d start rt gp base v address link height target t area w a n :
  getter_at file d start -> rooted_stack area a n w ->
  prepared (stack_depth a) w v -> separate_cache area gp ->
  warm_cache d rt gp base v ->
  execution file rt link height (local_getter d) (pushed v address) target t ->
  target = wrap S64 address /\ rooted_resumed area a w v t /\
  x87 t = x87 v /\ warm_cache d rt gp base t /\
  get_reg S64 RAX t = base /\ get_reg S64 RDX t = base.
Proof.
  intros Found Layout Ready Apart Warm Done.
  destruct height as [|height]; [contradiction|].
  pose proof (pushed_cache _ _ _ _ _ _ _ _ _ address Layout Ready Apart Warm) as Cache.
  destruct (getter_result _ _ _ _ _ _ _ _ _ _ _ area w (scalar_bounds 0) Found Cache Done)
    as (Result & Map & Bytes & X87 & Values).
  destruct (rooted_resume_summary _ _ _ _ _ address (scalar_bounds 0) _ _
    Layout Ready (fun r H => False_rect _ H) Result) as [Target Back].
  split; [exact Target|]. split; [exact Back|]. split; [exact X87|].
  split; [|exact Values]. eapply warm_stable; [exact Cache|exact Map|].
  intros x Here. now rewrite Bytes.
Qed.

Theorem getter_progress file d start rt gp base v address link height area w a n :
  getter_at file d start -> rooted_stack area a n w ->
  prepared (stack_depth a) w v -> separate_cache area gp ->
  warm_cache d rt gp base v -> accessible S64 (push_at v) v = true ->
  exists t, execution file rt link (S height) (local_getter d)
                      (pushed v address) (wrap S64 address) t.
Proof.
  intros Found Layout Ready Apart Warm Mapped.
  pose proof (pushed_cache _ _ _ _ _ _ _ _ _ address Layout Ready Apart Warm) as Cache.
  assert (Stack : get_reg S64 RSP (pushed v address) = push_at v)
    by exact (push_stack w v address).
  assert (Map : accessible S64 (get_reg S64 RSP (pushed v address))
                               (pushed v address) = true) by (rewrite Stack; exact Mapped).
  pose proof (getter_returns (link:=link) (summaries:=execution file rt link height)
    Found Cache Map) as Done. rewrite Stack, push_read in Done. exact Done.
Qed.
