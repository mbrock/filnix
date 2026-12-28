(** We prove memory safety for a procedure that
    calls a local [[getter]]. The complete file runs
    with the caller's actual registers and memory.
    We account for the pushed return address, both
    cache reads, the return and ordinary instructions.

    The caller may use the global [[capability]] only
    through its checked table. The table also protects
    the return word and preserves the payload of a
    read-only global. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64NativeHeap
  Amd64AuditWorld Amd64AuditClaims Amd64AuditRun Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditABI Amd64FipStack Amd64FipPush Amd64FipFacts
  Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache Amd64GetterLeaf
  Amd64GetterCall Amd64GetterWorld Amd64GetterCheck Amd64GetterVisits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** ## The getter activation

    The fast path never changes the stack pointer
    before the return. Its only possible read
    operands are the two linked words and the
    pushed continuation. *)

Definition safe_cache_line file d rt gp base a u pc v :=
  warm_cache d rt gp base v /\
  allowed a u (get_reg S64 RSP v) 8 Read /\
  accessible S64 (get_reg S64 RSP v) v = true /\
  exists start i op suffix args,
    getter_at file d start /\ i <= 6 /\ pc = start+i /\
    nth_error (warm_lines d) i = Some (Ins op suffix args) /\
    nth_error (code file) pc = Some (Ins op suffix args) /\
    direct_target (Ins op suffix args) = None.

Lemma cache_stack base s first last i :
  get_reg S64 RSP (cache_state base s first last i) = get_reg S64 RSP s /\
  bytes (cache_state base s first last i) = bytes s /\
  mapped (cache_state base s first last i) = mapped s.
Proof. destruct i as [|[|[|[|[|i]]]]]; repeat split. Qed.

Lemma getter_nested area n file proc d start w rt gp base link height old addr inside u pc v :
  getter_at file d start -> getter_input area (depth proc) n w d rt gp base ->
  warm_cache d rt gp base old ->
  prepared (depth proc) (getter_world d base w) old ->
  accessible S64 (push_at old) old = true ->
  reached file rt link height (local_getter d) (pushed old addr) inside u pc v ->
  inside = local_getter d /\
  safe_cache_line file d rt gp base (getter_bounds (depth proc)) (getter_world d base w) pc v.
Proof.
  intros Found Input Warm Ready Map Seen.
  pose proof (getter_reserved Input) as Layout.
  pose proof (getter_apart _ _ _ _ _ _ _ _ Input) as Apart.
  pose proof (pushed_cache _ _ _ _ _ _ _ _ _ addr Layout Ready Apart Warm) as Cache.
  destruct (getter_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Found Cache Seen)
    as (-> & -> & i & first & last & Bound & -> & ->).
  destruct (cache_stack base (pushed old addr) first last i) as (SP & Bytes & Mapped).
  assert (Push : get_reg S64 RSP (pushed old addr) = push_at old)
    by exact (push_stack w old addr).
  rewrite Push in SP.
  split; [reflexivity|]. unfold safe_cache_line. rewrite SP.
  split.
  - eapply warm_stable; [exact Cache|exact Mapped|]. intros. now rewrite Bytes.
  - split.
    + destruct (push_location _ _ _ _ _ (proj1 Layout) Ready) as (P & _).
      pose proof (frame_size _ _ _ _ (proj1 Layout)). apply InStack; intros; lia.
    + split.
      * unfold accessible. rewrite Mapped. exact Map.
      * destruct (getter_instruction _ _ _ i Found Bound)
          as (name & suffix & args & Body & Line & Direct).
        exists start,i,name,suffix,args. auto 8.
Qed.

(** ## Ordinary instructions and direct calls

    An ordinary instruction must satisfy the same
    attempt theorem as a procedure without direct
    calls. At a getter call we justify the push and
    each possible return. *)

Definition safe_getter_line area a u file d rt link base pc v l :=
  match direct_target l with
  | None => forall h, safe_attempt rt h a u l v
  | Some name =>
      name = local_getter d /\
      allowed a u (push_at v) 8 Write /\
      forall height target t,
        execution file rt link height name (pushed v (link pc)) target t ->
        target = wrap S64 (link pc) /\ rooted_resumed area a u v t /\
        get_reg S64 RAX t = base /\ get_reg S64 RDX t = base
  end.

Definition safe_getter_visit area file proc d w rt link gp base inside pc v :=
  let a := getter_bounds (depth proc) in
  let u := getter_world d base w in
  (inside = entry proc /\ intact a u v /\ older area u v /\
    warm_cache d rt gp base v /\
    forall name suffix args, nth_error (code file) pc = Some (Ins name suffix args) ->
      safe_getter_line area a u file d rt link base pc v (Ins name suffix args)) \/
  (inside = local_getter d /\ safe_cache_line file d rt gp base a u pc v).

Theorem checked_getter_visit rounds area n file proc cx d w rt link gp base
    height inside s pc v :
  getter_check rounds file proc cx d = true ->
  getter_input area (depth proc) n w d rt gp base ->
  reached file rt link height (entry proc) (initial w) inside s pc v ->
  safe_getter_visit area file proc d w rt link gp base inside pc v.
Proof.
  intros Valid Input Seen. destruct (getter_checked _ _ _ _ _ Valid)
    as (start & Found & Checked).
  inversion Seen as [m f t j x Visit|m f t j x l callee sub y k z Visit At Direct Map Child]; subst.
  - left. pose proof (getter_visits Checked Found Input _ _ _ _ Visit) as Position.
    pose proof Position as (_ & Warm & row & _ & Facts).
    split; [reflexivity|]. split; [exact (proj1 (proj1 Facts))|].
    split; [exact (proj2 Facts)|]. split; [exact Warm|].
    intros name suffix args At. unfold safe_getter_line.
    destruct (direct_target _) as [callee|] eqn:Direct.
    + destruct (getter_can_call Checked Input _ _ _ _
        Position At Direct)
        as (-> & Ready & Allowed & _).
      split; [reflexivity|]. split; [exact Allowed|]. intros h target t Done.
      destruct (getter_resumes _ _ _ _ _ _ _ _ link _ _ _ _ _ _ _ Found
        (getter_reserved Input) Ready (getter_apart _ _ _ _ _ _ _ _ Input) Warm Done)
        as (Target & Back & _ & _ & Values). now split.
    + intro h. exact (proj1 (getter_attempt Checked Input _ _ _ _ _ h
        Position At Direct)).
  - right. pose proof (getter_visits Checked Found Input _ _ _ _ Visit) as Position.
    destruct (getter_can_call Checked Input _ _ _ _ Position At Direct)
      as (-> & Ready & _).
    exact (getter_nested _ _ _ proc _ _ _ _ _ _ link _ _ _ _ _ _ _ Found Input
      (proj1 (proj2 Position)) Ready Map Child).
Qed.

(** ## Returning to the original caller

    We state the ABI guarantee using the actual
    entry registers. For a read-only global we also
    recover each original payload byte. *)

Definition getter_restored area w d rt gp base target t :=
  target = read_at S64 (bytes (initial w)) (sp w) /\
  get_reg S64 RSP t = wrap S64 (sp w + 8) /\
  kept_regs (initial w) t (RSP :: caller_saved) /\
  older area w t /\ same_headers (objects w) (initial w) t /\
  warm_cache d rt gp base t /\
  (local_readonly d = true -> forall x, (base <= x < base + local_extent d)%Z ->
    bytes t x = bytes (initial w) x).

Theorem checked_getter_return rounds area n file proc cx d w rt link gp base height target t :
  getter_check rounds file proc cx d = true ->
  getter_input area (depth proc) n w d rt gp base ->
  execution file rt link height (entry proc) (initial w) target t ->
  getter_restored area w d rt gp base target t.
Proof.
  intros Valid Input Done. destruct (getter_checked _ _ _ _ _ Valid)
    as (start & Found & Checked).
  destruct (getter_caller_return Checked Found Input _ _ _ _ Done)
    as ([[Memory Target Stack Registers] Older] & Warm).
  split; [exact Target|]. split; [exact Stack|]. split.
  - intros r Saved. rewrite (Registers _ Saved). unfold getter_world. cbn [initial].
    rewrite get_set_reg_other; [reflexivity|]. intro Eq. apply Saved. subst. right. now left.
  - split; [exact Older|]. split; [exact (keep_headers _ _ _ _ Memory)|].
    split; [exact Warm|]. intro ReadOnly. exact (getter_return_preserved Input _ ReadOnly Memory).
Qed.
