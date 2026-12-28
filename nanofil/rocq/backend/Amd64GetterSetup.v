(** We combine the cold and warm [[getter]] proofs
    for a compiled entry. A normal instruction in
    the caller needs permission for its operand.
    The two possible pushes use the scratch area
    below the caller's live frame.

    We locate every nested visit inside the actual
    getter. A cold visit also records the two
    possible stack reads, even if a mapping fault
    prevents the instruction from completing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64NativeHeap
  Amd64AuditWorld Amd64AuditClaims Amd64AuditRun Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache
  Amd64GetterLeaf Amd64GetterCall Amd64GetterWorld Amd64GetterCheck
  Amd64GetterSafety Amd64GetterCold Amd64GetterColdPath Amd64GetterColdVisit
  Amd64GetterColdABI Amd64GetterColdMemory Amd64GetterColdResume Amd64GetterExecution.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Addresses inside an activation

    The fast path reads only its two cache words
    and the continuation. On the slow path the
    getter pushes RBX just below the continuation.
    It restores the stack before reading either
    word on its way out. *)

Lemma cold_reads rt gp base s i t :
  (8 <= get_reg S64 RSP s)%Z -> init_helpers rt gp base s ->
  cold_point rt gp base s i t ->
  (i = 8 -> push_at t = push_at s) /\
  (i = 18 -> get_reg S64 RSP t = push_at s) /\
  (i = 21 -> get_reg S64 RSP t = get_reg S64 RSP s).
Proof.
  intros Space Helpers Point. destruct Point; repeat split; intro Eq; try discriminate.
  - exact (frame_pointer _ _ (initialized_frame _ _ _ _ _ Helpers H)).
  - exact (proj1 (proj2 (restore_words _ _ Space (initialized_frame _ _ _ _ _ Helpers H)))).
Qed.

Definition setup_site file d rt gp base a u s pc t :=
  allowed a u (get_reg S64 RSP s) 8 Read /\
  allowed a u (push_at s) 8 Write /\ allowed a u (push_at s) 8 Read /\
  exists start i, local_entry file d start /\ pc = start+i /\
    ((warm_cache d rt gp base s /\ i <= 6 /\
       exists first last, t = cache_state base s first last i) \/
     (cold_cache d rt gp base s /\ cold_point rt gp base s i t /\
       (i = 8 -> push_at t = push_at s) /\
       (i = 18 -> get_reg S64 RSP t = push_at s) /\
       (i = 21 -> get_reg S64 RSP t = get_reg S64 RSP s))).

Lemma setup_nested file d start rt gp base link height area a n u v addr inside s pc t :
  local_entry file d start -> rooted_stack area a n u -> prepared (stack_depth a) u v ->
  separate_cache area gp -> coherent_cache d rt gp base v ->
  (cold_cache d rt gp base v -> init_helpers rt gp base (pushed v addr)) ->
  reached file rt link height (local_getter d) (pushed v addr) inside s pc t ->
  inside = local_getter d /\ setup_site file d rt gp base a u s pc t.
Proof.
  intros Found Layout Ready Apart Cache Helpers Seen.
  destruct (scratch_words _ _ _ _ _ addr Layout Ready) as (Room & First & Second & Grant).
  assert (SP : get_reg S64 RSP (pushed v addr) = push_at v) by exact (push_stack u v addr).
  pose proof (active_stack _ _ _ Ready) as Stack. unfold live_delta in Stack.
  pose proof (frame_size _ _ _ _ (proj1 Layout)).
  assert (Top : allowed a u (get_reg S64 RSP (pushed v addr)) 8 Read)
    by (apply InStack; intros; lia).
  assert (Saved : allowed a u (push_at (pushed v addr)) 8 Read)
    by (apply InStack; intros; lia).
  destruct Cache as [Cold|Warm].
  - pose proof (push_cold _ _ _ _ _ _ _ _ _ addr Layout Ready Apart Cold) as Empty.
    destruct (cold_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Found Empty Seen)
      as (-> & -> & i & -> & Point).
    split; [reflexivity|]. split; [exact Top|]. split; [exact Grant|]. split; [exact Saved|].
    exists start,i. split; [exact Found|]. split; [reflexivity|]. right.
    exact (conj Empty (conj Point (cold_reads _ _ _ (pushed v addr) _ _ ltac:(lia) (Helpers Cold) Point))).
  - pose proof (pushed_cache _ _ _ _ _ _ _ _ _ addr Layout Ready Apart Warm) as Full.
    destruct (getter_reached _ _ _ _ _ _ _ _ _ _ _ _ _
      (warm_prefix _ _ _ Found) Full Seen) as (-> & -> & i & first & last & Bound & -> & ->).
    split; [reflexivity|]. split; [exact Top|]. split; [exact Grant|]. split; [exact Saved|].
    exists start,i. split; [exact Found|]. split; [reflexivity|]. left.
    split; [exact Full|]. split; [exact Bound|]. now exists first,last.
Qed.

(** ## All reached instructions

    Every ordinary caller instruction has a
    checked attempt. At a direct call the target
    must match the getter and a returning callee
    must resume at that call's continuation. *)

Definition setup_line a u file d rt link gp base pc v l :=
  match direct_target l with
  | None => forall h, safe_attempt rt h a u l v
  | Some name =>
      name = local_getter d /\
      allowed a u (push_at v) 8 Write /\
      forall height target t,
        execution file rt link height name (pushed v (link pc)) target t ->
        target = wrap S64 (link pc) /\ coherent_cache d rt gp base t /\
        get_reg S64 RAX t = base /\ get_reg S64 RDX t = base
  end.

Definition setup_covered area file proc d w rt link gp base inside s pc v :=
  let a := getter_bounds (depth proc) in
  let u := getter_world d base w in
  (inside = entry proc /\ intact a u v /\ older area u v /\
    coherent_cache d rt gp base v /\
    forall name suffix args, nth_error (code file) pc = Some (Ins name suffix args) ->
      setup_line a u file d rt link gp base pc v (Ins name suffix args)) \/
  (inside = local_getter d /\ setup_site file d rt gp base a u s pc v).

Theorem setup_reached area n file proc cx d tab start w rt link gp base height inside s pc v :
  getter_control file proc cx d tab = true -> local_entry file d start ->
  setup_environment area (depth proc) n w d rt gp base ->
  setup_runtime area (getter_bounds (depth proc)) (getter_world d base w) file tab d rt gp base link ->
  reached file rt link height (entry proc) (initial w) inside s pc v ->
  setup_covered area file proc d w rt link gp base inside s pc v.
Proof.
  intros Checked Found Env Helpers Seen.
  pose proof (setup_layout _ _ _ _ _ _ _ _ Env) as Layout.
  pose proof (setup_apart _ _ _ _ _ _ _ _ Env) as Apart.
  inversion Seen as [m f t j x Visit|m f t j x l callee sub y k z Visit At Direct Map Child]; subst.
  - left. pose proof (setup_visits Checked Found Env Helpers _ _ _ Visit) as Position.
    pose proof Position as (_ & Cache & row & Row & Facts).
    split; [reflexivity|]. split; [exact (proj1 (proj1 Facts))|].
    split; [exact (proj2 Facts)|]. split; [exact Cache|].
    intros name suffix args At. unfold setup_line.
    destruct (direct_target _) as [callee|] eqn:Direct.
    + destruct (getter_call Checked _ _ _ _ Row At Direct) as (-> & Test & _).
      pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
      split; [reflexivity|]. split.
      * exact (rooted_push_location area (getter_bounds (depth proc)) n _ _ (proj1 Layout) Ready).
      * intros h target t Done.
        assert (Site : call_site file pc = Some (local_getter d)).
        { unfold call_site. now rewrite At. }
        pose proof (setup_root Env) as Root.
        destruct (coherent_after _ _ _ _ _ _ _ (link pc) link _ _ _ _ _ _ _ _
          Found Layout Root Apart Facts Test Cache (Helpers _ _ _ (proj1 Row) Site Facts Test) Done)
          as (Target & Kept & After).
        split; [exact Target|]. split; [exact Kept|].
        destruct Cache as [Cold|Warm].
        -- pose proof (push_cold _ _ _ _ _ _ _ _ _ (link pc) Layout Ready Apart Cold) as Empty.
           exact (cold_pointer _ _ _ _ _ _ _ link _ _ _ Found Empty Done).
        -- destruct (getter_resumes _ _ _ _ _ _ _ (link pc) link _ _ _ _ _ _ _
             (warm_prefix _ _ _ Found) Layout Ready Apart Warm Done)
             as (_ & _ & _ & _ & Values). exact Values.
    + intro h. exact (proj1 (setup_attempt Checked Env _ _ _ _ _ h Position At Direct)).
  - right. destruct (setup_visits Checked Found Env Helpers _ _ _ Visit)
      as (_ & Cache & row & Row & Facts).
    destruct (getter_call Checked _ _ _ _ Row At Direct) as (-> & Test & _).
    pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
    assert (Site : call_site file j = Some (local_getter d)).
    { unfold call_site. now rewrite At. }
    exact (setup_nested _ _ _ _ _ _ link _ _ _ _ _ _ _ _ _ _ _ Found Layout Ready Apart Cache
      (fun Cold => proj1 (Helpers _ _ _ (proj1 Row) Site Facts Test Cold)) Child).
Qed.
