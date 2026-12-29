(** We prove the caller's table for an execution
    that may start with a cold or warm cache. We
    use the same checked rows for both cases.
    Initialization has to respect the live words
    recorded at the actual call site.

    We allow the cache to remain empty after the
    first call. The same proof then covers repeated
    calls during a generation of initializations. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64NativeHeap
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64AuditRun Amd64AuditBytes Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64FipHistory Amd64FipPermission
  Amd64GetterLayout Amd64GetterCache Amd64GetterCall Amd64GetterWorld
  Amd64GetterCheck Amd64GetterCold Amd64GetterColdResume.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The caller and its runtime

    The environment binds the logical root to
    the declaration and its loaded header. The
    helper contract applies at certified direct
    calls whose cache words are both empty. *)

Definition setup_runtime area a u file tab d rt gp base link :=
  forall pc k v, nth_error tab pc = Some (Some k) ->
    call_site file pc = Some (local_getter d) ->
    rooted_facts area a u k v -> ready_call (stack_depth a) k = true ->
    cold_cache d rt gp base v ->
    initialization area a u k d rt gp base (pushed v (link pc)).

Record setup_environment area depth n w d rt gp base : Prop := {
  setup_layout : rooted_stack area (getter_bounds depth) n (getter_world d base w);
  setup_region : object_region (global_id base) (m_regions (objects w)) = Some (local_region d base);
  setup_header : linked_header d base (initial w);
  setup_cache : coherent_cache d rt gp base (initial w);
  setup_apart : separate_cache area gp;
  setup_poll : stack_poll area w rt;
  setup_protected : forall x, (gp <= x < gp + 16)%Z ->
    outside_writes (getter_bounds depth) (getter_world d base w) x /\ outside_poll w rt x
}.

Lemma coherent_stable d rt gp base v t :
  coherent_cache d rt gp base v -> mapped t = mapped v ->
  (forall x, (gp <= x < gp + 16)%Z -> bytes t x = bytes v x) ->
  coherent_cache d rt gp base t.
Proof.
  intros [Cold|Warm] Map Bytes; [left|right; eapply warm_stable; eassumption].
  destruct Cold as [G O R B M N L U]. constructor; try assumption.
  - unfold accessible. now rewrite Map.
  - unfold accessible. now rewrite Map.
  - rewrite <- L. apply read_at_agree. intros i Range. apply Bytes. cbn in Range. lia.
  - rewrite <- U. apply read_at_agree. intros i Range. apply Bytes. cbn in Range. lia.
Qed.

(** ## The invariant at a visit

    The machine starts with arbitrary values in
    the return registers. As the caller executes,
    each accepted row describes physical registers
    and stack slots at every visit. *)

Section Setup.
Context {file : assembly} {proc : routine} {cx : ctx} {d : local_data}
        {tab : list (option knowledge)} {start : nat}
        {area : stack_area} {n : nat} {w : world} {rt : linkage} {gp base : Z}
        {link : continuation}.
Let a := getter_bounds (depth proc).
Let u := getter_world d base w.
Hypothesis Checked : getter_control file proc cx d tab = true.
Hypothesis Found : local_entry file d start.
Hypothesis Env : setup_environment area (depth proc) n w d rt gp base.
Hypothesis Helpers : setup_runtime area a u file tab d rt gp base link.

Definition setup_position pc v :=
  history rt (code file) pc v /\ coherent_cache d rt gp base v /\
  exists k, @getter_row file proc cx d tab pc k /\ rooted_facts area a u k v.

Lemma change_setup_row pc v k :
  history rt (code file) pc v -> coherent_cache d rt gp base v ->
  rooted_facts area a u k v -> @getter_next file proc cx d tab k pc ->
  setup_position pc v.
Proof.
  intros Hist Cache [Facts Older] [post [Weak Line]].
  split; [exact Hist|]. split; [exact Cache|].
  exists post. exact (conj Line (conj (weaker_sound _ _ _ _ _ Facts Weak) Older)).
Qed.

Lemma setup_root : root_word u RAX = base.
Proof.
  unfold root_word, u, getter_world. cbn [initial]. rewrite get_set_reg_same by reflexivity.
  destruct (setup_cache _ _ _ _ _ _ _ _ Env) as [Cold|Warm].
  - pose proof (cold_object_range _ _ _ _ _ Cold). apply wrap_small.
    change (size_modulus S64) with (2^64)%Z. lia.
  - exact (proj1 (warm_value _ _ _ _ _ Warm)).
Qed.

Lemma setup_attempt pc v name suffix args h :
  setup_position pc v ->
  nth_error (code file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  let l := Ins name suffix args in
  safe_attempt rt h a u l v /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    coherent_cache d rt gp base t /\
    (forall target, act = Stop (Returned target) -> rooted_result area a u target t) /\
    forall dst next, act = Continue dst -> next_pc (code file) pc dst = Some next ->
      setup_position next t.
Proof.
  intros (Hist & Cache & k & Row & Facts) At Direct l.
  destruct (getter_ordinary Checked _ _ _ _ _ Row At Direct)
    as (op & post & Decode & Accept & Edges).
  destruct (rooted_approved rt h _ _ _ _ _ _ _ _ _ _ _ _
    (setup_layout _ _ _ _ _ _ _ _ Env) (setup_poll _ _ _ _ _ _ _ _ Env)
    (history_guard _ _ _ _ Hist) Facts Decode Accept) as [Attempt Effects].
  split; [exact Attempt|]. intros act t Step.
  destruct (Effects _ _ Step) as [After Done].
  assert (Kept : coherent_cache d rt gp base t).
  { eapply coherent_stable; [exact Cache| |].
    - rewrite (proj1 (keep_headers _ _ _ _ (proj1 (proj1 After)))).
      symmetry. exact (proj1 (keep_headers _ _ _ _ (proj1 (proj1 Facts)))).
    - intros x Bound.
      destruct (setup_protected _ _ _ _ _ _ _ _ Env _ Bound) as [Outside NoPoll].
      exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Attempt Outside NoPoll Step). }
  split; [exact Kept|]. split; [exact Done|].
  intros dst next -> Next. eapply change_setup_row; [|exact Kept|exact After|].
  - exact (history_step _ _ _ _ _ _ _ _ _ _ _ Hist At Direct Step Next).
  - unfold l in Step. rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (Edges _ _ (continues_to _ _ _ _ _ _ Step) Next).
Qed.

Theorem setup_visits height pc v :
  visits file rt link (execution file rt link height) (entry proc) (initial w) pc v ->
  setup_position pc v.
Proof.
  intro Seen. induction Seen as [pc Entry|pc v name Seen IH At|
    pc v name suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Mapped Done Resume].
  - eapply change_setup_row.
    + exact (history_entry _ _ _ _ _ Entry).
    + exact (setup_cache _ _ _ _ _ _ _ _ Env).
    + apply getter_start_sound.
    + exact (path_entry _ _ _ _ _ _ Checked _ Entry).
  - destruct IH as (_ & Cache & k & Row & Facts).
    eapply change_setup_row.
    + exact (HistoryLabel _ _ _ _ _ At).
    + exact Cache.
    + exact Facts.
    + exact (path_label _ _ _ _ _ _ Checked _ _ _ Row At).
  - destruct (setup_attempt _ _ _ _ _ h IH At Direct) as [_ Effects].
    exact (proj2 (proj2 (Effects _ _ Step)) _ _ eq_refl Next).
  - destruct IH as (_ & Cache & k & Row & Facts).
    destruct (getter_call Checked _ _ _ _ Row At Direct) as (-> & Test & Edge).
    assert (Site : call_site file pc = Some (local_getter d)).
    { unfold call_site. now rewrite At. }
    destruct (coherent_after _ _ _ _ _ _ _ (link pc) link _ _ _ _ _ _ _ _
      Found (setup_layout _ _ _ _ _ _ _ _ Env) setup_root (setup_apart _ _ _ _ _ _ _ _ Env)
      Facts Test Cache (Helpers _ _ _ (proj1 Row) Site Facts Test) Done)
      as (Target & Kept & After).
    rewrite (Resume Target). eapply change_setup_row.
    + exact (HistoryCall _ _ _ _ _ _ At Direct).
    + exact Kept.
    + exact After.
    + exact Edge.
Qed.

Theorem setup_return height target t :
  execution file rt link height (entry proc) (initial w) target t ->
  rooted_result area a u target t /\ coherent_cache d rt gp base t.
Proof.
  destruct height as [|height]; [contradiction|].
  intros (pc & v & name & suffix & args & h & Seen & At & Direct & Step).
  pose proof (setup_visits _ _ _ Seen) as Position.
  destruct (setup_attempt _ _ _ _ _ h Position At Direct) as [_ Effects].
  destruct (Effects _ _ Step) as (Kept & Returned & _).
  split; [exact (Returned _ eq_refl)|exact Kept].
Qed.
End Setup.
