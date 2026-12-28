(** We prove that the linked cache and the table
    facts hold at every visit in the caller. A
    [[getter]] call establishes a new pointer. A
    later visit may use its lower bound for a
    [[check]], even after a spill and reload.

    The induction follows actual control flow. A
    memory operand needs permission even on a path
    where the access faults. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64NativeHeap
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditTable Amd64AuditRun Amd64AuditBytes Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64FipHistory Amd64FipPermission
  Amd64GetterLayout Amd64GetterCache Amd64GetterLeaf Amd64GetterCall
  Amd64GetterWorld Amd64GetterCheck.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Facts at a program counter

    Each visit carries a history for the guard
    proof, the cache contents and the facts in
    the current table row. If paths meet, we keep
    only facts justified on both incoming edges. *)

Section Caller.
Context {file : assembly} {proc : routine} {cx : ctx} {d : local_data}
        {tab : list (option knowledge)} {start : nat}
        {area : stack_area} {n : nat} {w : world} {rt : linkage} {gp base : Z}.
Hypothesis Checked : getter_control file proc cx d tab = true.
Hypothesis Found : getter_at file d start.
Hypothesis Input : getter_input area (depth proc) n w d rt gp base.

Let a := getter_bounds (depth proc).
Let u := getter_world d base w.

Definition getter_position pc v :=
  history rt (code file) pc v /\ warm_cache d rt gp base v /\
  exists k, @getter_row file proc cx d tab pc k /\ rooted_facts area a u k v.

Lemma change_getter_row pc v k :
  history rt (code file) pc v -> warm_cache d rt gp base v ->
  rooted_facts area a u k v -> @getter_next file proc cx d tab k pc ->
  getter_position pc v.
Proof.
  intros Hist Warm [Facts Older] [post [Weak Line]].
  split; [exact Hist|]. split; [exact Warm|].
  exists post. exact (conj Line (conj (weaker_sound _ _ _ _ _ Facts Weak) Older)).
Qed.

Lemma getter_attempt pc v name suffix args h :
  getter_position pc v ->
  nth_error (code file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  let l := Ins name suffix args in
  safe_attempt rt h a u l v /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    warm_cache d rt gp base t /\
    (forall target, act = Stop (Returned target) -> rooted_result area a u target t) /\
    forall dst next, act = Continue dst -> next_pc (code file) pc dst = Some next ->
      getter_position next t.
Proof.
  intros (Hist & Warm & k & Row & Facts) At Direct l.
  destruct (getter_ordinary Checked _ _ _ _ _ Row At Direct)
    as (op & post & Decode & Accept & Edges).
  pose proof (getter_reserved Input) as Layout.
  pose proof (getter_poll _ _ _ _ _ _ _ _ Input) as Poll.
  destruct (rooted_approved rt h _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll
    (history_guard _ _ _ _ Hist) Facts Decode Accept) as [Attempt Effects].
  split; [exact Attempt|]. intros act t Step.
  destruct (Effects _ _ Step) as [After Done].
  assert (Kept : warm_cache d rt gp base t).
  { eapply warm_stable; [exact Warm| |].
    - rewrite (proj1 (keep_headers _ _ _ _ (proj1 (proj1 After)))).
      symmetry. exact (proj1 (keep_headers _ _ _ _ (proj1 (proj1 Facts)))).
    - intros x Bound. destruct (getter_protected Input _ Bound) as [Outside NoPoll].
      exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Attempt Outside NoPoll Step). }
  split; [exact Kept|]. split; [exact Done|].
  intros dst next -> Next. eapply change_getter_row; [|exact Kept|exact After|].
  - exact (history_step _ _ _ _ _ _ _ _ _ _ _ Hist At Direct Step Next).
  - unfold l in Step. rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (Edges _ _ (continues_to _ _ _ _ _ _ Step) Next).
Qed.

Lemma getter_can_call pc v l name :
  getter_position pc v ->
  nth_error (code file) pc = Some l -> direct_target l = Some name ->
  name = local_getter d /\
  prepared (depth proc) u v /\ allowed a u (push_at v) 8 Write /\
  exists k, rooted_facts area a u k v /\
    @getter_next file proc cx d tab (getter_after (depth proc) k) (S pc).
Proof.
  intros (_ & _ & k & Row & Facts) At Direct.
  destruct (getter_call Checked _ _ _ _ Row At Direct) as (Name & Test & Next).
  pose proof (getter_reserved Input) as Layout.
  pose proof (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Test) as Ready.
  split; [exact Name|]. split; [exact Ready|]. split.
  - exact (rooted_push_location area a n u v (proj1 Layout) Ready).
  - exists k. now split.
Qed.

(** ## Individual visits

    The machine may make any number of visits to
    a caller instruction. Each completed call has
    to return to its own continuation. We use both
    returned words only on that edge. *)

Theorem getter_visits link height pc v :
  visits file rt link (execution file rt link height) (entry proc) (initial w) pc v ->
  getter_position pc v.
Proof.
  intro Seen. induction Seen as [pc Entry|pc v name Seen IH At|
    pc v name suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Mapped Done Resume].
  - eapply change_getter_row.
    + exact (history_entry _ _ _ _ _ Entry).
    + exact (getter_warm _ _ _ _ _ _ _ _ Input).
    + apply getter_start_sound.
    + exact (path_entry _ _ _ _ _ _ Checked _ Entry).
  - destruct IH as (Hist & Warm & k & Row & Facts).
    eapply change_getter_row.
    + exact (HistoryLabel _ _ _ _ _ At).
    + exact Warm.
    + exact Facts.
    + exact (path_label _ _ _ _ _ _ Checked _ _ _ Row At).
  - destruct (getter_attempt _ _ _ _ _ h IH At Direct) as [_ Effects].
    exact (proj2 (proj2 (Effects _ _ Step)) _ _ eq_refl Next).
  - destruct (getter_can_call _ _ _ _ IH At Direct)
      as (-> & Ready & Allowed & k & Facts & Edge).
    pose proof (getter_reserved Input) as Layout.
    pose proof (getter_apart _ _ _ _ _ _ _ _ Input) as Apart.
    destruct (getter_resumes _ _ _ _ _ _ _ _ link _ _ _ _ _ _ _ Found Layout
      Ready Apart (proj1 (proj2 IH)) Done) as (Target & Back & _ & Warm & Left & Right).
    rewrite (Resume Target). eapply change_getter_row.
    + exact (HistoryCall _ _ _ _ _ _ At Direct).
    + exact Warm.
    + exact (getter_after_sound _ _ _ _ _ _ _ Layout Ready Facts Back
        (eq_trans Left (eq_sym (getter_base Input))) (eq_trans Right (eq_sym (getter_base Input)))).
    + exact Edge.
Qed.

Theorem getter_caller_return link height target t :
  execution file rt link height (entry proc) (initial w) target t ->
  rooted_result area a u target t /\ warm_cache d rt gp base t.
Proof.
  destruct height as [|height]; [contradiction|].
  intros (pc & v & name & suffix & args & h & Seen & At & Direct & Step).
  pose proof (getter_visits _ _ _ _ Seen) as Position.
  destruct (getter_attempt _ _ _ _ _ h Position At Direct) as [_ Effects].
  destruct (Effects _ _ Step) as (Warm & Returned & _).
  split; [exact (Returned _ eq_refl)|exact Warm].
Qed.
End Caller.
