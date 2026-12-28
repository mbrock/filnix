(** We prove that a machine visiting a line has all the
    facts that the checker recorded there. At a direct
    call we first establish the callee's input contract.
    If control returns, we recover the caller's live words
    and resume at the instruction after the call. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld
  Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditTable
  Amd64AuditRun Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck
  Amd64FipModel Amd64FipHistory Amd64FipPermission Amd64FipRoots Amd64FipProfiles.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Preparing a call

    We resolve the name at the actual instruction. We
    locate its return word inside the caller's frame and
    pass the callee a smaller reservation. The proof
    applies before we test whether the word is mapped. *)

Record can_call area n file rt p w v name address callee : Prop := {
  selected_callee : select_profile file name = Some callee;
  prepared_frame : prepared (stack_depth (profile_bounds p)) w v;
  permitted_push : allowed (profile_bounds p) w (push_at v) 8 Write;
  push_range : (floor area <= push_at v /\ push_at v + 8 <= ceiling area)%Z;
  passed_roots : forwards (profile_bounds p) (profile_bounds callee) w (child w v address);
  nested_space : rooted_stack area (profile_bounds callee) n (child w v address);
  nested_poll : stack_poll area (child w v address) rt
}.

Lemma profile_invocation rounds area n file rt p w pc v l name address k :
  checked_profiles rounds (stride area) file = true -> In p (profiles file) ->
  rooted_stack area (profile_bounds p) (S n) w -> stack_poll area w rt ->
  rooted_facts area (profile_bounds p) w k v -> profile_row rounds file p pc k ->
  nth_error (body_lines file) pc = Some l -> direct_target l = Some name ->
  exists callee, can_call area n file rt p w v name address callee /\
    profile_next rounds file p (resumed_facts (profile_bounds p) (gives_lower callee) k) (S pc).
Proof.
  intros Checked Present Layout Poll Facts Row At Direct.
  destruct (profile_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  destruct (profile_call _ _ _ _ _ _ _ Control Row At Direct)
    as (callee & Found & Valid & Next).
  destruct (ready_inputs_sound _ _ _ _ _ _ _ address Layout Facts Valid) as [Ready Pass].
  destruct (profile_frame _ _ _ _ Checked (proj1 (profile_found _ _ _ Found)))
    as (Size & Align & _).
  destruct (push_location _ _ _ _ _ (proj1 Layout) Ready) as (_ & Lo & Hi & _).
  exists callee. split; [|exact Next].
  constructor; [exact Found|exact Ready| |now split|exact Pass| |].
  - exact (rooted_push_location _ (profile_bounds p) _ _ _ (proj1 Layout) Ready).
  - exact (rooted_child _ _ _ _ _ _ _ Layout Ready (proj1 (proj1 Facts)) Pass Size Align).
  - exact (push_poll _ _ _ _ _ _ Ready Poll).
Qed.

(** ## Reaching a machine instruction

    A row identifies the facts available at a program
    counter. The history supplies the preceding checks
    on a straight path. We start a fresh history after
    a label, a taken branch or a matched return. *)

Definition at_profile rounds area file rt p w pc v :=
  history rt (body_lines file) pc v /\
  exists k, profile_row rounds file p pc k /\ rooted_facts area (profile_bounds p) w k v.

Lemma change_profile_row rounds area file rt p w pc v k :
  history rt (body_lines file) pc v ->
  rooted_facts area (profile_bounds p) w k v ->
  profile_next rounds file p k pc ->
  at_profile rounds area file rt p w pc v.
Proof.
  intros Seen [Facts Older] [post [Weak Line]].
  split; [exact Seen|]. exists post.
  exact (conj Line (conj (weaker_sound _ _ _ _ _ Facts Weak) Older)).
Qed.

Definition profile_result area p w target t :=
  rooted_result area (profile_bounds p) w target t /\
  returned_lower (profile_bounds p) (gives_lower p) w t.

Definition profile_contract area n file rt w (calls : returns) :=
  forall name p s target t, select_profile file name = Some p ->
    rooted_stack area (profile_bounds p) n (enter w s) -> stack_poll area (enter w s) rt ->
    calls name s target t -> profile_result area p (enter w s) target t.

Lemma profile_resume area n file rt p w v name address callee target t :
  rooted_stack area (profile_bounds p) (S n) w ->
  can_call area n file rt p w v name address callee ->
  profile_result area callee (child w v address) target t ->
  target = wrap S64 address /\ rooted_resumed area (profile_bounds p) w v t.
Proof.
  intros Layout [_ Ready _ _ Pass _ _] [Done _].
  eapply rooted_resume_summary; [exact Layout|exact Ready| |exact Done].
  intros r Input. exact (proj1 (Pass _ Input)).
Qed.

Theorem profile_visits rounds area n file rt link calls p w :
  checked_profiles rounds (stride area) file = true -> In p (profiles file) ->
  rooted_stack area (profile_bounds p) (S n) w -> stack_poll area w rt ->
  profile_contract area n file rt w calls ->
  forall pc v, visits (image file) rt link calls (profile_name p) (initial w) pc v ->
    at_profile rounds area file rt p w pc v.
Proof.
  intros Checked Present Layout Poll Contract pc v Visit.
  destruct (profile_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  induction Visit as [pc Entry|pc v name Seen IH At|
    pc v name suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Mapped Done Resume].
  - eapply change_profile_row.
    + exact (history_entry _ _ _ _ _ Entry).
    + split; [apply starts_sound|intros x _; reflexivity].
    + exact (path_entry _ _ _ _ _ _ Control _ Entry).
  - destruct IH as (_ & k & Row & Facts).
    eapply change_profile_row; [exact (HistoryLabel _ _ _ _ _ At)|exact Facts|].
    exact (path_label _ _ _ _ _ _ Control _ _ _ Row At).
  - destruct IH as (Past & k & Row & Facts).
    destruct (profile_instruction _ _ _ _ _ _ _ _ Control Row At Direct)
      as (op & post & Decode & _ & Accept & Edges).
    destruct (rooted_approved rt h _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll
      (history_guard _ _ _ _ Past) Facts Decode Accept) as (_ & Effects).
    destruct (Effects _ _ Step) as [After _].
    eapply change_profile_row; [exact (history_step _ _ _ _ _ _ _ _ _ _ _ Past At Direct Step Next)
      |exact After|].
    rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (Edges _ _ (continues_to _ _ _ _ _ _ Step) Next).
  - destruct IH as (_ & k & Row & Facts).
    destruct (profile_invocation _ _ _ _ _ _ _ _ _ _ _ (link pc) _
      Checked Present Layout Poll Facts Row At Direct) as (callee & May & Next).
    pose proof (Contract name callee _ _ _ (selected_callee _ _ _ _ _ _ _ _ _ _ May)
      (nested_space _ _ _ _ _ _ _ _ _ _ May) (nested_poll _ _ _ _ _ _ _ _ _ _ May) Done) as Result.
    destruct (profile_resume _ _ _ _ _ _ _ _ _ _ _ _ Layout May Result) as [Target Kept].
    destruct May as [_ Ready _ _ Pass _ _]. rewrite (Resume Target).
    eapply change_profile_row; [exact (HistoryCall _ _ _ _ _ _ At Direct)| |exact Next].
    exact (resume_inputs_sound _ _ _ _ _ _ _ _ _ _ Layout Ready Facts Kept Pass (proj2 Result)).
Qed.

Theorem profile_finishes rounds area n file rt link calls p w target t :
  checked_profiles rounds (stride area) file = true -> In p (profiles file) ->
  rooted_stack area (profile_bounds p) (S n) w -> stack_poll area w rt ->
  profile_contract area n file rt w calls ->
  finishes (image file) rt link calls (profile_name p) (initial w) target t ->
  profile_result area p w target t.
Proof.
  intros Checked Present Layout Poll Contract (pc & v & name & suffix & args & h & Seen & At & Direct & Step).
  destruct (profile_visits _ _ _ _ _ _ _ _ _ Checked Present Layout Poll Contract _ _ Seen)
    as (Past & k & Row & Facts).
  destruct (profile_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  destruct (profile_instruction _ _ _ _ _ _ _ _ Control Row At Direct)
    as (op & post & Decode & Lower & Accept & _).
  destruct (rooted_approved rt h _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll
    (history_guard _ _ _ _ Past) Facts Decode Accept) as (_ & Effects).
  split; [exact (proj2 (Effects _ _ Step) target eq_refl)|].
  rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
  exact (check_lower_sound _ _ _ _ _ _ _ _ _ _ (proj1 Facts) Lower Step).
Qed.
