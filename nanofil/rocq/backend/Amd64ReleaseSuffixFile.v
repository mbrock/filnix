(** We place a release and its entire continuation
    in the selected procedure. In particular a jump
    after the call must reach a label in that same
    piece. The instruction positions in the complete
    file include all preceding assembly lines. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect Amd64ReleaseRun Amd64AuditEffectProof Amd64AuditPermit
  Amd64AuditInterface Amd64AuditSafety Amd64AuditAllocCompiler Amd64ReleaseSafety
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected Amd64ReleaseFile Amd64ReleaseCompiler
  Amd64ReleaseSuffix Amd64ReleaseContinuation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma suffix_target before code after a w cx table rt hs entry n pc v name suffix args dst t next :
  release_unique before code after ->
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_arrives rt hs entry code (initial w) n pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  release_step rt (hs n pc) (Ins name suffix args) v = Some (Continue dst,t) ->
  next_pc (before ++ code ++ after) (List.length before + pc) dst = Some next ->
  exists off, next = List.length before + off /\ next_pc code pc dst = Some off.
Proof.
  intros Unique Caller Checked Seen At Step Next.
  destruct (release_reached _ _ _ _ _ _ _ _ Caller Checked _ _ _ Seen)
    as (row & _ & Certified).
  assert (Somewhere : exists off, next_pc (release_code code) pc dst = Some off).
  { pose proof (release_nth _ _ _ At) as Here. rewrite <- release_step_view in Step.
    unfold release_view in Here,Step. destruct (direct_release _); try unfold ins0 in Here,Step.
    all: destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified Here)
      as (op & post & Decode & Accepted & Edges);
      rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step;
      specialize (Edges _ (continues_to _ _ _ _ _ _ Step));
      destruct (next_pc (release_code code) pc dst) as [off|] eqn:Found; [exists off; reflexivity|discriminate]. }
  destruct Somewhere as (off & Target).
  pose proof (piece_successor _ _ _ _ _ _ Unique Target) as Whole.
  rewrite <- release_append, release_next, release_length in Whole.
  rewrite Whole in Next. injection Next as <-.
  exists off. split; [reflexivity|]. now rewrite <- release_next.
Qed.

Lemma suffix_bounded rt hs entry code a w cx table n pc v :
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_arrives rt hs entry code (initial w) n pc v ->
  pc < List.length code.
Proof.
  intros Caller Checked Seen.
  destruct (release_reached _ _ _ _ _ _ _ _ Caller Checked _ _ _ Seen)
    as (row & _ & Certified).
  rewrite <- release_length. apply nth_error_Some.
  unfold lifetime_certified, certified_line in Certified.
  destruct (nth_error (release_code code) pc); discriminate.
Qed.

Theorem release_suffix_inside before code after a w cx table rt hs entry
    tick site v t n pc u :
  release_unique before code after ->
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_suffix rt hs entry (before ++ code ++ after) (initial w) tick site v t n pc u ->
  exists call off, site = List.length before + call /\ pc = List.length before + off /\
    release_suffix rt (piece_choices (release_code before) hs) entry code (initial w)
      tick call v t n off u.
Proof.
  intros Unique Caller Checked Path.
  pose proof (checked_piece_confined _ _ _ _ _ _ _ _ Unique Checked) as Local.
  induction Path as [Visit Here Call|n pc u name Past IH At|
    n pc u name suffix args dst y next Past IH At Step Next].
  - destruct (release_inside _ _ _ _ _ _ _ _ _ _ Local Visit) as (call & -> & Inside & Seen).
    rewrite piece_line in Here by exact Inside.
    exists call,(S call). split; [reflexivity|]. split; [now rewrite Nat.add_succ_r|].
    now apply AfterRelease.
  - destruct IH as (call & off & -> & -> & Seen).
    pose proof (suffix_arrives _ _ _ _ _ _ _ _ _ _ _ _ Seen) as Reached.
    rewrite piece_line in At by exact (suffix_bounded _ _ _ _ _ _ _ _ _ _ _ Caller Checked Reached).
    exists call,(S off). split; [reflexivity|]. split; [now rewrite Nat.add_succ_r|].
    eapply AfterLabel; eassumption.
  - destruct IH as (call & off & -> & -> & Seen).
    pose proof (suffix_arrives _ _ _ _ _ _ _ _ _ _ _ _ Seen) as Reached.
    rewrite piece_line in At by exact (suffix_bounded _ _ _ _ _ _ _ _ _ _ _ Caller Checked Reached).
    assert (Run : release_step rt (piece_choices (release_code before) hs n off)
      (Ins name suffix args) u = Some (Continue dst,y)).
    { unfold piece_choices. now rewrite release_length. }
    destruct (suffix_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unique Caller Checked Reached
      At Run Next) as (target & -> & Target).
    exists call,target. split; [reflexivity|]. split; [reflexivity|].
    eapply AfterStep; eassumption.
Qed.
