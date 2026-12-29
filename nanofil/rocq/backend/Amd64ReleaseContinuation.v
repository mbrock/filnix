(** We prove that the checked table excludes a read
    or write through any alias after a successful
    release. We quantify over all continuations of a
    particular call, including an instruction with
    no successful successor. *)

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
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected Amd64ReleaseSuffix.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma suffix_transfer rt hs entry code a w cx e u tick pc row v op post dst t :
  release_caller a w rt ->
  release_occurred rt hs entry code a w tick e u ->
  release_arrives rt hs entry code (initial w) tick pc v ->
  retired_row a w e u row v ->
  release_transfer a code cx pc row op = Some post ->
  audit_step rt (hs tick pc) op v = Some (Continue dst,t) ->
  retired_row a w e u post t.
Proof.
  intros Caller Past Seen [Phase Known] Accepted Step.
  pose proof (release_accepted _ _ _ _ (Retired e u) _ _ _ _ _ _ _ _ _ Caller
    (release_seen _ _ _ _ _ _ _ _ Seen) Past Phase Known Accepted) as Reason.
  destruct Reason as [k stack All Permit Saved ->|name Bad _ _ _|other Identity -> _ Args _].
  - destruct (lifetime_layout _ _ _ _ _ _ _ (Retired e u) Caller Past) as [Layout Poll].
    split; [reflexivity|]. exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout Known
      (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Poll All Permit Step) Step).
  - discriminate.
  - destruct Identity as [Bad|[out Eq]]; [discriminate|]. injection Eq as <- <-.
    cbn [audit_step] in Step.
    destruct (call_helper rt release_target v) as [r|] eqn:Call; [|discriminate].
    exfalso. exact (released_again _ _ _ _ _ _ _ _ _ _ _ Caller Past (proj1 Known) Args Call).
Qed.

Lemma suffix_edge rt h a code cx table pc row v name suffix args dst t next :
  lifetime_certified a code cx table pc row ->
  nth_error code pc = Some (Ins name suffix args) ->
  release_step rt h (Ins name suffix args) v = Some (Continue dst,t) ->
  next_pc code pc dst = Some next ->
  exists op post,
    release_transfer a code cx pc row op = Some post /\
    audit_step rt h op v = Some (Continue dst,t) /\
    checked_edge allocation_weaker table post (Some next) = true.
Proof.
  intros Certified At Step Next.
  pose proof (release_nth _ _ _ At) as Here. rewrite <- release_step_view in Step.
  rewrite <- release_next in Next.
  unfold release_view in Here,Step. destruct (direct_release _); try unfold ins0 in Here,Step.
  all: destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified Here)
    as (op & post & Decode & Accepted & Edges);
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step;
    exists op,post; split; [exact Accepted|]; split; [exact Step|];
    rewrite <- Next; apply Edges; exact (continues_to _ _ _ _ _ _ Step).
Qed.

Theorem retired_reached rt hs entry code a w cx table tick site before result n pc v :
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_suffix rt hs entry code (initial w) tick site before result n pc v ->
  exists e, allocation_occurred rt hs entry (release_code code) a w tick e /\
    release_arguments a w e before /\ release_result w e before result /\
    read_at S64 (bytes before) (allocation_base e - 16) = allocation_limit e /\
    release_occurred rt hs entry code a w n e result /\
    exists row, retired_row a w e result row v /\ lifetime_certified a code cx table pc row.
Proof.
  intros Caller Table Path. induction Path as [Visit Here Call|n pc v name Past IH At|
    n pc v name suffix args dst t next Past IH At Step Next].
  - exact (returned_release _ _ _ _ _ _ _ _ _ _ _ _ Caller Table Visit Here Call).
  - destruct IH as (e & Alloc & Args & Result & End & Done & row & Known & Certified).
    exists e. split; [exact Alloc|]. split; [exact Args|]. split; [exact Result|].
    split; [exact End|]. split; [exact Done|].
    exact (retired_enter _ _ _ _ _ _ _ _ _ _ _ Table
      (certified_label _ _ _ _ _ _ _ Certified (release_nth _ _ _ At)) Known).
  - destruct IH as (e & Alloc & Args & Result & End & Done & row & Known & Certified).
    exists e. split; [exact Alloc|]. split; [exact Args|]. split; [exact Result|].
    split; [exact End|]. split.
    + exact (lifetime_later _ _ _ _ _ _ _ (Retired e result) Done).
    + destruct (suffix_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Certified At Step Next)
        as (op & post & Accepted & Run & Edge).
      exact (retired_enter _ _ _ _ _ _ _ _ _ _ _ Table Edge
        (suffix_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Done
          (suffix_arrives _ _ _ _ _ _ _ _ _ _ _ _ Past) Known Accepted Run)).
Qed.

(** ## The former payload

    The result identifies the allocation that supplied
    the argument to the observed call. Every later
    operand ends before its first byte or starts after
    its last byte. The checker also rules out indexed
    shadow transfers at those instructions. *)

Theorem no_released_access rt hs entry code a w cx table tick site before result n pc v :
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_suffix rt hs entry code (initial w) tick site before result n pc v ->
  exists e, allocation_occurred rt hs entry (release_code code) a w tick e /\
    release_arguments a w e before /\ release_result w e before result /\
    read_at S64 (bytes before) (allocation_base e - 16) = allocation_limit e /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    exists op, audit_decode (release_view (Ins name suffix args)) = Some op /\
      allocation_direct op /\
      forall addr width need, touches op = Operand addr width need ->
        let p := effective_address addr v in
        p + width <= allocation_base e \/ allocation_limit e <= p.
Proof.
  intros Caller Table Path.
  destruct (retired_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Table Path)
    as (e & Alloc & Args & Result & End & Done & row & [Phase Known] & Certified).
  exists e. split; [exact Alloc|]. split; [exact Args|]. split; [exact Result|].
  split; [exact End|]. intros name suffix args At.
  destruct (release_instruction_checked _ _ _ _ _ _ _ _ _ Certified At)
    as (op & post & Decode & Accepted).
  pose proof (release_seen _ _ _ _ _ _ _ _ (suffix_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path)) as Seen.
  pose proof (release_accepted _ _ _ _ (Retired e result) _ _ _ _ _ _ _ _ _
    Caller Seen Done Phase Known Accepted) as Reason.
  exists op. split; [exact Decode|]. split.
  - exact (proj1 (release_operands _ _ _ _ _ _ _ _ _ _ At Reason)).
  - intros addr width need Touch p.
    destruct Reason as [k stack _ [_ Permission] _ _|helper _ -> _ _|other _ -> _ _ _];
      try discriminate.
    rewrite Touch in Permission. pose proof (proj1 (proj2 Alloc)) as Fresh.
    exact (released_disjoint _ _ _ _ _ _ (caller_layout _ _ _ Caller) Fresh
      (released_allowed _ _ _ _ _ _ _ (caller_layout _ _ _ Caller) Fresh
        (caller_fresh _ _ _ Caller) (operand_positive _ _ _ _ Touch) (proj1 Permission))).
Qed.
