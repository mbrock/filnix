(** The backedge can go straight to the next trip
    or call the poll helper first. We follow both
    paths. The helper must preserve the counter and
    the frame. The proof of the address trace lets
    the helper change writable object data. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CountedNative Amd64CopyStart Amd64CopyCountdown.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition counted_resumes a w rt :=
  exists location, symbol_address rt copy_location = Some location /\
    resumes_poll a w rt location.

Definition copy_resumes := counted_resumes copy_bounds.

Lemma counted_reset site w rt hs tick v :
  let pc := counted_turn site in
  counted_call site w rt -> counted_seen site w rt hs tick (pc + 9) v ->
  copy_linked rt ->
  exists t, walk rt hs (counted_code site) tick (pc + 9) v [] (tick + 2) (pc + 12) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v.
Proof.
  intros pc Checked Seen Linked.
  pose proof (counted_offsets _ _ _ Checked) as Code.
  pose proof (count_reset _ Code) as Restore. fold pc in Restore.
  assert (Private : Forall (private_op rt) (restore_ops site)).
  { repeat constructor. exact Linked. }
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ (counted_prepared _ _ _ Checked)
    Seen Restore Private) as (t & Run & Same & Regs).
  change (List.length (restore_ops site)) with 2%nat in Run. rewrite <- Nat.add_assoc in Run.
  exists t. split; [|exact (conj Same (Regs R12 eq_refl))].
  pose proof (count_join _ Code) as LabelAt. fold pc in LabelAt.
  replace (pc + 12)%nat with (S (pc + 11)) by lia.
  exact (walk_before Run (WalkLabel _ _ _ _ _ _ _ _ _ _ _ LabelAt (WalkHere _ _ _ _ _ _))).
Qed.

Lemma counted_helper site w rt hs tick v :
  let pc := counted_turn site in
  counted_call site w rt -> counted_seen site w rt hs tick (pc + 7) v ->
  counted_resumes (counted_bounds site) w rt ->
  exists t, walk rt hs (counted_code site) tick (pc + 7) v [] (tick + 2) (pc + 9) t /\
    (quiet_poll w rt -> keeps_payload w v t) /\ get_reg S64 R12 t = get_reg S64 R12 v.
Proof.
  intros pc Checked Seen (location & Linked & Resume).
  pose proof (counted_offsets _ _ _ Checked) as Code.
  pose proof (count_argument _ Code) as Op. fold pc in Op.
  destruct (walk_rip rt hs _ tick _ v _ _ _ Op Linked) as (u & Step & Data & Arg & Other).
  replace (S (pc + 7)) with (pc + 8)%nat in Step by lia.
  pose proof (count_call _ Code) as At. fold pc in At.
  destruct (walk_call _ _ _ _ _ _ _ _ _ _ _ (counted_prepared _ _ _ Checked)
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Step Seen) At eq_refl Resume Arg)
    as (t & Call & Regs & Bytes).
  exists t. split.
  - replace (tick + 2)%nat with (S (S tick)) by lia.
    replace (pc + 9)%nat with (S (pc + 8)) by lia. exact (walk_before Step Call).
  - split.
    + intros Quiet x Cell. now rewrite (Bytes Quiet _ Cell), Data.
    + transitivity (get_reg S64 R12 u); [apply Regs|apply Other; discriminate].
      cbn [caller_saved In]. intuition discriminate.
Qed.

(** ## The common jump

    The fast path skips four instructions. Both
    paths reach the same jump with the decremented
    count. The jump takes control back to the
    instructions that reload the pointer. *)

Lemma counted_poll_join site w rt hs tick v :
  let pc := counted_turn site in
  counted_call site w rt -> counted_seen site w rt hs tick (flag_target site v) v ->
  copy_linked rt -> counted_resumes (counted_bounds site) w rt ->
  exists k t, walk rt hs (counted_code site) tick (flag_target site v) v [] k (pc + 12) t /\
    (quiet_poll w rt -> keeps_payload w v t) /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    (k = tick \/ k = (tick + 4)%nat).
Proof.
  intros pc Checked Seen Linked Resume.
  unfold flag_target in Seen |- *. destruct (flags v ZF).
  - exists tick,v. split; [constructor|].
    split; [now intros _ x Cell|auto].
  - destruct (counted_helper _ _ _ _ _ _ Checked Seen Resume)
      as (u & Step & First & Value).
    destruct (counted_reset _ _ _ _ _ _ Checked
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Step Seen) Linked)
      as (t & Run & Same & Count).
    exists (tick + 2 + 2)%nat,t. split; [exact (walk_before Step Run)|].
    split.
    + intro Quiet. exact (payload_then _ _ _ _ (First Quiet) Same).
    + split; [congruence|right;lia].
Qed.

Theorem counted_next_trip site w rt hs tick v :
  let pc := counted_turn site in
  counted_call site w rt -> counted_seen site w rt hs tick (pc + 3) v ->
  copy_linked rt -> counted_resumes (counted_bounds site) w rt ->
  exists k t, walk rt hs (counted_code site) tick (pc + 3) v [] k (counted_head site) t /\
    (quiet_poll w rt -> keeps_payload w v t) /\ get_reg S64 R12 t = get_reg S64 R10 v /\
    (k = (tick + 5)%nat \/ k = (tick + 9)%nat).
Proof.
  intros pc Checked Seen Linked Resume.
  destruct (counted_poll_test _ _ _ _ _ _ Checked Seen) as (u & Test & First & Value).
  destruct (counted_poll_join _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Test Seen) Linked Resume)
    as (k & t & Join & Same & Count & Time).
  pose proof (counted_offsets _ _ _ Checked) as Code.
  pose proof (count_jump _ Code) as To. fold pc in To.
  pose proof (walk_jump rt hs _ k _ t _ _ To (count_head _ Code)) as Back.
  exists (S k),t. split; [exact (walk_before Test (walk_before Join Back))|].
  split.
  - intro Quiet. exact (payload_then _ _ _ _ First (Same Quiet)).
  - split; [congruence|lia].
Qed.
