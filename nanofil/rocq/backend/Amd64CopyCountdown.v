(** The same subtraction determines the value for
    the next trip and whether that trip will run.
    The emitter compares the new count with zero
    before it examines the thread's poll flag. *)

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
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CopyStart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition count_target ms i :=
  if decrement_word i =? 0 then (turn_pc ms + 14)%nat else (turn_pc ms + 3)%nat.

Theorem copy_countdown n ms rt hs tick v i :
  get_reg S64 R12 v = i ->
  exists t, walk rt hs (copy_listing n ms) tick (turn_pc ms) v [] (tick + 3)
    (count_target ms i) t /\
    get_reg S64 R10 t = decrement_word i /\ bytes t = bytes v.
Proof.
  intros <-. refine (walk_offset_test _ _ _ _ _ _ R12 R10 (-1) copy_exit_target _ _ _ _).
  - rewrite <- (Nat.add_0_r (turn_pc ms)). apply decoded_suffix. reflexivity.
  - apply decoded_suffix. reflexivity.
  - exact (proj1 (proj2 (copy_targets n ms))).
Qed.

Definition copy_flag_ops :=
  [Ordinary (ILoad S64 (mkAddress RBP (-16)) RDI);
   TestByte 14 (mkAddress RDI 8)].

Definition flag_target ms t :=
  if flags t ZF then (turn_pc ms + 12)%nat else (turn_pc ms + 7)%nat.

Lemma poll_test n ms w rt hs tick v :
  let pc := turn_pc ms in
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick (pc + 4) v ->
  exists t, walk rt hs (copy_listing n ms) tick (pc + 4) v [] (tick + 3) (flag_target ms t) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v.
Proof.
  intros pc Checked Seen.
  assert (Read : decoded_at (copy_listing n ms) (pc + 4) copy_flag_ops).
  { apply decoded_suffix. reflexivity. }
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
    Seen Read ltac:(repeat constructor)) as (t & Test & Data & Regs).
  assert (JumpTo : decoded_at (copy_listing n ms) (pc + 6) [Jump (Some CondE) copy_poll_target]).
  { apply decoded_suffix. reflexivity. }
  pose proof (walk_if rt hs _ (tick+2)%nat _ t _ _ _ JumpTo (proj1 (copy_targets n ms))) as Branch.
  change (List.length copy_flag_ops) with 2%nat in Test.
  rewrite <- Nat.add_assoc in Test.
  cbn [condition_holds] in Branch.
  replace (S (pc + 6)) with (pc + 7)%nat in Branch by lia.
  exists t. split.
  - replace (tick + 3)%nat with (S (tick + 2)) by lia.
    exact (walk_before Test Branch).
  - exact (conj Data (Regs R12 eq_refl)).
Qed.

Theorem copy_poll_test n ms w rt hs tick v :
  let pc := turn_pc ms in
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick (pc + 3) v ->
  exists t, walk rt hs (copy_listing n ms) tick (pc + 3) v [] (tick + 4) (flag_target ms t) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R10 v.
Proof.
  intros pc Checked Seen.
  assert (Move : decoded_at (copy_listing n ms) (pc + 3) [Ordinary (IMov S64 (SReg R10) R12)]).
  { apply decoded_suffix. reflexivity. }
  destruct (walk_assign rt hs _ tick _ v _ _ Move) as (u & Step & Same & Value).
  replace (S (pc + 3)) with (pc + 4)%nat in Step by lia.
  destruct (poll_test _ _ _ _ _ _ _ Checked (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Step Seen))
    as (t & Path & Keeps & Count).
  exists t. split.
  - replace (tick + 4)%nat with (S tick + 3)%nat by lia. exact (walk_before Step Path).
  - split; [|congruence]. intros x Cell. now rewrite (Keeps _ Cell), Same.
Qed.
