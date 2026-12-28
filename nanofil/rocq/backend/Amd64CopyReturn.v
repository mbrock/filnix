(** The exit path restores the saved registers and
    clears the status register. We follow the final
    return through the procedure runner, which gives
    a complete trace of the call and identifies all
    attempts to access object data. *)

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
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CopyStart Amd64FipStoreExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_unlink_ops :=
  [Ordinary (ILoad S64 (mkAddress RBP (-16)) RSI);
   Ordinary (ILoad S64 (mkAddress RBP (-64)) RDI);
   Ordinary (IStore S64 RDI (mkAddress RSI 16))].

Definition copy_pop_ops :=
  [Ordinary (ILoad S64 (mkAddress RBP (-32)) RBX);
   Ordinary (ILoad S64 (mkAddress RBP (-40)) R12);
   Leave].

Lemma walk_clear rt hs code tick pc v :
  decoded_at code pc [clear_status] ->
  exists t, walk rt hs code tick pc v [] (S tick) (S pc) t /\
    bytes t = bytes v /\ get_reg S64 RAX t = 0.
Proof.
  intro Decode.
  assert (Run : exists t, audit_step rt (hs tick pc) clear_status v = Some (Continue None,t)).
  { eexists. reflexivity. }
  destruct Run as [t Step].
  destruct (clear_status_step _ _ _ _ Step) as (Bytes & _ & Value).
  exists t. split; [|exact (conj Bytes Value)].
  exact (walk_single _ _ _ _ _ _ _ _ _ _ Decode Step eq_refl).
Qed.

Lemma copy_epilogue n ms w rt hs tick v :
  let pc := turn_pc ms in
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick (pc + 14) v ->
  exists t, walk rt hs (copy_listing n ms) tick (pc + 14) v [] (tick + 7) (pc + 21) t /\
    keeps_payload w v t /\ get_reg S64 RAX t = 0.
Proof.
  intros pc Checked Seen.
  pose proof (copy_prepared _ _ _ _ Checked) as Call.
  assert (Unlink : decoded_at (copy_listing n ms) (pc + 14) copy_unlink_ops).
  { apply decoded_suffix. reflexivity. }
  assert (Clear : decoded_at (copy_listing n ms) (pc + 17) [clear_status]).
  { apply decoded_suffix. reflexivity. }
  assert (Pop : decoded_at (copy_listing n ms) (pc + 18) copy_pop_ops).
  { apply decoded_suffix. reflexivity. }
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ Call Seen Unlink ltac:(repeat constructor))
    as (u & First & Bytes & _).
  change (List.length copy_unlink_ops) with 3%nat in First. rewrite <- Nat.add_assoc in First.
  destruct (walk_clear rt hs _ (tick+3)%nat _ u Clear) as (r & Step & Data & Zero).
  replace (S (pc + 17)) with (pc + 18)%nat in Step by lia.
  pose proof (walk_before First Step) as Start.
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ Call
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Seen) Pop ltac:(repeat constructor))
    as (t & Run & Same & Regs).
  exists t. split.
  - change (List.length copy_pop_ops) with 3%nat in Run.
    rewrite <- (Nat.add_assoc pc) in Run.
    replace (tick + 7)%nat with (S (tick + 3) + 3)%nat by lia.
    exact (walk_before Start Run).
  - split.
    + intros x Cell. now rewrite (Same _ Cell), Data, (Bytes _ Cell).
    + now rewrite (Regs RAX eq_refl).
Qed.

Theorem run_copy_return n ms w rt hs tick v events :
  let code := copy_listing n ms in
  checked_copy n ms w rt ->
  walk rt hs code 0 5 (initial w) events tick (turn_pc ms + 14) v ->
  exists target t tr,
    completes rt hs copy_entry code (initial w) (Returned target) t tr /\
    restored copy_bounds w target t /\ get_reg S64 RAX t = 0 /\
    keeps_payload w v t /\ payload_trace code (initial w) tr = events /\
    ordered_attempts rt hs copy_entry code (initial w) events.
Proof.
  intros code Checked Walk.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Walk (copy_begin n ms w rt hs)) as Seen.
  destruct (copy_epilogue _ _ _ _ _ _ _ Checked Seen) as (u & Path & Keeps & Zero).
  assert (Ret : nth_error code (turn_pc ms + 21) = Some (ins0 "ret" [])).
  { unfold code. rewrite line_suffix. reflexivity. }
  destruct (walk_return _ _ _ _ _ _ _ _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
    (copy_unique n ms) (proj1 (copy_at_front n ms)) (walk_after Walk Path) Ret eq_refl)
    as (target & t & tr & Finished & Restored & Same & Value & Events).
  exists target,t,tr. split; [exact Finished|]. split; [exact Restored|].
  split; [congruence|]. split.
  - intros x Cell. now rewrite Same, (Keeps _ Cell).
  - split; [exact Events|]. rewrite <- Events. exact (proj2 (proj2 (proj2 Finished))).
Qed.
