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
  Amd64EmitBranchWalk Amd64CopyIRCount Amd64CountedNative Amd64CopyStart Amd64FipStoreExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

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

Lemma counted_epilogue site w rt hs tick v :
  let pc := counted_turn site in
  counted_call site w rt -> counted_seen site w rt hs tick (pc + 14) v ->
  exists t, walk rt hs (counted_code site) tick (pc + 14) v [] (tick + 7) (pc + 21) t /\
    keeps_payload w v t /\ get_reg S64 RAX t = 0.
Proof.
  intros pc Checked Seen.
  pose proof (counted_prepared _ _ _ Checked) as Call.
  pose proof (counted_offsets _ _ _ Checked) as Code.
  pose proof (count_unlink _ Code) as Unlink. fold pc in Unlink.
  pose proof (count_clear _ Code) as Clear. fold pc in Clear.
  pose proof (count_pop _ Code) as Pop. fold pc in Pop.
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ Call Seen Unlink ltac:(repeat constructor))
    as (u & First & Bytes & _).
  change (List.length (unlink_ops site)) with 3%nat in First. rewrite <- Nat.add_assoc in First.
  destruct (walk_clear rt hs _ (tick+3)%nat _ u Clear) as (r & Step & Data & Zero).
  replace (S (pc + 17)) with (pc + 18)%nat in Step by lia.
  pose proof (walk_before First Step) as Start.
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ Call
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Seen) Pop ltac:(repeat constructor))
    as (t & Run & Same & Regs).
  exists t. split.
  - change (List.length (pop_ops site)) with 3%nat in Run.
    rewrite <- (Nat.add_assoc pc) in Run.
    replace (tick + 7)%nat with (S (tick + 3) + 3)%nat by lia.
    exact (walk_before Start Run).
  - split.
    + intros x Cell. now rewrite (Same _ Cell), Data, (Bytes _ Cell).
    + now rewrite (Regs RAX eq_refl).
Qed.

Theorem run_counted_return site w rt hs tick v events :
  let code := counted_code site in
  counted_call site w rt ->
  walk rt hs code 0 5 (initial w) events tick (counted_turn site + 14) v ->
  exists target t tr,
    completes rt hs copy_entry code (initial w) (Returned target) t tr /\
    restored (counted_bounds site) w target t /\ get_reg S64 RAX t = 0 /\
    keeps_payload w v t /\ payload_trace code (initial w) tr = events /\
    ordered_attempts rt hs copy_entry code (initial w) events.
Proof.
  intros code Checked Walk.
  pose proof (counted_offsets _ _ _ Checked) as Code.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Walk (counted_begin _ _ _ _ Code)) as Seen.
  destruct (counted_epilogue _ _ _ _ _ _ Checked Seen) as (u & Path & Keeps & Zero).
  pose proof (count_ret _ Code) as Ret.
  destruct (walk_return _ _ _ _ _ _ _ _ _ _ _ _ (counted_prepared _ _ _ Checked)
    (count_unique _ Code) (count_entry _ Code) (walk_after Walk Path) Ret eq_refl)
    as (target & t & tr & Finished & Restored & Same & Value & Events).
  exists target,t,tr. split; [exact Finished|]. split; [exact Restored|].
  split; [congruence|]. split.
  - intros x Cell. now rewrite Same, (Keeps _ Cell).
  - split; [exact Events|]. rewrite <- Events. exact (proj2 (proj2 (proj2 Finished))).
Qed.
