(** The loop reloads the lower bound and runs
    the full check on every trip. Its decision
    depends on the argument and the object headers.
    The poll contract preserves those inputs even
    when a helper changes the contents of the buffer. *)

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
  Amd64PatchBody Amd64EmitLinear Amd64EmitSpan Amd64BufferGuard Amd64CopyGuard Amd64CopyStart.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition after_copy_test ms (pass : bool) :=
  if pass then 37%nat else (turn_pc ms + 32)%nat.

Lemma copy_guard_at n ms :
  placed (copy_listing n ms) 26 (copy_guard n).
Proof. repeat split; reflexivity. Qed.

Lemma copy_decides n ms w rt hs tick u pass :
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick 26 u ->
  access_decision (buffer_check n w) = Some pass ->
  decides (copy_guard n) u (copy_failure n) pass.
Proof.
  intros Checked Seen Decision.
  pose proof (copy_known _ _ _ _ _ _ _ Checked Seen) as Known.
  destruct (buffer_guard_decides _ copy_cx _ _ _ (checked_span _ _ _ _ Checked)
    (checked_layout _ _ _ _ Checked) (or_introl eq_refl) (proj1 Known)
    (known_input _ _ _ _ RAX RDX Known eq_refl) (known_input _ _ _ _ RCX RCX Known eq_refl))
    as (p & Answer & Guard).
  rewrite Answer in Decision. now injection Decision as <-.
Qed.

Definition ready_pointer w v :=
  get_reg S64 RBX v = buffer_base w /\
  get_reg S64 RAX v = buffer_base w /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).

Lemma copy_pointer_ready w u v :
  holds_all copy_bounds w copy_ready u ->
  check_keeps u v -> ready_pointer w v.
Proof.
  intros Known (_ & _ & Reg).
  unfold ready_pointer, get_reg. rewrite !Reg by discriminate.
  exact (conj (known_input _ _ _ _ RBX RDX Known eq_refl)
    (conj (known_input _ _ _ _ RAX RDX Known eq_refl)
          (known_input _ _ _ _ RCX RCX Known eq_refl))).
Qed.

Theorem copy_test n ms w rt hs tick v pass :
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick 24 v ->
  access_decision (buffer_check n w) = Some pass ->
  exists k t, walk rt hs (copy_listing n ms) tick 24 v [] k (after_copy_test ms pass) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    ready_pointer w t.
Proof.
  intros Checked Seen Decision.
  destruct (copy_reload _ _ _ _ _ _ _ Checked Seen) as (u & Reload & Bytes & Count & Known).
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Reload Seen) as At.
  pose proof (copy_decides _ _ _ _ _ _ _ _ Checked At Decision) as Test.
  destruct (walk_guard rt hs (copy_listing n ms) (tick+2) 26 u copy_cx None n Write 1
    (copy_failure n) pass (turn_pc ms + 32)
    (placed_instructions _ _ _ (copy_guard_at n ms))
    (buffer_guard_quiet _ _ (checked_span _ _ _ _ Checked)) Test
    (proj2 (proj2 (copy_targets n ms)))) as (k & t & Kept & Branch).
  exists k,t. split; [exact (walk_before Reload Branch)|]. split.
  - intros x Cell. rewrite (proj1 Kept). now apply Bytes.
  - split; [|exact (copy_pointer_ready _ _ _ Known Kept)].
    rewrite <- Count. unfold get_reg. now rewrite (proj2 (proj2 Kept)) by discriminate.
Qed.
