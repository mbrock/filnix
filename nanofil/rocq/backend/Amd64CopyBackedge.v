(** The comparison can end the loop. Otherwise a
    second branch can bypass the runtime call. A
    third route goes through the poll and restores
    the current origin in the frame. We check all
    three routes with the same header invariant. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph Amd64EmitJump
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry
  Amd64EmitLiteral Amd64PatchStore Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64EmitBranch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition copy_loop_target := ".Lcopy_loop.loop".
Definition copy_poll_target := ".Lcopy_loop.loop..t.poll".
Definition copy_exit_target := ".Lcopy_loop.exit".

Definition copy_turn := firstn 11 copy_back.
Definition copy_again := [ins0 "jmp" [sym copy_loop_target]].
Definition copy_turn_rows := branch_rows copy_bounds copy_start copy_turn.

Lemma copy_back_parts :
  copy_back = copy_turn ++ label copy_poll_target :: copy_again.
Proof. vm_compute. reflexivity. Qed.

Theorem turn_copy code table pc :
  checked_edge weaker table copy_start (label_pc code copy_exit_target) = true ->
  checked_edge weaker table copy_start (label_pc code copy_poll_target) = true ->
  segment copy_bounds code copy_cx table pc copy_start copy_turn copy_turn_rows (Some copy_start).
Proof.
  intros Exit Poll. apply (branch_segment _ _ _ _ _ _ _
    [(copy_exit_target,copy_start);(copy_poll_target,copy_start)]).
  - vm_compute. reflexivity.
  - cbn [exits_checked forallb]. now rewrite Exit, Poll.
Qed.

(** The header cannot demand the original value of
    R12. The backedge replaces the counter, even in
    a trip that takes the fast path past the poll. *)
Example counter_is_new :
  let old := Knowledge (remember_reg (words copy_start) R12 (Some (Origin R8 0))) [] in
  branches_to copy_bounds old copy_turn
    [(copy_exit_target,copy_start);(copy_poll_target,old)] old = false.
Proof. vm_compute. reflexivity. Qed.
