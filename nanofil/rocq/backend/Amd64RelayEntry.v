(** We prove the parts of a relay that surround
    the two accesses. At the loop header RBX
    carries the caller's pointer, and the frame
    holds its original lower bound. We deliberately
    drop the guard results when the loop comes
    back through a poll. *)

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
  Amd64EmitBranch Amd64CopyBackedge Amd64Overlay Amd64TwinWords
  Amd64Relay Amd64RelayFuse Amd64RelayLayout Amd64RelayBody Amd64RelayCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition relay_prefix_lines inline := firstn 4 (relay_header inline).
Definition relay_prologue inline := skipn 5 (relay_header inline) ++ [label ".Lcopy_loop.entry"].

Definition relay_saved (inline : bool) :=
  let t := if inline then -32%Z else -24%Z in
  [(-8,Origin RBP 0);(t,Origin RDI 0);(t-16,Origin RBX 0);
   (t-24,Origin R12 0);(t-40,Origin RCX 0)]%Z.

Definition relay_words inline (ax lower sum : option origin) :=
  Facts (fun r =>
    match r with
    | RAX => ax
    | RCX => lower
    | R11 => sum
    | RBP => Some (Origin RSP (-8))
    | RBX => Some (Origin RDX 0)
    | R13 | R14 | R15 => Some (Origin r 0)
    | _ => None
    end) (relay_saved inline).

Definition relay_start inline := Knowledge (relay_words inline None None None) [].
Definition relay_ready inline :=
  Knowledge (relay_words inline (Some (Origin RDX 0)) (Some (Origin RCX 0)) None) [].

Definition relay_header_rows inline := local_rows relay_bounds starts (relay_prologue inline).
Definition relay_setup_rows inline := local_rows relay_bounds (relay_start inline) (relay_setup inline).

Lemma enter_relay inline code table pc :
  segment relay_bounds code (relay_cx inline) table pc starts
    (relay_prologue inline) (relay_header_rows inline) (Some (relay_start inline)).
Proof. apply reaches_segment. destruct inline; vm_compute; reflexivity. Qed.

Lemma begin_relay inline code table pc :
  segment relay_bounds code (relay_cx inline) table pc (relay_start inline)
    (relay_setup inline) (relay_setup_rows inline) (Some (relay_ready inline)).
Proof. apply reaches_segment. destruct inline; vm_compute; reflexivity. Qed.

Definition relay_turn inline := firstn 11 (relay_back inline).
Definition relay_turn_rows inline := branch_rows relay_bounds (relay_start inline) (relay_turn inline).

Lemma relay_back_parts inline :
  relay_back inline = relay_turn inline ++ label copy_poll_target :: copy_again.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Theorem turn_relay inline code table pc :
  let k := relay_start inline in
  checked_edge weaker table k (label_pc code copy_exit_target) = true ->
  checked_edge weaker table k (label_pc code copy_poll_target) = true ->
  segment relay_bounds code (relay_cx inline) table pc k
    (relay_turn inline) (relay_turn_rows inline) (Some k).
Proof.
  intros k Exit Poll. apply (branch_segment _ _ _ _ _ _ _
    [(copy_exit_target,k);(copy_poll_target,k)]).
  - destruct inline; vm_compute; reflexivity.
  - cbn [exits_checked forallb]. now rewrite Exit, Poll.
Qed.


(** ## Closing paths

    The successful return restores the frame and
    the saved registers. On failure the reporter
    receives the address and the lower bound. We
    use the same proof at both failure labels. *)

Definition relay_leave inline := firstn 7 (relay_exit inline).
Definition relay_exit_rows inline :=
  closing_rows relay_bounds (relay_start inline) (relay_leave inline).

Lemma leave_relay inline code table pc :
  segment relay_bounds code (relay_cx inline) table pc (relay_start inline)
    (relay_exit inline) (relay_exit_rows inline) None.
Proof.
  assert (End : relay_exit inline = relay_leave inline ++ [ins0 "ret" []])
    by (destruct inline; vm_compute; reflexivity).
  rewrite End. apply closing_segment. destruct inline; vm_compute; reflexivity.
Qed.

Definition relay_failure inline k := check_fail_label (relay_cx inline) k.
Definition relay_report inline k := firstn 3 (skipn 1 (relay_handler inline k)).
Definition relay_report_lines inline k := relay_report inline k ++ [report_call].
Definition relay_report_rows inline k :=
  closing_rows relay_bounds (relay_start inline) (relay_report inline k).

Lemma relay_handler_parts inline k :
  relay_handler inline k =
    label (relay_failure inline k) :: relay_report_lines inline k ++ [ins0 "ud2" []].
Proof. reflexivity. Qed.

Lemma report_relay inline k code table pc :
  segment relay_bounds code (relay_cx inline) table pc (relay_start inline)
    (relay_report_lines inline k) (relay_report_rows inline k) None.
Proof.
  unfold relay_report_lines. apply closing_segment. destruct inline; reflexivity.
Qed.
