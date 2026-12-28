(** The loop header keeps only the facts that
    survive a poll. They describe the original
    buffer address, its lower bound, the thread,
    and the registers we must restore. A new
    trip starts with no permission to touch the
    buffer. *)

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
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition copy_prefix := firstn 4 copy_header.
Definition copy_prologue := skipn 5 copy_header ++ [label ".Lcopy_loop.entry"].

Definition copy_words (address lower : option origin) :=
  Facts (fun r =>
    match r with
    | RAX => address
    | RCX => lower
    | RBP => Some (Origin RSP (-8))
    | RBX => Some (Origin RDX 0)
    | R13 | R14 | R15 => Some (Origin r 0)
    | _ => None
    end)
    [(-8,Origin RBP 0);(-24,Origin RDI 0);(-40,Origin RBX 0);
     (-48,Origin R12 0);(-56,Origin RCX 0)]%Z.

Definition copy_start := Knowledge (copy_words None None) [].
Definition copy_ready :=
  Knowledge (copy_words (Some (Origin RDX 0)) (Some (Origin RCX 0))) [].

Definition copy_header_rows := local_rows copy_bounds starts copy_prologue.
Definition copy_setup_rows := local_rows copy_bounds copy_start copy_setup.

Lemma enter_copy code table pc :
  segment copy_bounds code copy_cx table pc starts
    copy_prologue copy_header_rows (Some copy_start).
Proof. apply reaches_segment. vm_compute. reflexivity. Qed.

Lemma begin_trip code table pc :
  segment copy_bounds code copy_cx table pc copy_start
    copy_setup copy_setup_rows (Some copy_ready).
Proof. apply reaches_segment. vm_compute. reflexivity. Qed.


(** ## The two exits

    The successful path unlinks the [[frame]] and
    restores the saved registers. On failure the
    reporter uses the address and lower bound in
    the scratch registers. The call ends the path
    before the following trap instruction. *)

Definition copy_leave := firstn 7 copy_exit.
Definition copy_exit_rows := closing_rows copy_bounds copy_start copy_leave.

Lemma leave_copy code table pc :
  segment copy_bounds code copy_cx table pc copy_start copy_exit copy_exit_rows None.
Proof.
  assert (End : copy_exit = copy_leave ++ [ins0 "ret" []]) by (vm_compute; reflexivity).
  rewrite End. apply closing_segment. vm_compute. reflexivity.
Qed.

Definition copy_failure n := check_fail_label copy_cx (patch_kind n).
Definition copy_report n := firstn 3 (skipn 1 (copy_handler n)).
Definition copy_report_lines n := copy_report n ++ [report_call].
Definition copy_report_rows n := closing_rows copy_bounds copy_ready (copy_report n).

Lemma copy_handler_parts n :
  copy_handler n = label (copy_failure n) :: copy_report_lines n ++ [ins0 "ud2" []].
Proof. reflexivity. Qed.

Lemma report_copy n code table pc :
  segment copy_bounds code copy_cx table pc copy_ready (copy_report_lines n)
    (copy_report_rows n) None.
Proof.
  unfold copy_report_lines. apply closing_segment. reflexivity.
Qed.
