(** The patch certificate starts from the caller's
    registers. It tracks the pointer, its lower bound,
    the saved frame pointer and the thread word through
    the prologue. The failure path uses the same thread
    word to link the frame before reporting an error. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition patch_words (addr : option origin) :=
  Facts (fun r =>
    match r with
    | RAX => addr
    | RDX | RSP | RSI | RDI | R8 | R9 | R11 => None
    | RBP => Some (Origin RSP (-8))
    | R10 => Some (Origin RDX 0)
    | _ => Some (Origin r 0)
    end)
    [(-8,Origin RBP 0);(-16,Origin RDI 0)]%Z.

Definition patch_ready := Knowledge (patch_words (Some (Origin RDX 0))) [].
Definition patch_prologue := skipn 5 patch_header.
Definition entry_rows := local_rows patch_bounds_abi starts patch_prologue.

Lemma enter_patch code table pc :
  segment patch_bounds_abi code patch_cx table pc starts
    patch_prologue entry_rows (Some patch_ready).
Proof. apply reaches_segment. vm_compute. reflexivity. Qed.

(** ## Returning

    The stores can discard the scratch address after each
    use. Neither the pointer nor its capability is needed
    to restore the saved registers and return. *)

Definition patch_done :=
  Knowledge (Facts (fun r =>
    match r with
    | RBP => Some (Origin RSP (-8))
    | RBX | R12 | R13 | R14 | R15 => Some (Origin r 0)
    | _ => None
    end) [(-8,Origin RBP 0)]%Z) [].
Definition patch_leave := firstn 2 patch_exit.
Definition return_rows := closing_rows patch_bounds_abi patch_done patch_leave.

Lemma leave_patch code table pc :
  segment patch_bounds_abi code patch_cx table pc patch_done patch_exit return_rows None.
Proof.
  change patch_exit with (patch_leave ++ [ins0 "ret" []]).
  apply closing_segment. vm_compute. reflexivity.
Qed.

(** ## Reporting a failed check

    The branch target is the line after the handler label.
    The reporter stops execution in the procedure model.
    The trap instruction after the call is unreachable. *)

Definition patch_failure n := check_fail_label patch_cx (patch_kind n).
Definition patch_report n := firstn 10 (skipn 1 (patch_handler n)).
Definition report_call := ins0 "call" [plt "filc_optimized_access_check_fail"].
Definition report_lines n := patch_report n ++ [report_call].
Definition report_rows n := closing_rows patch_bounds_abi patch_ready (patch_report n).

Lemma patch_handler_parts n :
  patch_handler n = label (patch_failure n) :: report_lines n ++ [ins0 "ud2" []].
Proof. reflexivity. Qed.

Lemma report_patch n code table pc :
  segment patch_bounds_abi code patch_cx table pc patch_ready (report_lines n)
    (report_rows n) None.
Proof.
  unfold report_lines. apply closing_segment. reflexivity.
Qed.
