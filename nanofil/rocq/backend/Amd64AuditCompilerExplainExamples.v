(** We run the diagnostic from the same source modules
    as the audited compiler. It can name a function and
    an instruction without any manual choice of calling
    convention, stack extent or entry label.

    The examples also distinguish an instruction rejected
    by the checker from a table that simply needs another
    pass through a loop. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Regs Checks Amd64Word Amd64Machine
  Amd64CompiledExamples Amd64ProcedureLoopCount Amd64ProcedureLoopIR
  Amd64ProcedureRoundTrip Amd64PointerCasExamples Amd64ProcedureExtended
  Amd64RawAuthorityExamples Amd64StaticUsesExamples Amd64AuditState Amd64AuditClaims
  Amd64AuditDiagnostic Amd64AuditExplain Amd64AuditRefusal Amd64AuditExplainExamples
  Amd64AuditProcedureExplain Amd64AuditCompilerExplain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition explain_combined := explain_compile 2 CMCombined.

(** ## Compiling the examples

    The successful examples cover a loop, a lower half
    check, reuse of a range and extended precision. The
    loop needs a second pass to reconcile the facts after
    the back edge. *)

Example combined_explanations :
  map explain_combined
    [unchecked_repeat;unchecked_reads;unchecked_stores;unchecked_byte;unchecked_extended]
    = [None;None;None;None;None].
Proof. vm_compute. reflexivity. Qed.

Example explains_loop_pass :
  let move := Amd64StaticUsesReport.rendered_line (ins "mov" "q" [reg "r12";reg "rax"]) in
  explain_compile 1 CMCombined unchecked_repeat =
    Some (RejectedProcedure 0 repeat_entry
      (AbiFailure (RejectedLine 24 (RejectedEdge None (InsufficientFacts 25))) None)
      (Some (DiagnosticContext (Some move) (Some (1,1,"check",24,0,move))))).
Proof. vm_compute. reflexivity. Qed.

(** ## The edited loop

    We remove the read-only bit from the flag test.
    The audit retains evidence of a nonzero root but
    fails to establish write permission at the store. *)

Example explains_mask_change :
  let store := Amd64StaticUsesReport.rendered_line (ins "mov" "q" [reg "rbx";mem 0 "rax"]) in
  explain_output 2 repeat_module [[weakened_mask]] =
    Some (RejectedProcedure 0 repeat_entry
      (AbiFailure (RejectedLine 37 RejectedTransfer)
        (Some (NoPermission (NoCoveringSpan (Origin RDX 0) 8 Write 1 [Nonzero RCX]))))
      (Some (DiagnosticContext (Some store) (Some (1,1,"check",24,13,store))))).
Proof. vm_compute. reflexivity. Qed.
