(** The tests compile the same loop with both
    candidate orders. We then keep the proposed
    certificate and change one instruction at a
    time. This exercises the check, a later load,
    the counter update and the poll backedge. *)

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
  Amd64EmitBranch Amd64CopyBackedge Amd64MovesSupport Amd64CopyGuard Amd64CopyGraph
  Fuse Abi Emit EmitModule Amd64Compiled Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64PatchFuse Amd64EmitSafety Amd64EmitValidate
  Amd64CopyPlan Amd64CopyBlocks Amd64BufferModule Amd64CopyCertificate Amd64AuditExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_result n s d ms :=
  let f := copy_loop n s d ms in
  option_map (check_explanation (module_symbols [IFunc f]) f)
    (emit_explained certify_copy_loop [IFunc f] f).

Example copy_trials :
  copy_result 8 0 0 [] = Some true /\
  copy_result 16 0 1 [Move Write 8] = Some true /\
  copy_result 16 0 1 slide = Some true /\
  copy_result 2147483647 2147483639 0 (repeat (Move Read 0) 20) = Some true.
Proof. vm_compute. repeat split. Qed.

Definition copy_edit pc replacement :=
  let f := copy_loop 16 0 1 slide in
  option_map (fun out => check_explanation (module_symbols [IFunc f]) f
    (Explained (at_line (listing out) pc replacement) (proposed out)))
    (emit_explained certify_copy_loop [IFunc f] f).

Example loop_displacements :
  copy_edit 41 (address_line HRbx 8) = Some true /\
  copy_edit 41 (address_line HRbx 9) = Some false /\
  copy_edit 41 (address_line HRbx (-1)) = Some false.
Proof. vm_compute. repeat split. Qed.

Example loop_counter :
  copy_edit 52 (ins "mov" "q" [reg "r10";reg "r12"]) = Some true /\
  copy_edit 52 (ins "mov" "q" [reg "r10";reg "rbx"]) = Some false.
Proof. vm_compute. repeat split. Qed.


Example loop_checks :
  copy_result 15 0 1 slide = Some false /\
  copy_result 2147483648 0 1 slide = None /\
  copy_edit 31 (ins "sub" "q" [imm 16;reg "rdx"]) = Some true /\
  copy_edit 31 (ins "sub" "q" [imm 15;reg "rdx"]) = Some false /\
  copy_edit 61 (ins0 "jmp" [sym copy_loop_target]) = Some true /\
  copy_edit 61 (ins0 "jmp" [sym copy_entry]) = Some false.
Proof. vm_compute. repeat split. Qed.

(** Changing the decrement can change how often the
    loop executes. Each possible trip is still safe,
    so the checker accepts both versions. *)
Example safety_does_not_count :
  copy_edit 49 (ins "lea" "q" [mem (-1) "r12";reg "r10"]) = Some true /\
  copy_edit 49 (ins "lea" "q" [mem (-2) "r12";reg "r10"]) = Some true.
Proof. vm_compute. split; reflexivity. Qed.
