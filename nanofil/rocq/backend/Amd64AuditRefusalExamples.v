(** We inspect the range and the permission the checker
    needed at a rejected transfer. A missing comparison
    can leave only the original null test. A shift by one
    byte can move a load beyond the last byte covered by
    a valid claim. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine
  Amd64CompiledExamples Amd64HalfReachExamples Amd64ProcedureExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR Amd64NativeLoopEntry
  Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64NativeReuseExample
  Amd64AuditState Amd64AuditClaims Amd64AuditExamples Amd64AuditExplainExamples
  Amd64AuditRefusal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition count_refusal code := audit_refusal 2 one_root code repeat_entry count_context.

Definition byte_refusal d := audit_refusal 2 one_root (displaced_byte d) byte_entry byte_context.

(** ## The loop store

    With a weakened flag mask the checker still knows
    that the root is nonzero. The missing write permission
    prevents the store. A different edit targets the return
    address at the entry stack pointer. *)

Example count_reasons :
  count_refusal weakened_mask =
    Some (37,NoCoveringSpan (Origin RDX 0) 8 Write 1 [Nonzero RCX]) /\
  count_refusal changed_store = Some (37,OutsideFrame (Origin RSP 0) 8 Write 72) /\
  count_refusal shifted_root = Some (30,UnprovedHeader (Origin RDX (-16)) 8 Read false).
Proof. vm_compute. repeat split. Qed.

(** ## The permitted bytes

    The earlier store covers eight bytes beginning at
    the input pointer in [%rdx]. Offset seven falls in
    that range. The offsets directly outside it fail at
    the same load instruction. *)

Example byte_reasons :
  let known := [Span RCX (Origin RDX 0) 8 Write 1;Nonzero RCX] in
  byte_refusal 7 = None /\
  byte_refusal 8 = Some (31,NoCoveringSpan (Origin RDX 8) 1 Read 1 known) /\
  byte_refusal (-1) = Some (31,NoCoveringSpan (Origin RDX (-1)) 1 Read 1 known).
Proof. vm_compute. repeat split. Qed.

(** Without the lower comparison the checker still has
    the span of the first read. That span begins eight
    bytes above the address of the second read. *)
Example lower_reason :
  let changed := at_line read_back_code 29 (ins "mov" "q" [reg "rax";reg "rax"]) in
  audit_refusal 2 one_root changed read_back_entry (rc_cx read_context) =
    Some (32,NoCoveringSpan (Origin RDX 0) 8 Read 1
      [Span RCX (Origin RDX 8) 8 Read 1;Nonzero RCX]).
Proof. vm_compute. reflexivity. Qed.
