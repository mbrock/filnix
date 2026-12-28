(** We connect a full or [[half_check|half check]]
    to a load or store through a register. The
    instruction immediately after the guard can
    use the permission that the guard establishes
    on its successful path. The permission also
    survives into the next part of the proof. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitHalf Amd64Patch Amd64PatchBody Amd64ByteFamily Amd64EmitLiteral Amd64PatchStore
  Amd64EmitGuardStore Amd64EmitWordStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition guarded_data_rows k root cx side n r al :=
  guard_rows k root cx side n r al ++ [Some k].

Definition guarded_data_result k root start n r al need home :=
  propagate (data_op need home) None (grant k (Span root start n r al)).

Lemma segment_when_placed a code cx table pc k lines rows out :
  List.length rows = List.length lines ->
  (placed code pc lines -> segment a code cx table pc k lines rows out) ->
  segment a code cx table pc k lines rows out.
Proof.
  intros Size Full. split; [exact Size|]. intro Here. exact (proj2 (Full Here) Here).
Qed.

Theorem guarded_data a code cx table pc k root src d side n r al need home :
  supported_check n al -> (8 <= n)%Z -> rights_allow r need = true ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some (Origin src d) ->
  known_reg (words k) RDX = None ->
  justifies k root (Origin src d) (GuardTest side n r al) = true ->
  checked_edge weaker table k
    (label_pc code (check_fail_label cx (mkKind n (rights_write r) al))) = true ->
  segment a code cx table pc k
    (guard_lines cx side n r al ++ [data_line need home])
    (guarded_data_rows k root cx side n r al)
    (Some (guarded_data_result k root (Origin src d) n r al need home)).
Proof.
  intros Ready Wide Rights Supplied Lower Address Scratch Prior Handler.
  unfold guarded_data_rows. apply segment_when_placed.
  - now rewrite !length_app, guard_rows_size.
  - intro Here. apply placed_append in Here as [Guard _].
    destruct (guarded_segment a code cx table pc k root _ side n r al
      Ready Supplied Lower Address Scratch Prior Guard Handler) as [First Learn].
    eapply segment_join; [exact First|].
    apply segment_next. unfold guarded_data_result.
    apply learned_data; [exact Learn|].
    eapply (span_interval _ root src d n al d 8 r); [exact Address|now left|lia|exact Rights].
Qed.
