(** The first instruction after a guard can use the
    permission that the guard establishes. We combine
    this fact with the emitter's choice of a store
    instruction or a move followed by a store. Both
    forms return the new permission to their caller. *)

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
  Amd64EmitHalf Amd64Patch Amd64PatchBody Amd64ByteFamily Amd64EmitLiteral Amd64PatchStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition guarded_store_lines cx side n al sz x :=
  guard_lines cx side n Write al ++ field_store sz x.

Definition guarded_store_rows k root start cx side n al sz x :=
  guard_rows k root cx side n Write al ++
    write_rows k (grant k (Span root start n Write al)) sz x.

Lemma guarded_store_placed a code cx table pc k root src d side n al sz x :
  supported_check n al ->
  (width_bytes (field_width sz) <= n)%Z ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some (Origin src d) ->
  known_reg (words k) RDX = None ->
  justifies k root (Origin src d) (GuardTest side n Write al) = true ->
  placed code pc (guard_lines cx side n Write al) ->
  checked_edge weaker table k (label_pc code (check_fail_label cx (mkKind n true al))) = true ->
  segment a code cx table pc k (guarded_store_lines cx side n al sz x)
    (guarded_store_rows k root (Origin src d) cx side n al sz x)
    (Some (grant k (Span root (Origin src d) n Write al))).
Proof.
  intros Supported Size Supplied Base Address Scratch Prior Here Handler.
  destruct (guarded_segment a code cx table pc k root _ side n Write al
    Supported Supplied Base Address Scratch Prior Here Handler) as [Guard Learn].
  unfold guarded_store_lines, guarded_store_rows.
  eapply segment_join; [exact Guard|].
  apply write_after; [exact Learn|exact Scratch|].
  eapply (span_interval _ root src d n al d _ Write); [exact Address|now left| |reflexivity].
  split; [lia|]. split; [lia|]. now destruct sz.
Qed.


Lemma guard_rows_size k root cx side n r al :
  List.length (guard_rows k root cx side n r al) =
    List.length (guard_lines cx side n r al).
Proof.
  destruct side as [b|].
  - apply repeat_length.
  - change (guard_lines cx None n r al) with (access_check cx (mkKind n (rights_write r) al)).
    cbn [guard_rows]. unfold full_rows, access_check.
    rewrite !length_app, !repeat_length. reflexivity.
Qed.

Lemma write_rows_size pre k sz x :
  List.length (write_rows pre k sz x) = List.length (field_store sz x).
Proof.
  destruct sz; try reflexivity.
  cbn [write_rows field_store]. now destruct (choose_store x).
Qed.

Lemma guarded_store_size k root start cx side n al sz x :
  List.length (guarded_store_rows k root start cx side n al sz x) =
    List.length (guarded_store_lines cx side n al sz x).
Proof.
  unfold guarded_store_rows, guarded_store_lines.
  now rewrite !length_app, write_rows_size, guard_rows_size.
Qed.


(** The proof of a segment receives the position of its
    own instructions. This lets a caller append a guard
    and a store anywhere in a longer certified sequence. *)
Theorem guarded_store a code cx table pc k root src d side n al sz x :
  supported_check n al ->
  (width_bytes (field_width sz) <= n)%Z ->
  supplied a root = true ->
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_reg (words k) RAX = Some (Origin src d) ->
  known_reg (words k) RDX = None ->
  justifies k root (Origin src d) (GuardTest side n Write al) = true ->
  checked_edge weaker table k (label_pc code (check_fail_label cx (mkKind n true al))) = true ->
  segment a code cx table pc k (guarded_store_lines cx side n al sz x)
    (guarded_store_rows k root (Origin src d) cx side n al sz x)
    (Some (grant k (Span root (Origin src d) n Write al))).
Proof.
  intros Supported Size Supplied Base Address Scratch Prior Handler.
  split; [apply guarded_store_size|].
  intro Here. pose proof Here as Part. unfold guarded_store_lines in Part.
  apply placed_append in Part as [Guard _].
  exact (proj2 (guarded_store_placed _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Supported Size Supplied Base Address Scratch Prior Guard Handler) Here).
Qed.
