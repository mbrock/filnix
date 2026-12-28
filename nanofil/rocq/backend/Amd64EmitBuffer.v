(** Functions that modify a single buffer can share the
    same calling convention, prologue and failure handler.
    We give the checker a segment for the guard and the
    instructions that use the buffer. This proof connects
    that segment to both exits of the function. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64PatchPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition buffer_guard n := access_check patch_cx (patch_kind n).
Definition buffer_checks n := full_rows patch_ready RCX patch_cx (patch_kind n).

Definition buffer_code n body :=
  patch_header ++ buffer_guard n ++ body ++
    patch_exit ++ patch_exception ++ patch_handler n ++ patch_info n.

Definition buffer_main n body :=
  patch_prologue ++ (buffer_guard n ++ body) ++ patch_exit.

Definition buffer_main_rows n rows :=
  entry_rows ++ (buffer_checks n ++ rows) ++ return_rows.

Definition buffer_table n rows :=
  pair_rows patch_prefix (buffer_main_rows n rows) (patch_gap n) (report_rows n) (patch_tail n).

Lemma buffer_pieces n body :
  buffer_code n body =
    patch_prefix ++ buffer_main n body ++ patch_gap n ++ report_lines n ++ patch_tail n.
Proof.
  unfold buffer_code, buffer_main, patch_prefix, patch_prologue, patch_gap, patch_tail.
  rewrite patch_handler_parts. rewrite <- !app_assoc. cbn [app].
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma buffer_failure n body :
  skips_label (patch_failure n) body = true ->
  label_pc (buffer_code n body) (patch_failure n) =
    Some (List.length patch_prefix + List.length (buffer_main n body) +
          List.length (patch_gap n)).
Proof.
  intro Skip. set (before := patch_prefix ++ buffer_main n body ++ patch_exception).
  assert (Fresh : skips_label (patch_failure n) before = true).
  { unfold before, buffer_main. rewrite !skips_app, Skip. reflexivity. }
  pose proof (first_label _ _ (report_lines n ++ patch_tail n) Fresh) as Label.
  rewrite buffer_pieces. unfold before in Label. unfold patch_gap.
  rewrite <- !app_assoc in Label. rewrite <- !app_assoc. cbn [app].
  rewrite Label, !length_app. cbn [List.length]. f_equal. lia.
Qed.

Definition buffer_pc := List.length patch_prefix + List.length patch_prologue.

Lemma buffer_position n body :
  placed (buffer_code n body) buffer_pc (buffer_guard n).
Proof.
  unfold buffer_code. change buffer_pc with (List.length patch_header). apply placed_slice.
Qed.

(** ## Connecting the paths

    Each failure edge must reach the handler with the
    facts that held before the guard. On success the body
    needs to preserve just enough of the frame to return.
    The two paths can have different lengths. *)

Definition buffer_segment n body rows :=
  forall table,
    let code := buffer_code n body in
    placed code buffer_pc (buffer_guard n) ->
    checked_edge weaker table patch_ready (label_pc code (patch_failure n)) = true ->
    segment patch_bounds_abi code patch_cx table buffer_pc patch_ready
      (buffer_guard n ++ body) (buffer_checks n ++ rows) (Some patch_done).

Theorem buffer_checked n body rows :
  skips_label (patch_failure n) body = true ->
  List.length rows = List.length body ->
  buffer_segment n body rows ->
  abi_table patch_bounds_abi (buffer_code n body) patch_entry patch_cx
    (buffer_table n rows) = true.
Proof.
  intros Fresh Equal Body.
  assert (Entry : label_pc (buffer_code n body) patch_entry = Some (List.length patch_prefix))
    by reflexivity.
  assert (Length : List.length (buffer_main_rows n rows) =
                   List.length (buffer_main n body)).
  { unfold buffer_main_rows, buffer_main. now rewrite !length_app, Equal. }
  apply (pair_checked _ _ _ _ _ _ _ _ _ _ _ _ patch_ready
    (buffer_pieces n body) Entry (buffer_failure n body Fresh) Length).
  - apply report_patch.
  - intro Handler. unfold buffer_main, buffer_main_rows.
    eapply segment_join; [apply enter_patch|].
    eapply segment_join; [|apply leave_patch].
    exact (Body _ (buffer_position n body) Handler).
Qed.
