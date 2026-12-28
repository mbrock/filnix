(** The emitted function has a single failure
    handler for the buffer check. The poll on the
    backedge means the function links its frame at
    entry. Both the return and the exception path
    undo the link. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64EmitReuse Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64EmitListing
  Amd64CopyLoop Amd64CopyValid Amd64CopyFuse Amd64CopyLive Amd64CopyPlan
  Amd64CopyBlocks Amd64CopyRegisters Amd64CopyAllocate Amd64CopyBody
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_entry := "pizlonatedFIP2528_copy_loop".
Definition copy_bounds := CallBounds 88 [RCX].
Definition copy_interface := Interface copy_bounds copy_entry copy_cx.

Lemma copy_contract sy n s d ms :
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  function_interface sy (copy_loop n s d ms) = Some copy_interface.
Proof.
  intros Valid Size. unfold function_interface, selected_emitter.
  rewrite (copy_lower sy _ _ _ _ Valid Size), copy_no_jump, copy_context. reflexivity.
Qed.

Lemma copy_kinds n ms : access_check_kinds (copy_pblocks n ms) = [patch_kind n].
Proof.
  unfold access_check_kinds.
  cbn [copy_pblocks copy_plan_body copy_fused move_fused app map fold_left pb_insts].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma copy_dispatch n ms : has_dispatch (copy_pblocks n ms) = false.
Proof.
  unfold has_dispatch.
  cbn [copy_pblocks copy_plan_body copy_fused move_fused app map existsb pb_insts].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Definition copy_header :=
  symbol_lines (copy_plan 8 []) copy_cx ++ rentry_lines (copy_rc copy_empty) (copy_plan 8 []).

Definition copy_exception :=
  label (special_label copy_cx "exc") :: rexc_exit_lines (copy_rc copy_empty) Registers.

Definition copy_handler n := rcheck_fail_block (copy_rc copy_empty) (patch_kind n).

Definition copy_info n :=
  [Dir (DSize (LSym copy_entry))] ++
    function_object_lines copy_cx (copy_plan 8 []) copy_entry ++
    origins copy_cx (copy_plan 8 []) [patch_kind n].

Definition copy_listing n ms :=
  copy_header ++ copy_body n ms ++ copy_exception ++ copy_handler n ++ copy_info n.

Lemma copy_head sy n s d ms :
  allocated_head (copy_loop n s d ms) (copy_plan n (moves s d ms)) (copy_rc sy) = copy_header.
Proof.
  unfold allocated_head, entry_plan. rewrite copy_sharing. vm_compute. reflexivity.
Qed.



Lemma copy_exception_lines sy :
  rexc_exit_lines (copy_rc sy) Registers = rexc_exit_lines (copy_rc copy_empty) Registers.
Proof. vm_compute. reflexivity. Qed.

Lemma copy_metadata n ms :
  function_object_lines copy_cx (copy_plan n ms) copy_entry ++
    origins copy_cx (copy_plan n ms) [patch_kind n] =
  function_object_lines copy_cx (copy_plan 8 []) copy_entry ++
    origins copy_cx (copy_plan 8 []) [patch_kind n].
Proof. reflexivity. Qed.

Lemma copy_name : impl_symbol 2528 (cx_name copy_cx) = copy_entry.
Proof. vm_compute. reflexivity. Qed.

Lemma copy_tail sy n s d ms :
  allocated_tail (copy_loop n s d ms) (copy_plan n (moves s d ms)) (copy_rc sy) =
    copy_exception ++ copy_handler n ++ copy_info n.
Proof.
  rewrite (checked_tail (copy_loop n s d ms) (copy_plan n (moves s d ms)) (copy_rc sy) _ _
    (copy_sharing n s d ms _) eq_refl (copy_kinds n _) (copy_dispatch n _) eq_refl copy_name).
  cbn [flat_map copy_rc rc_cx]. rewrite app_nil_r.
  unfold copy_exception, copy_handler, copy_info.
  rewrite copy_exception_lines, copy_metadata. unfold copy_rc.
  now rewrite (failure_symbols _ _ _ _ true sy copy_empty).
Qed.

Theorem copy_emitted sy n s d ms :
  function_code_allocated sy (copy_loop n s d ms) (copy_plan n (moves s d ms)) =
    Some (copy_listing n (moves s d ms)).
Proof.
  rewrite allocation_listing, copy_context. cbn [option_map].
  unfold allocated_listing. rewrite copy_head, copy_selected, emit_copy_body, copy_tail.
  reflexivity.
Qed.

Theorem copy_compiled sy n s d ms :
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  item_code_allocated sy (IFunc (copy_loop n s d ms)) =
    Some (copy_listing n (moves s d ms)).
Proof.
  intros Valid Size. unfold item_code_allocated.
  rewrite (copy_lower sy _ _ _ _ Valid Size), copy_no_jump. apply copy_emitted.
Qed.
