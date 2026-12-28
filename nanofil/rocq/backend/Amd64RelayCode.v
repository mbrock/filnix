(** We prove the complete emitted listing of a
    relay. The read and write have different
    failure labels. The frame and both handlers
    belong to the same listing as the poll and
    the stores. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64EmitReuse Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64EmitListing
  Amd64CopyLoop Amd64CopyValid Amd64CopyFuse Amd64CopyLive Amd64CopyPlan
  Amd64CopyBlocks Amd64CopyRegisters Amd64CopyAllocate Amd64CopyBody Amd64CopyCode Amd64AllocatedChoice RegsProof Amd64EmitRegisters
  Amd64Overlay Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayTouches Amd64RelayPlan Amd64RelayReads
  Amd64RelayBlocks Amd64RelayWeights Amd64RelayRegisters Amd64RelayAllocate Amd64RelayLayout
  Amd64Access Amd64Guarded Amd64TwinLayout Amd64TwinBody Amd64RelayIndex Amd64RelayBody
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma relay_no_setjmp d ws : setjmp_func (relay_program d ws) = false.
Proof.
  apply (stage_no_jump d (relay_proof d) ws).
  unfold relay_proof. now destruct (d =? 0).
Qed.

Lemma relay_from_plan inline d side ws :
  from_plan (relay_plan d side ws) (relay_cx inline) = relay_interface inline.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Theorem relay_contract sy d ws :
  relay_shape d ws ->
  function_interface sy (relay_program d ws) = Some (relay_interface (relay_inline d ws)).
Proof.
  intro Shape. unfold function_interface, selected_emitter.
  rewrite relay_lower, relay_no_setjmp, (relay_context sy d ws Shape).
  exact (f_equal (@Some interface) (relay_from_plan _ _ _ _)).
Qed.

Definition read_kind := mkKind 8 false 1.
Definition relay_kinds := [read_kind;patch_kind 8].

Lemma both_kinds d side ws : access_check_kinds (relay_pblocks d side ws) = relay_kinds.
Proof.
  unfold access_check_kinds. destruct side.
  all: cbn [relay_pblocks relay_pinsts relay_fused app map fold_left pb_insts];
    induction ws; [reflexivity|exact IHws].
Qed.

Lemma relay_dispatch d side ws : has_dispatch (relay_pblocks d side ws) = false.
Proof.
  unfold has_dispatch.
  cbn [relay_pblocks relay_pinsts relay_fused app map existsb pb_insts].
  induction ws; [reflexivity|exact IHws].
Qed.

Definition relay_header inline :=
  symbol_lines relay_base (relay_cx inline) ++ rentry_lines (relay_rc copy_empty inline) relay_base.

Definition relay_exception inline :=
  label (special_label (relay_cx inline) "exc") ::
    rexc_exit_lines (relay_rc copy_empty inline) Registers.

Definition relay_handler inline := rcheck_fail_block (relay_rc copy_empty inline).

Definition relay_info inline :=
  [Dir (DSize (LSym copy_entry))] ++
    function_object_lines (relay_cx inline) relay_base copy_entry ++
    origins (relay_cx inline) relay_base relay_kinds.

Definition relay_listing inline d side ws :=
  relay_header inline ++ relay_body_lines inline d side ws ++ relay_exception inline ++
  relay_handler inline read_kind ++ relay_handler inline (patch_kind 8) ++ relay_info inline.


Lemma relay_head sy inline d side ws :
  allocated_head (relay_program d ws) (relay_plan d side ws) (relay_rc sy inline) =
    relay_header inline.
Proof.
  unfold allocated_head, entry_plan, share_param_lowers. rewrite relay_shared.
  destruct inline; vm_compute; reflexivity.
Qed.

Lemma relay_name inline : impl_symbol 2528 (cx_name (relay_cx inline)) = copy_entry.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_tail sy inline d side ws :
  allocated_tail (relay_program d ws) (relay_plan d side ws) (relay_rc sy inline) =
    relay_exception inline ++ relay_handler inline read_kind ++
      relay_handler inline (patch_kind 8) ++ relay_info inline.
Proof.
  unfold allocated_tail.
  cbn [relay_plan pl_blocks]. rewrite both_kinds.
  unfold not_function_block. rewrite relay_dispatch.
  unfold entry_plan, share_param_lowers. rewrite relay_shared.
  change (unreachable_message _ _) with (@nil line).
  rewrite app_nil_r. cbn [relay_plan pl_return pl_sig relay_rc rc_cx flat_map relay_kinds].
  rewrite relay_name, app_nil_r. change (runreachable_block _ _) with (@nil line).
  destruct inline; vm_compute; reflexivity.
Qed.

Theorem relay_emitted sy d ws :
  relay_shape d ws ->
  let side := relay_side d in let inline := relay_inline d ws in
  function_code_allocated sy (relay_program d ws) (relay_plan d side ws) =
    Some (relay_listing inline d side ws).
Proof.
  intro Shape. cbn zeta. rewrite (listing_from_context _ _ _ _ (relay_context sy d ws Shape)).
  unfold allocated_listing. rewrite relay_head, relay_tail, relay_selected, emit_relay_body by exact Shape.
  reflexivity.
Qed.

Theorem relay_compiled sy d ws :
  relay_shape d ws ->
  item_code_allocated sy (IFunc (relay_program d ws)) =
    Some (relay_listing (relay_inline d ws) d (relay_side d) ws).
Proof.
  intro Shape. unfold item_code_allocated.
  rewrite relay_lower, relay_no_setjmp. exact (relay_emitted sy d ws Shape).
Qed.
