(** We compute the listing that the allocated compiler
    emits. The extra pointer moves the saved lower bound
    to a different slot in the [[frame]]. Its addition becomes one
    instruction, a move at zero offset and a calculation
    of the effective address otherwise. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitListing Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition over_base :=
  entry_plan (over_function 0 0 []) (over_plan 0 0 []).
Definition over_built := build_rctx over_base (rev' over_rev) over_cm move_homes.
Definition over_cx := rc_cx over_built.
Definition over_rc sy framed :=
  mkRCtx over_cx (rc_reg over_built) (rc_class over_built) (rc_saves over_built) framed sy.

Lemma build_over x d fs :
  build_rctx (entry_plan (over_function x d fs) (over_plan x d fs))
    (rev' over_rev) over_cm move_homes = over_built.
Proof. unfold entry_plan, share_param_lowers. rewrite over_shared. reflexivity. Qed.

Definition over_setup :=
  [ins "mov" "q" [reg "r10"; reg "rax"]; ins "mov" "q" [mem (-32) "rbp"; reg "rcx"]].

Definition calculate d :=
  if d =? 0 then ins "mov" "q" [reg "r10"; reg "r11"]
  else ins "lea" "q" [mem d "r10"; reg "r11"].

Lemma emit_calculation sy framed b d :
  0 <= d < 8 ->
  reinst_lines (over_rc sy framed) b (EPlain 1 (PInst (FPlain (flight d)))) =
  [calculate d].
Proof. intro Range. each_byte d Range. all: reflexivity. Qed.

Lemma emit_overlay_first sy framed b x :
  reinst_lines (over_rc sy framed) b (EPlain 0 (PInst (patch_check 8 x))) =
  over_setup ++ access_check patch_cx (patch_kind 8) ++ store_lines (choose_store x).
Proof.
  change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store (over_rc sy framed) LongField). reflexivity.
Qed.

Lemma emit_overlay_fields sy framed b i fs :
  flat_map (reinst_lines (over_rc sy framed) b) (field_insts i fs) = flat_map field_lines fs.
Proof.
  revert i. induction fs as [|f fs IH]; intro i; [reflexivity|].
  cbn [field_insts flat_map]. rewrite IH.
  unfold field_lines at 2. rewrite <- (literal_store (over_rc sy framed)). reflexivity.
Qed.

Definition over_return sy framed :=
  rejump_lines (over_rc sy framed) (TAtom "entry") None (EJumpPlain (PReturnVoid Registers)).

Definition over_body sy framed x d fs :=
  label (block_label over_cx (TAtom "entry"))
  :: over_setup ++ access_check patch_cx (patch_kind 8) ++ store_lines (choose_store x) ++
     calculate d :: flat_map field_lines fs ++ over_return sy framed.

Lemma emit_over_body sy framed x d fs :
  0 <= d < 8 ->
  reblocks_lines_acc (over_rc sy framed) (over_eblocks x d fs) [] =
    over_body sy framed x d fs.
Proof.
  intro Range. unfold over_eblocks. rewrite emitted_cons.
  change (reblocks_lines_acc (over_rc sy framed) [] []) with (@nil line).
  rewrite app_nil_r. unfold emitted_block.
  cbn [eb_label eb_insts eb_jump]. rewrite Amd64Survives.instruction_lines.
  cbn [rev app over_instructions flat_map].
  rewrite emit_overlay_first, (emit_calculation _ _ _ _ Range), emit_overlay_fields.
  unfold over_body. rewrite <- !app_assoc. reflexivity.
Qed.


Lemma over_no_calls sy framed x d fs :
  lines_reach_safepoint (over_body sy framed x d fs) = false.
Proof.
  pose proof (no_field_calls fs) as Fields.
  unfold over_body, lines_reach_safepoint in *.
  cbn [existsb]. rewrite !existsb_app. cbn [existsb]. rewrite !existsb_app, Fields.
  unfold calculate. destruct (d =? 0), (choose_store x), framed; reflexivity.
Qed.

Lemma over_context sy x d f fs :
  0 <= d < 8 ->
  allocated_context sy (over_function x d (f :: fs)) (over_plan x d (f :: fs)) =
    Some (over_rc sy false).
Proof.
  intro Range. unfold allocated_context.
  rewrite over_numbers, over_params, over_selected, over_numbered.
  change (nm_find va_snapshot over_tm) with (@None nat).
  change (names_to_tids over_tm (map snd patch_params)) with [O].
  cbn [List.length]. rewrite over_allocate, build_over.
  fold over_cx (over_rc sy true).
  rewrite emit_over_body by exact Range. rewrite over_no_calls. reflexivity.
Qed.


(** ## The whole function

    The fast entry still receives its pointer in RDX
    and RCX. The changed frame also moves the saved
    runtime link on the failure path. We compute both
    paths and the data that follows the function. *)

Definition over_interface := Interface patch_bounds_abi patch_entry over_cx.

Lemma over_no_setjmp x d fs : setjmp_func (over_function x d fs) = false.
Proof.
  unfold setjmp_func. cbn [over_function over_insts fn_blocks b_insts flight app existsb orb].
  induction fs; [reflexivity|assumption].
Qed.

Lemma over_contract sy x d w y fs :
  valid (over_module x d (Field w d y :: fs)) = Some true ->
  function_interface sy (over_function x d (Field w d y :: fs)) = Some over_interface.
Proof.
  intro Valid. unfold function_interface, selected_emitter.
  rewrite (over_lower sy _ _ _ Valid), over_no_setjmp,
    (over_context sy _ _ _ _ (over_offset _ _ _ _ _ Valid)). reflexivity.
Qed.

Lemma over_kinds x d fs :
  access_check_kinds (over_pblocks x d fs) = [patch_kind 8].
Proof.
  unfold access_check_kinds.
  cbn [over_pblocks over_pinsts over_fused map fold_left pb_insts flight].
  induction fs; [reflexivity|assumption].
Qed.

Lemma over_dispatch x d fs : has_dispatch (over_pblocks x d fs) = false.
Proof.
  unfold has_dispatch.
  cbn [over_pblocks over_pinsts over_fused map existsb pb_insts flight].
  induction fs; [reflexivity|assumption].
Qed.

Definition over_header :=
  symbol_lines over_base over_cx ++
  rentry_lines (over_rc (mkSymbols nm_empty nm_empty nm_empty) false) over_base ++
  [label (block_label over_cx (TAtom "entry"))] ++ over_setup.

Definition over_handler :=
  rcheck_fail_block (over_rc (mkSymbols nm_empty nm_empty nm_empty) false) (patch_kind 8).

Definition over_data :=
  [Dir (DSize (LSym patch_entry))] ++
    function_object_lines over_cx over_base patch_entry ++
    origins over_cx over_base [patch_kind 8].

Definition over_listing form d fs :=
  over_header ++ access_check patch_cx (patch_kind 8) ++
  store_lines form ++ calculate d :: flat_map field_lines fs ++
  patch_exit ++ patch_exception ++ over_handler ++ over_data.

Lemma over_header_lines sy x d fs :
  allocated_head (over_function x d fs) (over_plan x d fs) (over_rc sy false) ++
  [label (block_label over_cx (TAtom "entry"))] ++ over_setup = over_header.
Proof.
  unfold allocated_head, entry_plan, share_param_lowers. rewrite over_shared.
  unfold over_header. rewrite <- !app_assoc.
  change (has_private_entry _) with false. cbn beta iota.
  reflexivity.
Qed.

Lemma over_end_lines sy x d fs :
  allocated_tail (over_function x d fs) (over_plan x d fs) (over_rc sy false) =
    patch_exception ++ over_handler ++ over_data.
Proof.
  unfold allocated_tail.
  cbn [over_plan pl_blocks]. rewrite over_kinds.
  unfold not_function_block. rewrite over_dispatch.
  unfold entry_plan, share_param_lowers. rewrite over_shared.
  change (unreachable_message _ _) with (@nil line).
  rewrite app_nil_r. cbn [over_plan pl_return pl_sig over_rc rc_cx flat_map].
  change (impl_symbol 1065 (cx_name over_cx)) with patch_entry.
  rewrite app_nil_r. change (runreachable_block _ _) with (@nil line).
  rewrite app_assoc. change ([label (special_label over_cx "exc")] ++
    rexc_exit_lines (over_rc sy false) Registers) with patch_exception.
  reflexivity.
Qed.

Theorem over_emitted sy x d f fs :
  0 <= d < 8 ->
  function_code_allocated sy (over_function x d (f :: fs)) (over_plan x d (f :: fs)) =
  Some (over_listing (choose_store x) d (f :: fs)).
Proof.
  intro Range. rewrite (listing_from_context _ _ _ _ (over_context sy _ _ _ _ Range)).
  unfold allocated_listing. rewrite over_end_lines, over_selected, emit_over_body by exact Range.
  unfold over_listing, over_body. rewrite <- (over_header_lines sy x d (f :: fs)).
  rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc.
  cbn [app]. now rewrite <- !app_assoc.
Qed.

Theorem over_compiled sy x d w y fs :
  valid (over_module x d (Field w d y :: fs)) = Some true ->
  item_code_allocated sy (IFunc (over_function x d (Field w d y :: fs))) =
  Some (over_listing (choose_store x) d (Field w d y :: fs)).
Proof.
  intro Valid. unfold item_code_allocated.
  rewrite (over_lower sy _ _ _ Valid), over_no_setjmp.
  apply over_emitted. exact (over_offset _ _ _ _ _ Valid).
Qed.
