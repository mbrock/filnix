(** The emitted function has two guards and a common
    failure handler. Neither path through the body calls
    a helper, so the emitter omits the frame link on the
    normal path. Each guard can still report a failure
    with the address and lower word that it tested. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  Amd64TwinLayout Amd64EmitReuse Amd64TwinBody Amd64EmitListing
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition twin_return sy framed form :=
  rejump_lines (twin_rc sy framed form) (TAtom "entry") None (EJumpPlain (PReturnVoid Registers)).

Definition twin_label := label (block_label over_cx (TAtom "entry")).

Definition twin_body sy framed form x d y side ws :=
  twin_label :: twin_payload form x d y side ws ++ twin_return sy framed form.

Lemma twin_block_label form : label (block_label (twin_cx form) (TAtom "entry")) = twin_label.
Proof. now destruct form as [| |[]]. Qed.

Lemma emit_twin_body sy framed x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  let form := addresses side ws in
  reblocks_lines_acc (twin_rc sy framed form) (twin_eblocks x d y side ws) [] =
    twin_body sy framed form x d y side ws.
Proof.
  intros Fits Nonzero form. unfold twin_eblocks. rewrite emitted_cons.
  change (reblocks_lines_acc _ [] []) with (@nil line).
  rewrite app_nil_r. unfold emitted_block.
  cbn [eb_label eb_insts eb_jump]. rewrite Amd64Survives.instruction_lines.
  unfold form. rewrite (emitted_payload _ _ _ _ _ _ _ _ Fits Nonzero).
  unfold twin_body. cbn [app rev]. fold form.
  cbn [twin_rc rc_cx]. rewrite twin_block_label. reflexivity.
Qed.

Lemma no_tail_calls form ws :
  lines_reach_safepoint (flat_map (twin_lines form) ws) = false.
Proof.
  unfold lines_reach_safepoint. induction ws as [|[to v] ws IH]; [reflexivity|].
  cbn [flat_map]. rewrite existsb_app, IH, orb_false_r.
  unfold twin_lines. cbn [snd]. now destruct (choose_store v).
Qed.


Lemma twin_no_calls sy framed form x d y side ws :
  lines_reach_safepoint (twin_body sy framed form x d y side ws) = false.
Proof.
  pose proof (no_tail_calls form ws) as Tail.
  assert (Exit : lines_reach_safepoint (twin_return sy framed form) = false)
    by now destruct form as [| |[]], framed.
  unfold twin_body,twin_payload,lines_reach_safepoint in *.
  cbn [existsb]. rewrite !existsb_app, Exit, Tail.
  assert (Guard : lines_reach_safepoint (guard_lines patch_cx side 8 Write 1) = false)
    by now destruct side as [[]|].
  unfold lines_reach_safepoint in Guard. rewrite Guard.
  destruct (choose_store x), (choose_store y), form; reflexivity.
Qed.

Lemma twin_context sy x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  allocated_context sy (twin_function x d y side ws) (twin_plan x d y side ws) =
    Some (twin_rc sy false (addresses side ws)).
Proof.
  intros Fits Nonzero. unfold allocated_context.
  rewrite twin_numbers, twin_params, twin_selected, twin_numbered.
  change (nm_find va_snapshot twin_tm) with (@None nat).
  change (names_to_tids twin_tm (map snd patch_params)) with [O].
  cbn [List.length]. rewrite twin_allocate, build_twin.
  fold (twin_cx (addresses side ws)) (twin_rc sy true (addresses side ws)).
  rewrite (emit_twin_body _ _ _ _ _ _ _ Fits Nonzero), twin_no_calls. reflexivity.
Qed.


Lemma twin_no_setjmp x d y side ws : setjmp_func (twin_function x d y side ws) = false.
Proof.
  unfold setjmp_func. destruct side.
  all: cbn [twin_function twin_insts fn_blocks b_insts existsb orb app flight second_check];
    induction ws; [reflexivity|exact IHws].
Qed.

Lemma twin_contract sy x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  function_interface sy (twin_function x d y side ws) =
    Some (twin_interface (addresses side ws)).
Proof.
  intros Fits Nonzero. unfold function_interface, selected_emitter.
  rewrite twin_lower, twin_no_setjmp, (twin_context _ _ _ _ _ _ Fits Nonzero).
  exact (f_equal (@Some interface) (twin_from_plan x d y side ws _)).
Qed.

(** ## The common failure handler

    The checks have the same size, rights and alignment.
    The emitter therefore needs only one handler, even
    when one guard tests both bounds and the other tests
    a single bound. *)

Lemma twin_kinds x d y side ws :
  access_check_kinds (twin_pblocks x d y side ws) = [patch_kind 8].
Proof.
  unfold access_check_kinds. destruct side.
  all: cbn [twin_pblocks twin_pinsts twin_fused map fold_left pb_insts flight
            twin_guard aligned_check]; induction ws; [reflexivity|assumption].
Qed.

Lemma twin_dispatch x d y side ws : has_dispatch (twin_pblocks x d y side ws) = false.
Proof.
  unfold has_dispatch.
  cbn [twin_pblocks twin_pinsts twin_fused map existsb pb_insts flight twin_guard].
  induction ws; [reflexivity|assumption].
Qed.

Definition empty_symbols := mkSymbols nm_empty nm_empty nm_empty.

Definition twin_head form :=
  symbol_lines twin_base (twin_cx form) ++
  rentry_lines (twin_rc empty_symbols false form) twin_base.

Definition twin_handler form :=
  rcheck_fail_block (twin_rc empty_symbols false form) (patch_kind 8).

Definition twin_data form :=
  [Dir (DSize (LSym patch_entry))] ++
    function_object_lines (twin_cx form) twin_base patch_entry ++
    origins (twin_cx form) twin_base [patch_kind 8].

Definition twin_listing form x d y side ws :=
  twin_head form ++ [twin_label] ++ twin_payload form x d y side ws ++
    patch_exit ++ patch_exception ++ twin_handler form ++ twin_data form.

Lemma head_lines sy form x d y side ws :
  allocated_head (twin_function x d y side ws) (twin_plan x d y side ws)
    (twin_rc sy false form) = twin_head form.
Proof.
  unfold allocated_head, entry_plan, share_param_lowers. rewrite twin_shared.
  reflexivity.
Qed.


Lemma tail_lines sy form x d y side ws :
  allocated_tail (twin_function x d y side ws) (twin_plan x d y side ws)
    (twin_rc sy false form) =
  patch_exception ++ twin_handler form ++ twin_data form.
Proof.
  unfold allocated_tail.
  cbn [twin_plan pl_blocks]. rewrite twin_kinds.
  unfold not_function_block. rewrite twin_dispatch.
  unfold entry_plan, share_param_lowers. rewrite twin_shared.
  change (unreachable_message _ _) with (@nil line).
  rewrite app_nil_r. cbn [twin_plan pl_return pl_sig twin_rc rc_cx flat_map].
  assert (Symbol : impl_symbol 1065 (cx_name (twin_cx form)) = patch_entry)
    by now destruct form as [| |[]].
  rewrite Symbol, app_nil_r. change (runreachable_block _ _) with (@nil line).
  assert (Exc : [label (special_label (twin_cx form) "exc")] ++
    rexc_exit_lines (twin_rc sy false form) Registers = patch_exception)
    by now destruct form as [| |[]].
  rewrite app_assoc, Exc. reflexivity.
Qed.

Lemma finish_lines sy form : twin_return sy false form = patch_exit.
Proof. now destruct form as [| |[]]. Qed.

Theorem twin_emitted sy x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  function_code_allocated sy (twin_function x d y side ws) (twin_plan x d y side ws) =
    Some (twin_listing (addresses side ws) x d y side ws).
Proof.
  intros Fits Nonzero. rewrite (listing_from_context _ _ _ _
    (twin_context sy x d y side ws Fits Nonzero)).
  unfold allocated_listing. rewrite head_lines, tail_lines, twin_selected.
  rewrite (emit_twin_body _ _ _ _ _ _ _ Fits Nonzero).
  unfold twin_body,twin_listing. rewrite finish_lines. cbn [app]. now rewrite <- app_assoc.
Qed.

Theorem twin_compiled sy x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  item_code_allocated sy (IFunc (twin_function x d y side ws)) =
    Some (twin_listing (addresses side ws) x d y side ws).
Proof.
  intros Fits Nonzero. unfold item_code_allocated.
  rewrite twin_lower, twin_no_setjmp. now apply twin_emitted.
Qed.
