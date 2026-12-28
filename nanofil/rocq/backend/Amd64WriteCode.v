(** The allocated compiler emits the same function
    header and return for any number of proof names.
    The code after the return depends on which failure
    handlers the checks need. We assemble the listing
    and prove that the compiler returns it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand
  Amd64AllocatedChoice Amd64TwinLayout Amd64WriteChecks Amd64WriteFuse Amd64WritePlan
  Amd64WriteBlocks Amd64WriteNumbers Amd64WriteClasses
  Amd64WriteLayout Amd64TwinBody Amd64EmitReuse Amd64EmitListing Amd64TwinCode Amd64WriteBody
  Amd64WriteContext Amd64WriteKinds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition write_handler form :=
  rcheck_fail_block (twin_rc empty_symbols false form).

Definition write_data form ks :=
  [Dir (DSize (LSym patch_entry))] ++
    function_object_lines (twin_cx form) twin_base patch_entry ++
    origins (twin_cx form) twin_base ks.

Definition writes_after form ks :=
  patch_exception ++ flat_map (write_handler form) ks ++ write_data form ks.

Definition write_listing form x d y n m steps :=
  twin_head form ++ [twin_label] ++ write_payload form x d y n m steps ++
    patch_exit ++ writes_after form (write_kinds n m steps).

Lemma write_head sy form cls x d y n m a b steps :
  pointer_classes cls ->
  allocated_head (write_function x d y n m a b steps) (write_plan x d y n m steps)
    (write_rc sy false form cls) = twin_head form.
Proof.
  intros [Ptr Other]. unfold allocated_head, entry_plan, share_param_lowers.
  rewrite write_shared.
  change (symbol_lines twin_base (twin_cx form) ++
    rentry_lines (write_rc sy false form cls) twin_base = twin_head form).
  unfold twin_head, rentry_lines.
  change (has_private_entry twin_base) with false.
  change (pl_return twin_base) with Registers.
  change (pl_incoming twin_base) with
    ([Wf L (SrcSlot (KTmp (TAtom "p"))); Wf L (SrcSlot (KLower (KTmp (TAtom "p"))))]).
  change (typed_locations _ _) with (([LocReg "d"; LocReg "c"],0,0)).
  cbn [rtyped_incoming_acc rincoming_word rstore_key].
  unfold temp_is_w. cbn [write_rc using_classes rc_class].
  rewrite Ptr. now destruct form as [| |[]].
Qed.

Lemma write_tail sy form cls x d y n m a b steps :
  allocated_tail (write_function x d y n m a b steps) (write_plan x d y n m steps)
    (write_rc sy false form cls) =
  writes_after form (write_kinds n m steps).
Proof.
  unfold allocated_tail.
  cbn [write_plan pl_blocks]. rewrite written_kinds.
  unfold not_function_block. rewrite write_dispatch.
  unfold entry_plan, share_param_lowers. rewrite write_shared.
  change (unreachable_message _ _) with (@nil line).
  rewrite app_nil_r. cbn [write_plan pl_return pl_sig write_rc using_classes twin_rc rc_cx].
  assert (Symbol : impl_symbol 1065 (cx_name (twin_cx form)) = patch_entry)
    by now destruct form as [| |[]].
  rewrite Symbol. change (runreachable_block _ _) with (@nil line).
  rewrite app_assoc.
  assert (Exc : [label (special_label (twin_cx form) "exc")] ++
    rexc_exit_lines (write_rc sy false form cls) Registers = patch_exception)
    by now destruct form as [| |[]].
  rewrite Exc. reflexivity.
Qed.

Theorem write_emitted sy x d y n m a b steps :
  -2147483648 <= d <= 2147483647 ->
  function_code_allocated sy (write_function x d y n m a b steps) (write_plan x d y n m steps) =
    Some (write_listing (write_form steps) x d y n m steps).
Proof.
  intro Fits.
  destruct (write_context sy x d y n m a b steps Fits) as (cls & Classes & Ctx).
  rewrite (listing_from_context _ _ _ _ Ctx). unfold allocated_listing.
  rewrite write_head, write_tail, write_selected by exact Classes.
  rewrite (selected_write_lines _ _ _ _ _ _ _ _ _ Fits).
  unfold write_body,write_listing. rewrite finish_lines. cbn [app]. now rewrite <- app_assoc.
Qed.


Theorem write_compiled sy x d y n m a b steps :
  -2147483648 <= d <= 2147483647 ->
  8 <= n <= 2147483647 -> 8 <= m <= 2147483647 ->
  item_code_allocated sy (IFunc (write_function x d y n m a b steps)) =
    Some (write_listing (write_form steps) x d y n m steps).
Proof.
  intros Fits First Second. unfold item_code_allocated.
  rewrite (write_lower _ _ _ _ _ _ _ _ _ First Second), writes_no_jump.
  now apply write_emitted.
Qed.

Lemma write_no_thunks sy x d y n m a b steps :
  module_thunk_calls sy (write_module x d y n m a b steps) = [].
Proof.
  unfold module_thunk_calls, write_module, write_function, write_insts.
  destruct a,b.
  all: cbn [flat_map fn_blocks b_insts write_test app twin_store flight].
  all: generalize 2; induction steps as [|[[] w] rest IH]; intros i;
    [reflexivity|exact (IH (i+1))|exact (IH (i+1))].
Qed.
