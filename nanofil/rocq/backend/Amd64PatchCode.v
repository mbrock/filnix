(** The proof follows a validated patch through both
    entry points of the allocated backend. We recover
    the lines of the entire function, including the
    failure handler and the data after it. We also
    recover the calling convention that the audit uses. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchLive Amd64PatchAllocate Amd64PatchBody
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition patch_entry := "pizlonatedFIP1065_patch".
Definition patch_bounds_abi := CallBounds 72 [RCX].
Definition patch_interface := Interface patch_bounds_abi patch_entry patch_cx.

Lemma patch_contract sy n x fs :
  valid (patch_module n x fs) = Some true -> n <= 2147483647 ->
  function_interface sy (patch_function n x fs) = Some patch_interface.
Proof.
  intros Valid Size. unfold function_interface, selected_emitter.
  rewrite (patch_lower sy _ _ _ Valid Size), patch_context. reflexivity.
Qed.

Lemma patch_kinds n x fs :
  access_check_kinds (patch_pblocks n x fs) = [patch_kind n].
Proof.
  unfold access_check_kinds.
  cbn [patch_pblocks patch_pinsts patch_fused map fold_left pb_insts].
  induction fs; [reflexivity|assumption].
Qed.

Lemma patch_dispatch n x fs : has_dispatch (patch_pblocks n x fs) = false.
Proof.
  unfold has_dispatch.
  cbn [patch_pblocks patch_pinsts patch_fused map existsb pb_insts].
  induction fs; [reflexivity|assumption].
Qed.

(** ## The listing

    The fast entry passes the address in RDX and its
    lower bound in RCX. The body does not call out, so
    only the failure path links a frame for the runtime. *)

Definition patch_header :=
  symbol_lines (patch_plan 8 0 []) patch_cx ++
  rentry_lines (patch_rc (mkSymbols nm_empty nm_empty nm_empty) false) (patch_plan 8 0 []) ++
  [label (block_label patch_cx (TAtom "entry"))] ++ patch_setup.

Definition patch_exit :=
  [ins "xor" "l" [reg "eax"; reg "eax"]; ins0 "leave" []; ins0 "ret" []].

Definition patch_exception :=
  label (special_label patch_cx "exc") ::
  rexc_exit_lines (patch_rc (mkSymbols nm_empty nm_empty nm_empty) false) Registers.

Definition patch_handler n :=
  rcheck_fail_block (patch_rc (mkSymbols nm_empty nm_empty nm_empty) false) (patch_kind n).

Definition patch_info n :=
  [Dir (DSize (LSym patch_entry))] ++
    function_object_lines patch_cx (patch_plan 8 0 []) patch_entry ++
    origins patch_cx (patch_plan 8 0 []) [patch_kind n].

Definition patch_listing n form fs :=
  patch_header ++ access_check patch_cx (patch_kind n) ++
  store_lines form ++ flat_map field_lines fs ++
  patch_exit ++ patch_exception ++ patch_handler n ++ patch_info n.

Theorem patch_emitted sy n x fs :
  function_code_allocated sy (patch_function n x fs) (patch_plan n x fs) =
  Some (patch_listing n (choose_store x) fs).
Proof.
  unfold function_code_allocated.
  rewrite patch_sharing, patch_numbers, patch_params_body.
  fold (allocated_blocks (patch_plan n x fs)). rewrite patch_selected, patch_numbered.
  change (nm_find va_snapshot patch_tm) with (@None nat).
  change (names_to_tids patch_tm (map snd patch_params)) with [O].
  unfold function_registers. rewrite patch_no_setjmp. rewrite pointer_allocate, build_patch. fold patch_cx (patch_rc sy true).
  rewrite emit_patch_body, no_patch_calls.
  cbn [patch_rc rc_reg rc_class rc_saves]. fold (patch_rc sy false).
  rewrite emit_patch_body.
  cbn [patch_plan pl_blocks]. rewrite patch_kinds.
  unfold not_function_block. rewrite patch_dispatch.
  unfold patch_listing, patch_header, symbol_lines, patch_body, patch_initial.
  cbn [app flat_map]. rewrite <- !app_assoc.
  rewrite (eq_refl : unreachable_message patch_cx (patch_pblocks n x fs) = []), !app_nil_r.
  reflexivity.
Qed.

Theorem patch_compiled sy n x fs :
  valid (patch_module n x fs) = Some true -> n <= 2147483647 ->
  item_code_allocated sy (IFunc (patch_function n x fs)) =
  Some (patch_listing n (choose_store x) fs).
Proof.
  intros Valid Size. unfold item_code_allocated.
  rewrite (patch_lower sy _ _ _ Valid Size).
  apply patch_emitted.
Qed.
