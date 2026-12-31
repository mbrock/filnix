(** The allocated emitter moves words through R11 and
    addresses them through R10. A single guard precedes
    all the moves. The guard checks permission without
    loading or storing a payload word of its own. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64EmitReuse Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition move_built :=
  build_rctx (move_plan 8 []) (rev' move_rev) move_cm move_homes.

Definition move_rc sy framed :=
  mkRCtx patch_cx (rc_reg move_built) (rc_class move_built) (rc_saves move_built) framed sy.

Lemma build_moves n ms :
  build_rctx (move_plan n ms) (rev' move_rev) move_cm move_homes =
    mkRCtx patch_cx (rc_reg move_built) (rc_class move_built) (rc_saves move_built) true
      (mkSymbols nm_empty nm_empty nm_empty).
Proof. reflexivity. Qed.

Definition move_lines m :=
  [address_line HR10 (displacement m); data_line (direction m) HR11].

Lemma emit_moves sy framed b i ms :
  flat_map (reinst_lines (move_rc sy framed) b) (move_sites_at i ms) =
    flat_map move_lines ms.
Proof.
  revert i. induction ms as [|m ms IH]; intro i; [reflexivity|].
  cbn [move_sites_at flat_map].
  rewrite (selected_word (move_rc sy framed) b i _ (TAtom "p") _ (TAtom "y") HR10 HR11 eq_refl eq_refl), IH. reflexivity.
Qed.

Definition move_body sy framed n ms :=
  label (block_label patch_cx (TAtom "entry"))
  :: patch_setup ++ access_check patch_cx (patch_kind n) ++
     flat_map move_lines ms ++ patch_return sy framed.

Lemma emit_move_body sy framed n ms :
  reblocks_lines_acc (move_rc sy framed) (move_eblocks n ms) [] =
    move_body sy framed n ms.
Proof.
  unfold move_eblocks. rewrite emitted_cons.
  change (reblocks_lines_acc (move_rc sy framed) [] []) with (@nil line).
  rewrite app_nil_r. unfold emitted_block.
  cbn [eb_label eb_insts eb_jump]. rewrite Amd64Survives.instruction_lines.
  cbn [rev app move_instructions flat_map]. rewrite emit_moves.
  unfold move_body. reflexivity.
Qed.

Lemma no_move_calls ms :
  lines_reach_safepoint (flat_map move_lines ms) = false.
Proof.
  unfold lines_reach_safepoint. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma no_body_calls sy framed n ms :
  lines_reach_safepoint (move_body sy framed n ms) = false.
Proof.
  pose proof (no_move_calls ms) as NoCalls.
  unfold move_body, lines_reach_safepoint in *.
  cbn [existsb]. rewrite !existsb_app, NoCalls. now destruct framed.
Qed.

Theorem moves_context sy n s d ms :
  allocated_context sy (move_function n s d ms) (move_plan n (moves s d ms)) =
    Some (move_rc sy false).
Proof.
  unfold allocated_context.
  rewrite move_numbers, move_params, move_selected, move_numbered.
  change (nm_find va_snapshot move_tm) with (@None nat).
  change (names_to_tids move_tm (map snd patch_params)) with [O].
  unfold function_registers. rewrite move_no_setjmp. rewrite moves_allocate. unfold entry_plan. rewrite move_sharing, build_moves.
  cbn [rc_cx rc_reg rc_class rc_saves]. fold (move_rc sy true). rewrite emit_move_body, no_body_calls. reflexivity.
Qed.

(** ## The whole function

    The fast calling convention and the layout of the
    private frame are the same as for the literal stores.
    Neither register needs a spill slot. The failure label
    moves as the number of instructions changes. *)

Lemma move_contract sy n s d ms :
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  function_interface sy (move_function n s d ms) = Some patch_interface.
Proof.
  intros Valid Size. unfold function_interface, selected_emitter.
  rewrite (moves_lower sy _ _ _ _ Valid Size), moves_context. reflexivity.
Qed.

Lemma move_kinds n ms : access_check_kinds (move_pblocks n ms) = [patch_kind n].
Proof.
  unfold access_check_kinds.
  cbn [move_pblocks move_pinsts move_fused map fold_left pb_insts].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma move_dispatch n ms : has_dispatch (move_pblocks n ms) = false.
Proof.
  unfold has_dispatch.
  cbn [move_pblocks move_pinsts move_fused map existsb pb_insts].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Definition move_listing n ms :=
  patch_header ++ access_check patch_cx (patch_kind n) ++
  flat_map move_lines ms ++ patch_exit ++
  patch_exception ++ patch_handler n ++ patch_info n.

Theorem moves_emitted sy n s d ms :
  function_code_allocated sy (move_function n s d ms) (move_plan n (moves s d ms)) =
  Some (move_listing n (moves s d ms)).
Proof.
  unfold function_code_allocated.
  rewrite move_sharing, move_numbers, move_params.
  fold (allocated_blocks (move_plan n (moves s d ms))). rewrite move_selected, move_numbered.
  change (nm_find va_snapshot move_tm) with (@None nat).
  change (names_to_tids move_tm (map snd patch_params)) with [O].
  unfold function_registers. rewrite move_no_setjmp. rewrite moves_allocate, build_moves.
  cbn [rc_cx rc_reg rc_class rc_saves]. fold (move_rc sy true).
  rewrite emit_move_body, no_body_calls.
  cbn [move_rc rc_reg rc_class rc_saves]. fold (move_rc sy false).
  rewrite emit_move_body.
  cbn [move_plan pl_blocks]. rewrite move_kinds.
  unfold not_function_block. rewrite move_dispatch.
  unfold move_listing, patch_header, symbol_lines, move_body.
  cbn [app flat_map]. rewrite <- !app_assoc.
  rewrite (eq_refl : unreachable_message patch_cx (move_pblocks n (moves s d ms)) = []),
    !app_nil_r. reflexivity.
Qed.

Theorem moves_compiled sy n s d ms :
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  item_code_allocated sy (IFunc (move_function n s d ms)) =
  Some (move_listing n (moves s d ms)).
Proof.
  intros Valid Size. unfold item_code_allocated.
  rewrite (moves_lower sy _ _ _ _ Valid Size). apply moves_emitted.
Qed.
