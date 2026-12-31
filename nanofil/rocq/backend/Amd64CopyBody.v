(** The entry block falls straight into the loop.
    The initial count already occupies R12. On
    the backedge the emitter copies the new count
    into R12 before it tests the thread's poll flag. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse Amd64MovesPlan
  Amd64MovesBlocks Amd64MovesLive Amd64MovesAllocate Amd64EmitReuse Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64EmitListing
  Amd64CopyLoop Amd64CopyValid Amd64CopyFuse Amd64CopyLive Amd64CopyPlan
  Amd64CopyBlocks Amd64CopyRegisters Amd64CopyAllocate
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_built :=
  build_rctx (copy_plan 8 []) (rev' copy_rev) copy_cm (copy_homes false).
Definition copy_cx := rc_cx copy_built.
Definition copy_rc sy :=
  mkRCtx copy_cx (rc_reg copy_built) (rc_class copy_built) (rc_saves copy_built) true sy.

Lemma build_copy n body ms :
  build_rctx (copy_plan n body) (rev' copy_rev) copy_cm (copy_choice ms) = copy_built.
Proof. destruct ms; reflexivity. Qed.

Definition copy_lines m :=
  [address_line HRbx (displacement m); data_line (direction m) HR10].

Lemma emit_copies sy b i ms :
  flat_map (reinst_lines (copy_rc sy) b) (move_sites_at i ms) =
    flat_map copy_lines ms.
Proof.
  revert i. induction ms as [|m ms IH]; intro i; [reflexivity|].
  cbn [move_sites_at flat_map].
  rewrite (selected_word (copy_rc sy) b i _ (TAtom "p") _ (TAtom "y") HRbx HR10 eq_refl eq_refl), IH.
  reflexivity.
Qed.

Definition copy_setup :=
  [ins "mov" "q" [reg "rbx"; reg "rax"]; ins "mov" "q" [mem (-48) "rbp"; reg "rcx"]].

Definition copy_empty := mkSymbols nm_empty nm_empty nm_empty.
Definition copy_back :=
  reinst_lines (copy_rc copy_empty) (TAtom "loop") (copy_sub 0) ++
  rejump_lines (copy_rc copy_empty) (TAtom "loop") (Some (TAtom "exit")) copy_jump.
Definition copy_exit :=
  rejump_lines (copy_rc copy_empty) (TAtom "exit") None (EJumpPlain (PReturnVoid Registers)).

Definition copy_body n ms :=
  [label (block_label copy_cx (TAtom "entry")); label (block_label copy_cx (TAtom "loop"))] ++
    copy_setup ++ access_check copy_cx (patch_kind n) ++ flat_map copy_lines ms ++ copy_back ++
    [label (block_label copy_cx (TAtom "exit"))] ++ copy_exit.

Lemma first_edge sy :
  rejump_lines (copy_rc sy) (TAtom "entry") (Some (TAtom "loop")) (EJumpPlain (PJump to_loop)) = [].
Proof. vm_compute. reflexivity. Qed.

Lemma loop_guard_lines sy n :
  reinst_lines (copy_rc sy) (TAtom "loop") (EPlain 0 (PInst (move_check n))) =
    copy_setup ++ access_check copy_cx (patch_kind n).
Proof. reflexivity. Qed.

Lemma loop_count_lines sy i :
  reinst_lines (copy_rc sy) (TAtom "loop") (copy_sub i) ++
  rejump_lines (copy_rc sy) (TAtom "loop") (Some (TAtom "exit")) copy_jump = copy_back.
Proof. vm_compute. reflexivity. Qed.

Lemma loop_exit_lines sy :
  rejump_lines (copy_rc sy) (TAtom "exit") None (EJumpPlain (PReturnVoid Registers)) = copy_exit.
Proof. vm_compute. reflexivity. Qed.

Lemma three_blocks rc enter trip exit :
  reblocks_lines_acc rc [enter;trip;exit] [] =
    emitted_block rc enter [trip;exit] ++ emitted_block rc trip [exit] ++ emitted_block rc exit [].
Proof.
  rewrite !emitted_cons.
  change (reblocks_lines_acc rc [] []) with (@nil line).
  now rewrite app_nil_r.
Qed.

Lemma emit_copy_body sy n ms :
  reblocks_lines_acc (copy_rc sy) (copy_eblocks n ms) [] = copy_body n ms.
Proof.
  unfold copy_eblocks. rewrite three_blocks, !block_contents.
  cbn [eb_label eb_insts eb_jump hd_error option_map].
  rewrite first_edge, loop_exit_lines.
  unfold copy_instructions, move_instructions. rewrite flat_map_app.
  cbn [flat_map app]. rewrite emit_copies, loop_guard_lines.
  rewrite !app_nil_r, <- !app_assoc.
  rewrite (app_assoc (reinst_lines _ _ _) (rejump_lines _ _ _ _)), loop_count_lines.
  unfold copy_body. reflexivity.
Qed.

Lemma body_polls n ms : lines_reach_safepoint (copy_body n ms) = true.
Proof.
  unfold copy_body, lines_reach_safepoint. rewrite !existsb_app.
  change (existsb _ copy_back) with true.
  now rewrite !orb_true_r.
Qed.

Theorem copy_context sy n s d ms :
  allocated_context sy (copy_loop n s d ms) (copy_plan n (moves s d ms)) = Some (copy_rc sy).
Proof.
  unfold allocated_context.
  rewrite copy_numbers, copy_args, copy_selected, copy_numbered.
  change (nm_find va_snapshot copy_tm) with (@None nat).
  change (names_to_tids copy_tm (map snd copy_params)) with ([O;1%nat]).
  unfold function_registers. rewrite copy_no_jump. rewrite copy_allocate. unfold entry_plan. rewrite copy_sharing, build_copy.
  fold copy_cx. fold (copy_rc sy). rewrite emit_copy_body, body_polls. reflexivity.
Qed.
