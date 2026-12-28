(** We identify the instructions on each side
    of the two guards. A load puts the word in
    R10. The next guard uses RAX and RCX again
    but must leave R10 alone until the last
    store. *)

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
  Amd64Access Amd64Guarded Amd64TwinLayout Amd64TwinBody
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition relay_lower_slot (inline : bool) := if inline then -64 else -56.
Definition relay_reload inline := ins "mov" "q" [mem (relay_lower_slot inline) "rbp";reg "rcx"].
Definition relay_use_reg r := ins "mov" "q" [reg (hreg64 r);reg "rax"].

Definition relay_setup inline := [relay_use_reg HRbx; relay_reload inline].
Definition relay_sum d :=
  if d =? 0 then ins "mov" "q" [reg "rbx";reg "r11"] else sum_line HRbx "r11" d.
Definition relay_next (inline : bool) d :=
  if inline then relay_setup true else
    [relay_sum d;relay_use_reg HR11;relay_reload false].

Definition relay_home to := match to with Base => HRbx | Derived => HR11 end.
Definition relay_lines to := [address_line (relay_home to) 0;data_line Write HR10].

Definition relay_read inline := guard_lines (relay_cx inline) None 8 Read 1.
Definition relay_guard inline side := guard_lines (relay_cx inline) side 8 Write 1.

Definition relay_first inline :=
  relay_setup inline ++ relay_read inline ++ [data_line Read HR10].

Definition relay_second inline d side :=
  relay_next inline d ++ relay_guard inline side ++ [data_line Write HR10].

Lemma first_word_lines sy inline b :
  reinst_lines (relay_rc sy inline) b (EPlain 0 (PInst load_word)) = relay_first inline.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_sum_lines sy d b :
  -2147483648 <= d <= 2147483647 ->
  reinst_lines (relay_rc sy false) b (EPlain 1 (PInst (FPlain (flight d)))) =
    [relay_sum d].
Proof.
  intro Fits. unfold relay_sum. destruct (d =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst d. vm_compute. reflexivity.
  - apply Z.eqb_neq in Zero.
    rewrite <- (add_immediate (relay_rc sy false) d HRbx (Some HR11) "r11" "r11d"
      Fits Zero eq_refl).
    assert (Shared : shared_lower (rc_cx (relay_rc sy false))
      (LowerOf (Tmp (TAtom "p"))) (TAtom "a") = true) by (vm_compute; reflexivity).
    assert (Home : nm_find (TAtom "a") (rc_reg (relay_rc sy false)) = Some HR11)
      by (vm_compute; reflexivity).
    cbn [flight reinst_lines rpinst_lines]. unfold rflight_lines.
    rewrite Home, Shared. reflexivity.
Qed.

Lemma second_word_lines sy side b :
  reinst_lines (relay_rc sy false) b (EPlain 2 (PInst (guarded_word side))) =
    [relay_use_reg HR11;relay_reload false] ++
    relay_guard false side ++ [data_line Write HR10].
Proof. destruct side as [[]|]; vm_compute; reflexivity. Qed.

Lemma folded_word_lines sy b :
  reinst_lines (relay_rc sy true) b (folded_store 0) = relay_second true 0 None.
Proof. vm_compute. reflexivity. Qed.

Lemma emit_extras sy b i ws :
  flat_map (reinst_lines (relay_rc sy false) b) (extra_sites i ws) = flat_map relay_lines ws.
Proof.
  revert i. induction ws as [|[] ws IH]; intro i; [reflexivity| |].
  all: cbn [extra_sites flat_map]; rewrite IH; apply f_equal2; [vm_compute; reflexivity|reflexivity].
Qed.


Lemma relay_inst_lines sy b d ws :
  relay_shape d ws ->
  let inline := relay_inline d ws in
  let rc := relay_rc sy inline in
  flat_map (reinst_lines rc b) (relay_instructions d (relay_side d) ws) =
    relay_first inline ++ relay_second inline d (relay_side d) ++
    flat_map relay_lines ws ++ reinst_lines rc b (copy_sub (past_stores 3 ws)).
Proof.
  intros [Fits Shape]. unfold relay_instructions, relay_middle.
  fold (relay_inline d ws). cbn [flat_map]. rewrite first_word_lines.
  destruct (relay_inline d ws).
  - destruct (Shape eq_refl) as [-> ->]. cbn [flat_map extra_sites app].
    rewrite folded_word_lines, app_nil_r. reflexivity.
  - cbn [flat_map app]. rewrite flat_map_app, emit_extras, (relay_sum_lines _ _ _ Fits),
      second_word_lines. cbn [flat_map]. rewrite app_nil_r.
    unfold relay_second, relay_next. now rewrite <- !app_assoc.
Qed.

(** ## The poll and the exit

    The trip falls through to the decrement. The
    backedge restores the address of the current
    frame after a call to the slow poll helper. *)

Definition relay_back inline :=
  reinst_lines (relay_rc copy_empty inline) (TAtom "loop") (copy_sub 0) ++
  rejump_lines (relay_rc copy_empty inline) (TAtom "loop") (Some (TAtom "exit")) copy_jump.
Definition relay_exit inline :=
  rejump_lines (relay_rc copy_empty inline) (TAtom "exit") None (EJumpPlain (PReturnVoid Registers)).

Definition relay_body_lines inline d side ws :=
  let cx := relay_cx inline in
  [label (block_label cx (TAtom "entry")); label (block_label cx (TAtom "loop"))] ++
    relay_first inline ++ relay_second inline d side ++ flat_map relay_lines ws ++
    relay_back inline ++ [label (block_label cx (TAtom "exit"))] ++ relay_exit inline.

Lemma relay_first_edge sy inline :
  rejump_lines (relay_rc sy inline) (TAtom "entry") (Some (TAtom "loop")) (EJumpPlain (PJump to_loop)) = [].
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_count_lines sy inline i :
  reinst_lines (relay_rc sy inline) (TAtom "loop") (copy_sub i) ++
  rejump_lines (relay_rc sy inline) (TAtom "loop") (Some (TAtom "exit")) copy_jump =
    relay_back inline.
Proof. destruct inline; vm_compute; reflexivity. Qed.

Lemma relay_exit_lines sy inline :
  rejump_lines (relay_rc sy inline) (TAtom "exit") None (EJumpPlain (PReturnVoid Registers)) =
    relay_exit inline.
Proof. destruct inline; vm_compute; reflexivity. Qed.


Lemma emit_relay_body sy d ws :
  relay_shape d ws ->
  let inline := relay_inline d ws in
  reblocks_lines_acc (relay_rc sy inline) (relay_eblocks d (relay_side d) ws) [] =
    relay_body_lines inline d (relay_side d) ws.
Proof.
  intro Shape. unfold relay_eblocks. rewrite three_blocks, !block_contents.
  cbn [eb_label eb_insts eb_jump hd_error option_map].
  rewrite relay_first_edge, relay_exit_lines, (relay_inst_lines _ _ _ _ Shape).
  rewrite <- !app_assoc.
  rewrite relay_count_lines. cbn [app flat_map]. unfold relay_body_lines.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma relay_polls inline d side ws :
  lines_reach_safepoint (relay_body_lines inline d side ws) = true.
Proof.
  unfold relay_body_lines, lines_reach_safepoint. rewrite !existsb_app.
  match goal with
  | |- context[existsb ?p (relay_back inline)] =>
    assert (Polls : existsb p (relay_back inline) = true)
      by (destruct inline; vm_compute; reflexivity)
  end.
  now rewrite Polls, !orb_true_r.
Qed.

Theorem relay_context sy d ws :
  relay_shape d ws ->
  allocated_context sy (relay_program d ws) (relay_plan d (relay_side d) ws) =
    Some (relay_rc sy (relay_inline d ws)).
Proof.
  intro Shape. destruct (all_relays_accepted _ _ Shape) as [Allocated Valid].
  unfold allocated_context. rewrite relay_numbers.
  rewrite Allocated, build_relay. fold (relay_cx (relay_inline d ws)).
  fold (relay_rc sy (relay_inline d ws)).
  rewrite relay_selected, (emit_relay_body _ _ _ Shape), relay_polls. reflexivity.
Qed.
