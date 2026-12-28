(** The compiler can refuse to emit a move whose
    displacement does not fit an instruction. If it
    does emit a listing, its certificate still has to
    pass the checker. For this family we can predict
    all three outcomes from the input, including when
    a caller bypasses the IR validator. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs Amd64AuditOperand
  Amd64AuditABIRun Amd64AuditInterface Amd64EmitValidate Amd64EmitReuse Amd64MovesValid
  Amd64PatchFuse Amd64PatchBody Amd64PatchCode
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64MovesCertificate Amd64MovesReflect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.



Definition move_encodable m :=
  (-2147483648 <=? displacement m) && (displacement m <=? 2147483647).

Definition moves_encodable n ms :=
  (0 <? n) && (n <=? 2147483647) && forallb move_encodable ms.

Lemma move_step_exact m single rest :
  fused_step single span_proof (word_move m) rest =
    if move_encodable m then Some (move_reuse m,false) else None.
Proof. now destruct m as [[] d]. Qed.

Lemma moves_fuse_exact ms single acc :
  fused_insts single (map word_move ms) span_proof acc =
    if forallb move_encodable ms then Some (rev acc ++ map move_reuse ms) else None.
Proof.
  revert acc. induction ms as [|m ms IH]; intro acc.
  - cbn [map fused_insts forallb]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [map fused_insts forallb].
    assert (Kill : (match inst_def_first (word_move m) with
                    | Some d => proofs_kill d span_proof | None => span_proof
                    end) = span_proof) by now destruct m as [[] d].
    rewrite Kill, move_step_exact. destruct (move_encodable m); [|reflexivity].
    cbn [fst snd andb].
    destruct m as [[] d]; cbn [move_reuse direction word_access finst_defs fold_left
                               word_move].
    all: change (proofs_kill (TAtom "y") span_proof) with span_proof;
         rewrite IH; cbn [rev]; now rewrite <- app_assoc.
Qed.

Lemma move_check_exact n s d ms single :
  fused_insts single (move_insts n s d ms) proofs_empty [] =
    if moves_encodable n (moves s d ms) then Some (move_fused n (moves s d ms)) else None.
Proof.
  set (xs := moves s d ms).
  assert (First : fused_step single proofs_empty
    (Let (TAtom "span") A (Check 0 n Write 1) [patch_pointer])
    (Touch (TAtom "span") :: map word_move xs) =
      if (0 <? n) && (n <=? 2147483647) then Some (move_check n,true) else None).
  { unfold fused_step.
    cbn [reusable fused_inst emitted_check proven_access]. now destruct ((0 <? n) && (n <=? 2147483647)). }
  cbn [move_insts app fused_insts inst_def_first inst_temp_defs].
  change (proofs_kill (TAtom "span") proofs_empty) with proofs_empty.
  unfold patch_pointer in First. fold xs. rewrite First.
  unfold moves_encodable. destruct ((0 <? n) && (n <=? 2147483647)); [|reflexivity].
  exact (moves_fuse_exact xs single [move_check n]).
Qed.

Theorem moves_plan_exact sy n s d ms :
  lower_function sy (move_function n s d ms) =
    if moves_encodable n (moves s d ms) then Some (move_plan n (moves s d ms)) else None.
Proof.
  assert (Ready : prepared_insts (move_insts n s d ms) = move_insts n s d ms).
  { unfold move_insts, prepared_insts. rewrite flat_map_app.
    pose proof (moves_prepared (moves s d ms)) as Same. unfold prepared_insts in Same.
    rewrite Same. reflexivity. }
  unfold lower_function, fused_blocks.
  cbn [move_function fn_params fn_blocks map prepared_block b_label b_insts b_phis b_jump all_some].
  rewrite Ready, move_check_exact. destruct (moves_encodable _ _); [|reflexivity].
  unfold body_params. rewrite move_public, move_fixed.
  cbn [move_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params.
  fold (move_blocks n (moves s d ms)).
  rewrite move_sites_empty, move_layout, move_pblocks_lower. reflexivity.
Qed.

(** ## The compiler and its checker

    The result includes every line and every row even
    when the input is invalid. The checker can still
    reject the proposed rows. We prove that it reports
    the IR validator's answer whenever emission succeeds. *)

Definition move_output n s d ms :=
  emit_explained certify_moves (move_module n s d ms) (move_function n s d ms).

Lemma moves_interface_exact sy n s d ms :
  function_interface sy (move_function n s d ms) =
    if moves_encodable n (moves s d ms) then Some patch_interface else None.
Proof.
  unfold function_interface, selected_emitter. rewrite moves_plan_exact.
  destruct (moves_encodable _ _); [|reflexivity].
  rewrite move_no_setjmp, moves_context. reflexivity.
Qed.

Theorem move_output_exact n s d ms :
  move_output n s d ms =
    if moves_encodable n (moves s d ms)
    then Some (Explained (move_listing n (moves s d ms)) (move_table n (moves s d ms)))
    else None.
Proof.
  unfold move_output, emit_explained, item_code_allocated.
  rewrite moves_plan_exact, moves_interface_exact. destruct (moves_encodable _ _); [|reflexivity].
  rewrite move_no_setjmp, moves_context, moves_emitted.
  rewrite explain_move_plan. reflexivity.
Qed.

Definition move_trial n s d ms :=
  option_map (check_explanation (module_symbols (move_module n s d ms)) (move_function n s d ms))
    (move_output n s d ms).

Lemma move_trial_exact n s d ms :
  move_trial n s d ms =
    if moves_encodable n (moves s d ms) then Some (forallb (move_test n) (moves s d ms)) else None.
Proof.
  unfold move_trial. rewrite move_output_exact.
  destruct (moves_encodable _ _) eqn:Encoded; [|reflexivity].
  cbn [option_map]. unfold check_explanation, check_explanation_by. rewrite moves_interface_exact, Encoded.
  set (xs := moves s d ms) in *.
  change (Some (abi_table patch_bounds_abi (move_listing n xs) patch_entry patch_cx
    (move_table n xs)) = Some (forallb (move_test n) xs)).
  unfold moves_encodable in Encoded.
  apply andb_true_iff in Encoded as [Size _].
  apply andb_true_iff in Size as [_ Hi]. apply Z.leb_le in Hi.
  pose proof (audited_moves_iff n s d ms xs Hi) as Iff. fold xs in Iff.
  f_equal. apply Bool.eq_true_iff_eq. rewrite Iff, move_tests. tauto.
Qed.

Theorem moves_check_iff n s d ms :
  stores_only ms ->
  move_trial n s d ms = Some true <->
  valid (move_module n s d ms) = Some true /\ n <= 2147483647.
Proof.
  intro Stores. rewrite move_trial_exact, moves_valid_iff. split.
  - destruct (moves_encodable _ _) eqn:Encoded; [|discriminate].
    intro Test. injection Test as Test. change (forallb (move_test n) (moves s d ms) = true) in Test. apply move_tests in Test.
    unfold moves_encodable in Encoded.
    rewrite !andb_true_iff, Z.leb_le in Encoded. tauto.
  - intros [[_ Good] Size].
    pose proof (proj1 (move_bounds_of_fit _ _ _ _ Good)) as Lo.
    assert (Encoded : moves_encodable n (moves s d ms) = true).
    { unfold moves_encodable. rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le.
      split; [lia|]. apply forallb_forall. intros m Here.
      apply Forall_forall with (x := m) in Good; [|exact Here].
      unfold move_encodable. rewrite andb_true_iff, !Z.leb_le. now apply (move_disp n). }
    rewrite Encoded. f_equal. now apply move_tests.
Qed.
