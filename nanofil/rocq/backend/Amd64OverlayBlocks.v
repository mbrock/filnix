(** The pointer addition reads the address and the
    capability of the argument. Its result has a new
    temporary number, but its [[lower]] can use the same
    slot as the argument. We follow both choices into
    the register allocator. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchFuse Amd64PatchBlocks Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma over_params x d fs : body_params (over_function x d fs) = patch_params.
Proof. unfold body_params. rewrite over_fixed. reflexivity. Qed.

Lemma over_no_setjmp x d fs : setjmp_func (over_function x d fs) = false.
Proof.
  unfold setjmp_func. cbn [over_function over_insts fn_blocks b_insts flight app existsb orb].
  induction fs; [reflexivity|assumption].
Qed.

Lemma over_shared x d fs :
  shared_flights (over_function x d fs) = [(TAtom "a",TAtom "p")].
Proof.
  unfold shared_flights. rewrite over_no_setjmp.
  assert (Names : defined_names (fn_params (over_function x d fs))
    (fn_blocks (over_function x d fs)) = defined_names patch_params
    (fn_blocks (over_function 0 0 []))).
  { unfold defined_names.
    cbn [over_function over_insts fn_params fn_blocks map flat_map b_phis b_insts app].
    induction fs; [reflexivity|exact IHfs]. }
  rewrite Names. clear Names.
  cbn [over_function fn_params fn_blocks over_insts b_insts fold_left app
       flight_param_lowers_acc flight].
  induction fs; [reflexivity|exact IHfs].
Qed.

Definition over_tm :=
  nm_add (TAtom "a") 2%nat (nm_add (TAtom "chk0") 1%nat (nm_add (TAtom "p") O nm_empty)).
Definition over_cm := zmap_add_nat 2 P patch_cm.
Definition over_rev := [TAtom "a";TAtom "chk0";TAtom "p"].

Lemma over_numbers x d fs :
  let f := over_function x d fs in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (over_tm, over_cm, over_rev, 3%nat).
Proof.
  cbn zeta. rewrite over_params.
  cbn [over_function fn_blocks over_insts b_insts b_phis app number_func_blocks
       number_block_insts number_inst_defs inst_temp_defs flight].
  induction fs; [reflexivity|assumption].
Qed.

(** ## The addition and the following stores

    The stores address the argument directly. The
    selection pass therefore leaves the addition separate
    from the following access. Each field contributes
    just one use of the argument to the allocation problem. *)

Definition over_instructions x d fs :=
  EPlain 0 (PInst (patch_check 8 x)) ::
  EPlain 1 (PInst (FPlain (flight d))) :: field_insts 2 fs.

Definition over_eblocks x d fs :=
  [mkEBlock (TAtom "entry") [] (over_instructions x d fs) (EJumpPlain (PReturnVoid Registers))].

Lemma over_indices reads x d fs :
  build_einsts_rev reads 0 (over_pinsts x d fs) [] = rev (over_instructions x d fs).
Proof.
  unfold over_instructions, over_pinsts, over_fused.
  cbn [map rev]. rewrite <- app_assoc, <- (field_indices reads). now destruct fs.
Qed.

Lemma over_selected x d fs :
  allocated_blocks (over_plan x d fs) = over_eblocks x d fs.
Proof.
  unfold allocated_blocks. cbn [over_plan pl_blocks over_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite over_indices. unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

Definition derive_pointer := mkRInst [0%nat;0%nat] [2%nat] RCallNone.

Definition over_rblocks count :=
  [mkRBlock 0 [] [] (use_pointer :: derive_pointer :: repeat use_pointer count) []].

Lemma over_numbered_fields i fs acc :
  einsts_to_r_acc over_tm (field_insts i fs) acc =
    rev acc ++ repeat use_pointer (List.length fs).
Proof.
  revert i acc. induction fs as [|f fs IH]; intros i acc.
  - cbn [field_insts einsts_to_r_acc List.length repeat].
    unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [field_insts einsts_to_r_acc List.length repeat]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem over_numbered x d fs bm :
  eblocks_to_r_acc over_tm bm 0 (over_eblocks x d fs) [] =
    over_rblocks (List.length fs).
Proof.
  cbn [eblocks_to_r_acc over_eblocks eb_insts over_instructions einsts_to_r_acc].
  rewrite over_numbered_fields. reflexivity.
Qed.
