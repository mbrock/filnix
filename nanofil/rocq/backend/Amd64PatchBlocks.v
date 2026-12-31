(** The allocator numbers values and instructions separately.
    The number of instructions grows with the list of fields.
    The set of values stays fixed because each store uses
    the same pointer and defines nothing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan.
From Backend Require Amd64PatchValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma patch_params_body n x fs : body_params (patch_function n x fs) = patch_params.
Proof. unfold body_params. rewrite patch_fixed. reflexivity. Qed.

Lemma patch_sharing n x fs p : share_param_lowers (patch_function n x fs) p = p.
Proof.
  unfold share_param_lowers, shared_flights.
  rewrite Amd64PatchValid.patch_no_setjmp.
  cbn [patch_function fn_params fn_blocks patch_insts b_insts fold_left app
       flight_param_lowers_acc].
  induction fs; [reflexivity|assumption].
Qed.

Definition patch_tm := nm_add (TAtom "span") 1%nat (nm_add (TAtom "p") O nm_empty).
Definition patch_cm := zmap_add_nat 1 A (zmap_add_nat 0 P (ZMap.empty class)).
Definition patch_rev := [TAtom "span"; TAtom "p"].

Lemma patch_numbers n x fs :
  let f := patch_function n x fs in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (patch_tm, patch_cm, patch_rev, 2%nat).
Proof.
  cbn zeta. rewrite patch_params_body.
  cbn [patch_function fn_blocks patch_insts b_insts b_phis app number_func_blocks
       number_block_insts number_inst_defs inst_temp_defs].
  induction fs; [reflexivity|assumption].
Qed.

(** ## Instruction positions

    No store can begin a fused pointer calculation. The
    selection pass therefore keeps every instruction and
    numbers them in input order. *)

Fixpoint field_insts i fs :=
  match fs with
  | [] => []
  | f :: rest => EPlain i (PInst (field_reuse f)) :: field_insts (i + 1) rest
  end.

Definition patch_instructions n x fs :=
  EPlain 0 (PInst (patch_check n x)) :: field_insts 1 fs.

Definition patch_eblocks n x fs :=
  [mkEBlock (TAtom "entry") [] (patch_instructions n x fs) (EJumpPlain (PReturnVoid Registers))].

Lemma field_indices reads fs i acc :
  build_einsts_rev reads i (map PInst (map field_reuse fs)) acc =
  rev (field_insts i fs) ++ acc.
Proof.
  revert i acc. induction fs as [|f fs IH]; intros i acc; [reflexivity|].
  cbn [map field_insts rev]. rewrite <- app_assoc.
  destruct fs; [reflexivity|apply IH].
Qed.

Lemma patch_indices reads n x fs :
  build_einsts_rev reads 0 (patch_pinsts n x fs) [] = rev (patch_instructions n x fs).
Proof.
  unfold patch_instructions, patch_pinsts, patch_fused.
  cbn [map rev]. rewrite <- (field_indices reads). now destruct fs.
Qed.

Lemma patch_selected n x fs :
  allocated_blocks (patch_plan n x fs) = patch_eblocks n x fs.
Proof.
  unfold allocated_blocks.
  cbn [patch_plan pl_blocks patch_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite patch_indices. unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

(** ## Numbered instructions

    Register zero in the numbered program stands for the
    pointer address. No store defines a value or crosses
    a call. Every instruction therefore has the same
    representation for allocation. *)

Definition use_pointer := mkRInst [0%nat] [] RCallNone.
Definition use_blocks count :=
  [mkRBlock 0 [] [] (repeat use_pointer count) []].

Lemma numbered_fields i fs acc :
  einsts_to_r_acc patch_tm (field_insts i fs) acc =
    rev acc ++ repeat use_pointer (List.length fs).
Proof.
  revert i acc. induction fs as [|f fs IH]; intros i acc.
  - cbn [field_insts einsts_to_r_acc List.length repeat].
    unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [field_insts einsts_to_r_acc List.length repeat]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem patch_numbered n x fs bm :
  eblocks_to_r_acc patch_tm bm 0 (patch_eblocks n x fs) [] =
    use_blocks (S (List.length fs)).
Proof.
  cbn [eblocks_to_r_acc patch_eblocks eb_insts patch_instructions einsts_to_r_acc].
  rewrite numbered_fields. reflexivity.
Qed.
