(** The register allocator assigns a number to each
    temporary. It records the pointer as zero, the
    evidence as one and the loaded word as two. The
    evidence disappears from the instruction stream
    after fusion. The address and the most recent
    word can both be live. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64PatchFuse Amd64PatchBlocks Amd64EmitReuse Amd64WordMoves
  Amd64MovesFuse Amd64MovesPlan.
From Backend Require Amd64MovesValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma move_params n s d ms : body_params (move_function n s d ms) = patch_params.
Proof. unfold body_params. rewrite move_fixed. reflexivity. Qed.

Lemma move_sharing n s d ms pl : share_param_lowers (move_function n s d ms) pl = pl.
Proof.
  assert (Empty : forall params, flight_param_lowers_acc params (map word_move ms) [] = []).
  { intro params. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  unfold share_param_lowers, shared_flights.
  rewrite Amd64MovesValid.move_no_setjmp.
  cbn [move_function fn_params fn_blocks move_insts moves b_insts fold_left app map
       flight_param_lowers_acc word_move direction].
  rewrite Empty. reflexivity.
Qed.

Definition move_tm := nm_add (TAtom "y") 2%nat patch_tm.
Definition move_cm := zmap_add_nat 2 L patch_cm.
Definition move_rev := TAtom "y" :: patch_rev.

Lemma move_numbers n s d ms :
  let f := move_function n s d ms in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (move_tm, move_cm, move_rev, 3%nat).
Proof.
  cbn zeta. rewrite move_params.
  cbn [move_function fn_blocks move_insts moves b_insts b_phis app map number_func_blocks
       number_block_insts number_inst_defs inst_temp_defs].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Fixpoint move_sites_at i ms :=
  match ms with
  | [] => []
  | m :: rest =>
      word_site i (direction m) (TAtom "p") (displacement m) (TAtom "y") ::
        move_sites_at (i + 1) rest
  end.

Definition move_instructions n ms :=
  EPlain 0 (PInst (move_check n)) :: move_sites_at 1 ms.

Definition move_eblocks n ms :=
  [mkEBlock (TAtom "entry") [] (move_instructions n ms) (EJumpPlain (PReturnVoid Registers))].

Lemma move_indices reads ms i acc :
  build_einsts_rev reads i (map PInst (map move_reuse ms)) acc =
  rev (move_sites_at i ms) ++ acc.
Proof.
  revert i acc. induction ms as [|m ms IH]; intros i acc; [reflexivity|].
  cbn [map move_sites_at rev]. rewrite <- app_assoc.
  destruct ms; [reflexivity|apply IH].
Qed.

Lemma move_selected n ms :
  allocated_blocks (move_plan n ms) = move_eblocks n ms.
Proof.
  assert (Indices : forall reads, build_einsts_rev reads 0 (move_pinsts n ms) [] =
    rev (move_instructions n ms)).
  { intro reads. unfold move_instructions, move_pinsts, move_fused.
    cbn [map rev]. rewrite <- (move_indices reads). now destruct ms. }
  unfold allocated_blocks.
  cbn [move_plan pl_blocks move_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite Indices. unfold rev'. rewrite <- !rev_alt, rev_involutive. reflexivity.
Qed.

(** ## The operands

    A load reads the pointer and defines the value. A
    store reads both temporaries in the opposite order
    from their definitions. The check reads only the
    pointer. *)

Definition read_value := mkRInst [0%nat] [2%nat] RCallNone.
Definition write_value := mkRInst [2%nat;0%nat] [] RCallNone.
Definition move_operand m :=
  match direction m with Read => read_value | Write => write_value end.
Definition move_operands ms := use_pointer :: map move_operand ms.
Definition move_rblocks ms := [mkRBlock 0 [] [] (move_operands ms) []].

Lemma numbered_moves i ms acc :
  einsts_to_r_acc move_tm (move_sites_at i ms) acc =
    rev acc ++ map move_operand ms.
Proof.
  revert i acc. induction ms as [|[[] z] ms IH]; intros i acc.
  - cbn [move_sites_at einsts_to_r_acc map]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
  - cbn [move_sites_at einsts_to_r_acc map]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
  - cbn [move_sites_at einsts_to_r_acc map]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem move_numbered n ms bm :
  eblocks_to_r_acc move_tm bm 0 (move_eblocks n ms) [] = move_rblocks ms.
Proof.
  cbn [eblocks_to_r_acc move_eblocks eb_insts move_instructions einsts_to_r_acc].
  rewrite numbered_moves. reflexivity.
Qed.
