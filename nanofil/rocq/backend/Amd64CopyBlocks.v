(** The comparison has only one reader, the branch.
    The preceding subtraction has two readers because
    the [[phi]] uses its result on the backedge. The
    register allocator combines the comparison with
    the branch and keeps the subtraction in the body. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64PatchFuse Amd64PatchBlocks Amd64EmitReuse Amd64WordMoves
  Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64CopyLoop
  Amd64CopyFuse Amd64CopyLive Amd64CopyPlan Amd64CopyTouches.
From Nanofil Require Import IRNotation.
From Backend Require Amd64CopyValid.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma copy_args n s d ms : body_params (copy_loop n s d ms) = copy_params.
Proof. unfold body_params. rewrite copy_fixed. reflexivity. Qed.

Lemma copy_sharing n s d ms pl : share_param_lowers (copy_loop n s d ms) pl = pl.
Proof.
  assert (Empty : forall params,
    flight_param_lowers_acc params (map word_move ms ++ copy_count) [] = []).
  { intro params. induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH]. }
  unfold share_param_lowers, shared_flights.
  rewrite Amd64CopyValid.copy_no_jump.
  cbn [copy_loop copy_trip fn_params fn_blocks move_insts moves b_insts fold_left app map
       flight_param_lowers_acc word_move direction].
  rewrite Empty. reflexivity.
Qed.

Definition copy_numbering :=
  let f := copy_loop 8 0 0 [] in
  number_func_blocks (fn_blocks f)
    (number_params copy_params (nm_empty, ZMap.empty class, [], O)).
Definition copy_tm := fst (fst (fst copy_numbering)).
Definition copy_cm := snd (fst (fst copy_numbering)).
Definition copy_rev := snd (fst copy_numbering).

Lemma copy_numbers n s d ms :
  let f := copy_loop n s d ms in
  number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) =
      (copy_tm, copy_cm, copy_rev, 7%nat).
Proof.
  cbn zeta. rewrite copy_args.
  cbn [copy_loop copy_trip fn_blocks move_insts moves b_insts b_phis app map number_func_blocks
       number_block_insts number_inst_defs inst_temp_defs].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.


Lemma copy_tail_reads ms acc :
  nm_find (TAtom "next") acc = Some 1 ->
  nm_find (TAtom "more") acc = None ->
  let r := count_pinsts_reads (map PInst (map move_reuse ms ++ map FPlain copy_count)) acc in
  nm_find (TAtom "next") r = Some 2 /\ nm_find (TAtom "more") r = None.
Proof.
  revert acc. induction ms as [|[[] z] ms IH]; intros acc Next More.
  - change (nm_find (TAtom "next")
        (bump_name_count (bump_name_count acc (TAtom "i")) (TAtom "next")) = Some 2 /\
      nm_find (TAtom "more")
        (bump_name_count (bump_name_count acc (TAtom "i")) (TAtom "next")) = None).
    unfold bump_name_count. rewrite !nm_find_add. now rewrite Next, More.
  - apply IH.
    + change (nm_find (TAtom "next") (bump_name_count acc (TAtom "p")) = Some 1).
      unfold bump_name_count. now rewrite nm_find_add, Next.
    + change (nm_find (TAtom "more") (bump_name_count acc (TAtom "p")) = None).
      unfold bump_name_count. now rewrite nm_find_add, More.
  - apply IH.
    + change (nm_find (TAtom "next")
        (bump_name_count (bump_name_count acc (TAtom "y")) (TAtom "p")) = Some 1).
      unfold bump_name_count. now rewrite !nm_find_add, Next.
    + change (nm_find (TAtom "more")
        (bump_name_count (bump_name_count acc (TAtom "y")) (TAtom "p")) = None).
      unfold bump_name_count. now rewrite !nm_find_add, More.
Qed.

Lemma copy_reads n ms :
  let reads := plan_read_counts_acc (copy_pblocks n ms) nm_empty in
  name_reads (TAtom "next") reads = 2 /\ name_reads (TAtom "more") reads = 1.
Proof.
  cbn [plan_read_counts_acc copy_pblocks copy_plan_body pb_insts pb_jump pb_phis
       copy_fused move_fused app map count_pinsts_reads bump_names_count pjump_uses].

  match goal with
  | |- context [count_pinsts_reads _ ?acc] =>
      destruct (copy_tail_reads ms acc eq_refl eq_refl) as [Next More]
  end.
  match goal with
  | |- context [count_pinsts_reads ?ps ?acc] =>
      remember (count_pinsts_reads ps acc) as r in *
  end.
  change (jump_uses copy_branch) with [TAtom "more"].
  cbn [count_phis_reads bump_names_count].
  unfold name_reads, bump_name_count. rewrite !nm_find_add, Next, More.
  split; reflexivity.
Qed.


(** ## The selected instructions

    Every word transfer occupies a single site.
    The index of the subtraction follows the last
    transfer. The conditional jump takes its operands
    from the comparison. *)

Definition copy_sub i := EPlain i (PInst (FPlain ir{ %"next" : L = Sub %"i", #1 })).
Definition copy_cmp i := EPlain i (PInst (FPlain ir{ %"more" : W = (Cmp Ne L) %"next", #0 })).
Definition copy_jump := EJumpCmp Ne L (Tmp (TAtom "next")) (Const 0)
  (Poll (TAtom "loop")) (To (TAtom "exit")).

Lemma copy_indices reads ms i acc :
  let j := after_moves i ms in
  build_einsts_rev reads i (map PInst (map move_reuse ms ++ map FPlain copy_count)) acc =
    copy_cmp (j+1) :: copy_sub j :: rev (move_sites_at i ms) ++ acc.
Proof.
  revert i acc. induction ms as [|m ms IH]; intros i acc.
  - unfold after_moves. rewrite Z.add_0_r. reflexivity.
  - cbn [map move_sites_at rev]. rewrite <- app_assoc.
    replace (after_moves i (m :: ms)) with (after_moves (i+1) ms)
      by (unfold after_moves; cbn [List.length]; lia).
    destruct ms; [apply IH|apply IH].
Qed.

Definition copy_instructions n ms :=
  move_instructions n ms ++ [copy_sub (after_moves 1 ms)].
Definition copy_eblocks n ms :=
  [mkEBlock (TAtom "entry") [] [] (EJumpPlain (PJump to_loop));
   mkEBlock (TAtom "loop") copy_phi (copy_instructions n ms) copy_jump;
   mkEBlock (TAtom "exit") [] [] (EJumpPlain (PReturnVoid Registers))].

Lemma copy_selected n ms :
  allocated_blocks (copy_plan n ms) = copy_eblocks n ms.
Proof.
  assert (Indices : forall reads, build_einsts_rev reads 0 (copy_plan_body n ms) [] =
    copy_cmp (after_moves 1 ms + 1) :: copy_sub (after_moves 1 ms) :: rev (move_instructions n ms)).
  { intro reads. unfold copy_plan_body, copy_fused, move_instructions, move_fused.
    cbn [app map rev]. rewrite <- (copy_indices reads ms 1). now destruct ms. }
  unfold allocated_blocks.
  cbn [copy_plan pl_blocks].
  pose proof (copy_reads n ms) as [Twice Once].
  remember (plan_read_counts_acc (copy_pblocks n ms) nm_empty) as reads.
  cbn [copy_pblocks build_eblocks_acc].
  unfold build_eblock. cbn [pb_jump pb_label pb_insts pb_phis].
  rewrite Indices.

  cbn [copy_branch b_jump copy_trip copy_sub copy_cmp to_loop build_einsts_rev].
  rewrite Twice, Once.
  unfold rev'. rewrite <- !rev_alt.
  cbn [rev]. rewrite rev_involutive. reflexivity.
Qed.

Definition copy_operand m :=
  match direction m with
  | Read => mkRInst [0%nat] [4%nat] RCallNone
  | Write => mkRInst [4%nat;0%nat] [] RCallNone
  end.

Definition decrement := mkRInst [2%nat] [5%nat] RCallNone.
Definition copy_operands ms := use_pointer :: map copy_operand ms ++ [decrement].

Definition copy_rblocks ms :=
  [mkRBlock 0 [(1%nat,false)] [] [] [];
   mkRBlock 1 [(1%nat,true);(2%nat,false)]
     [(2%nat,[(0%nat,Some 1%nat);(1%nat,Some 5%nat)])] (copy_operands ms) [5%nat];
   mkRBlock 2 [] [] [] []].

Lemma copy_numbered_moves i ms tail acc :
  einsts_to_r_acc copy_tm (move_sites_at i ms ++ [copy_sub tail]) acc =
    rev acc ++ map copy_operand ms ++ [decrement].
Proof.
  revert i acc. induction ms as [|[[] z] ms IH]; intros i acc.
  - cbn [move_sites_at einsts_to_r_acc map app]. unfold rev'. now rewrite <- rev_alt.
  - cbn [move_sites_at einsts_to_r_acc map app]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
  - cbn [move_sites_at einsts_to_r_acc map app]. rewrite IH.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem copy_numbered n ms :
  let ebs := copy_eblocks n ms in
  eblocks_to_r_acc copy_tm (number_eblocks_labels ebs O nm_empty) 0 ebs [] = copy_rblocks ms.
Proof.
  cbn [eblocks_to_r_acc copy_eblocks eb_insts copy_instructions move_instructions
    app einsts_to_r_acc].
  rewrite copy_numbered_moves. reflexivity.
Qed.
