(** Each trip establishes the buffer permission once.
    The compiler can reuse it for every move through
    the end of the list. The instructions that follow
    prepare the counter and the branch. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64WordMoves Amd64EmitReuse Amd64MovesFuse Amd64CopyLoop.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_phi := b_phis (copy_trip 0 0 0 []).
Definition copy_branch := b_jump (copy_trip 0 0 0 []).
Definition to_loop := JGoto (To (TAtom "loop")).

Definition copy_fused n ms := move_fused n ms ++ map FPlain copy_count.
Definition copy_fblocks n ms :=
  [mkFBlock (TAtom "entry") [] [] to_loop;
   mkFBlock (TAtom "loop") copy_phi (copy_fused n ms) copy_branch;
   mkFBlock (TAtom "exit") [] [] JRetVoid].

Lemma count_fuses single : fuses_tail single copy_count (map FPlain copy_count).
Proof.
  intro acc.
  change (Some (rev' (rev (map FPlain copy_count) ++ acc)) =
    Some (rev acc ++ map FPlain copy_count)).
  unfold rev'. now rewrite <- rev_alt, rev_app_distr, rev_involutive.
Qed.

Lemma copy_ready n s d ms :
  prepared_insts (move_insts n s d ms ++ copy_count) =
    move_insts n s d ms ++ copy_count.
Proof.
  unfold move_insts, prepared_insts. rewrite !flat_map_app.
  pose proof (moves_prepared (moves s d ms)) as Same. unfold prepared_insts in Same.
  rewrite Same. reflexivity.
Qed.

Theorem copy_fused_blocks n s d ms :
  8 <= n <= 2147483647 -> Forall (fits_move n) (moves s d ms) ->
  fused_blocks (fn_params (copy_loop n s d ms)) (fn_blocks (copy_loop n s d ms)) =
    Some (copy_fblocks n (moves s d ms)).
Proof.
  intros Size Good. unfold fused_blocks.
  cbn [copy_loop copy_trip fn_params fn_blocks map prepared_block b_label b_insts b_phis b_jump all_some].
  rewrite copy_ready, (fuse_touch_then _ _ _ _ _ _ _ (count_fuses _) Size Good).
  reflexivity.
Qed.


(** ## The planned blocks

    A move adds one instruction to the plan. It
    leaves the block labels, the [[phi]] and the
    two targets of the conditional branch unchanged. *)

Definition copy_plan_body n ms := map PInst (copy_fused n ms).

Definition copy_pblocks n ms :=
  [mkPBlock (TAtom "entry") [] [] (PJump to_loop);
   mkPBlock (TAtom "loop") copy_phi (copy_plan_body n ms) (PJump copy_branch);
   mkPBlock (TAtom "exit") [] [] (PReturnVoid Registers)].

Lemma copy_pblocks_lower sy payload reads n ms :
  all_some (lower_block sy payload RVoid Registers reads) (copy_fblocks n ms) =
    Some (copy_pblocks n ms).
Proof.
  assert (Steps : all_some (lower_inst sy payload reads)
      (map move_reuse ms ++ map FPlain copy_count) =
      Some (map PInst (map move_reuse ms ++ map FPlain copy_count))).
  { induction ms as [|[[] z] ms IH]; [reflexivity| |].
    all: cbn [map app move_reuse all_some lower_inst]; now rewrite IH. }
  unfold lower_block.
  cbn [copy_fblocks all_some move_check lower_inst copy_fused move_fused app fb_insts].
  rewrite Steps. reflexivity.
Qed.

Lemma copy_fixed n s d ms : variadic_func (copy_loop n s d ms) = false.
Proof.
  unfold variadic_func.
  cbn [copy_loop copy_trip fn_ret fn_blocks b_insts move_insts moves app map existsb orb].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma copy_sites_empty n ms : setjmp_sites (copy_fblocks n ms) = [].
Proof.
  unfold setjmp_sites.
  cbn [copy_fblocks flat_map fb_insts copy_fused move_fused move_check app].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.
