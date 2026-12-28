(** The first instruction consumes a [[proof]] without
    touching memory. Fusion emits the check for it.
    Later loads and stores use the original pointer,
    even after a load redefines the value temporary. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64WordMoves Amd64EmitReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition move_check n := FFused (Check 0 n Write 1) (ATouch (AtValue patch_pointer)).
Definition move_reuse m :=
  FReused (word_access (direction m) (TAtom "p") (displacement m) (TAtom "y")).
Definition move_fused n ms := move_check n :: map move_reuse ms.
Definition move_blocks n ms := [mkFBlock (TAtom "entry") [] (move_fused n ms) JRetVoid].

Lemma move_disp n m :
  n <= 2147483647 -> fits_move n m ->
  -2147483648 <= displacement m <= 2147483647.
Proof. unfold fits_move. lia. Qed.

Lemma moves_prepared ms :
  prepared_insts (map word_move ms) = map word_move ms.
Proof.
  induction ms as [|[[] z] ms IH]; [reflexivity| |].
  all: unfold prepared_insts in *; cbn [map flat_map word_move direction app prepared_check]; now rewrite IH.
Qed.

Lemma move_step n m single rest :
  n <= 2147483647 -> fits_move n m ->
  fused_step single span_proof (word_move m) rest = Some (move_reuse m,false).
Proof.
  intros Size Good. destruct (move_disp _ _ Size Good) as [Lo Hi].
  destruct m as [[] d]; cbn [displacement] in *.
  all: unfold fused_step; cbn [word_move direction displacement reusable].
  all: change (nm_find (TAtom "span") (by_q span_proof)) with (Some patch_pointer); cbn beta iota;
    rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Hi); reflexivity.
Qed.

(** The move sequence can end a block or precede more
    instructions. Its last move leaves the same proof
    available to the following instructions. *)

Definition fuses_tail single rest tail :=
  forall acc, fused_insts single rest span_proof acc = Some (rev acc ++ tail).

Lemma fuse_moves_then n ms single acc rest tail :
  fuses_tail single rest tail ->
  n <= 2147483647 -> Forall (fits_move n) ms ->
  fused_insts single (map word_move ms ++ rest) span_proof acc =
    Some (rev acc ++ map move_reuse ms ++ tail).
Proof.
  intros After Size Good. revert acc. induction Good as [|m ms Fit Good IH]; intro acc.
  - exact (After acc).
  - cbn [map app fused_insts].
    assert (Kill : (match inst_def_first (word_move m) with
                    | Some d => proofs_kill d span_proof | None => span_proof
                    end) = span_proof) by now destruct m as [[] d].
    rewrite Kill, (move_step _ _ _ _ Size Fit).
    cbn [fst snd].
    destruct m as [[] d]; cbn [move_reuse direction word_access finst_defs fold_left
                               word_move].
    all: change (proofs_kill (TAtom "y") span_proof) with span_proof;
         rewrite IH; cbn [rev]; now rewrite <- app_assoc.
Qed.

Lemma fuse_touch_then n s d ms single rest tail :
  fuses_tail single rest tail ->
  8 <= n <= 2147483647 -> Forall (fits_move n) (moves s d ms) ->
  fused_insts single (move_insts n s d ms ++ rest) proofs_empty [] =
    Some (move_fused n (moves s d ms) ++ tail).
Proof.
  intros After [Lo Hi] Good.
  assert (First : fused_step single proofs_empty
    (Let (TAtom "span") A (Check 0 n Write 1) [patch_pointer])
    (Touch (TAtom "span") :: map word_move (moves s d ms) ++ rest) =
      Some (move_check n,true)).
  { unfold fused_step.
    cbn [reusable fused_inst emitted_check proven_access].
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)), (proj2 (Z.leb_le _ _) Hi). reflexivity. }
  cbn [move_insts app fused_insts inst_def_first inst_temp_defs].
  change (proofs_kill (TAtom "span") proofs_empty) with proofs_empty.
  unfold patch_pointer in First. rewrite First.
  exact (fuse_moves_then n _ single [move_check n] _ _ After Hi Good).
Qed.

Lemma fuses_empty single : fuses_tail single [] [].
Proof.
  intro acc. cbn [fused_insts]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
Qed.

Lemma fuse_moves n ms single acc :
  n <= 2147483647 -> Forall (fits_move n) ms ->
  fused_insts single (map word_move ms) span_proof acc =
    Some (rev acc ++ map move_reuse ms).
Proof.
  intros Size Good.
  pose proof (fuse_moves_then _ _ _ acc _ _ (fuses_empty single) Size Good) as All.
  now rewrite !app_nil_r in All.
Qed.

Lemma fuse_touch n s d ms single :
  8 <= n <= 2147483647 -> Forall (fits_move n) (moves s d ms) ->
  fused_insts single (move_insts n s d ms) proofs_empty [] =
    Some (move_fused n (moves s d ms)).
Proof.
  intros Size Good.
  pose proof (fuse_touch_then _ _ _ _ _ _ _ (fuses_empty single) Size Good) as All.
  now rewrite !app_nil_r in All.
Qed.

Theorem moves_fused n s d ms :
  8 <= n <= 2147483647 -> Forall (fits_move n) (moves s d ms) ->
  fused_blocks (fn_params (move_function n s d ms)) (fn_blocks (move_function n s d ms)) =
    Some (move_blocks n (moves s d ms)).
Proof.
  intros Size Good.
  assert (Ready : prepared_insts (move_insts n s d ms) = move_insts n s d ms).
  { unfold move_insts, prepared_insts. rewrite flat_map_app.
    pose proof (moves_prepared (moves s d ms)) as Same. unfold prepared_insts in Same.
    rewrite Same. reflexivity. }
  unfold fused_blocks. cbn [move_function fn_params fn_blocks map prepared_block
                           b_label b_insts b_phis b_jump all_some].
  rewrite Ready, (fuse_touch _ _ _ _ _ Size Good). reflexivity.
Qed.

(** ## The plan

    The fused guard precedes the reused accesses in the plan.
    The moves need no auxiliary calls. They also leave the
    parameter list and return convention unchanged. *)

Definition move_pinsts n ms := map PInst (move_fused n ms).
Definition move_pblocks n ms :=
  [mkPBlock (TAtom "entry") [] (move_pinsts n ms) (PReturnVoid Registers)].

Lemma move_pblocks_lower sy payload reads n ms :
  all_some (lower_block sy payload RVoid Registers reads) (move_blocks n ms) =
  Some (move_pblocks n ms).
Proof.
  assert (Steps : all_some (lower_inst sy payload reads) (map move_reuse ms) =
                    Some (map PInst (map move_reuse ms))).
  { induction ms as [|[[] z] ms IH]; [reflexivity| |].
    all: cbn [map move_reuse all_some lower_inst]; now rewrite IH. }
  unfold lower_block. cbn [move_blocks all_some move_check lower_inst move_fused fb_insts].
  rewrite Steps. reflexivity.
Qed.

Lemma move_fixed n s d ms :
  variadic_func (move_function n s d ms) = false.
Proof.
  unfold variadic_func. cbn [move_function fn_ret fn_blocks b_insts move_insts moves app
                              map existsb orb].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.

Lemma move_sites_empty n ms : setjmp_sites (move_blocks n ms) = [].
Proof.
  unfold setjmp_sites. cbn [move_blocks flat_map fb_insts move_fused move_check app].
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.
