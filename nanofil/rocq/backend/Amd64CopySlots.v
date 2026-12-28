(** The initial count, loop counter and branch condition
    can use the same scalar frame slot at different times.
    The value being copied and the updated count share a
    second slot. We prove that the compiler makes these
    choices regardless of the length of the loop body. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse
  Amd64CopyLive Amd64AllocatedTouches Amd64CopyTouches.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_ranges q :=
  [mkRange 0 2 PoolScalar (TAtom "count");
   mkRange 0 (q+2) PoolPointer (TAtom "p");
   mkRange 3 q PoolScalar (TAtom "i");
   mkRange 5 (q-1) PoolScalar (TAtom "y");
   mkRange q (q+2) PoolScalar (TAtom "next");
   mkRange (q+1) (q+2) PoolScalar (TAtom "more")].

Lemma ranges_in_order q :
  7 <= q -> strict_order range_compare (copy_ranges q).
Proof.
  intro Later. unfold copy_ranges.
  cbn [strict_order]. repeat constructor.
  all: unfold range_compare; cbn [rg_start rg_stop rg_pool rg_name].
  all: repeat rewrite Z.compare_refl.
  all: repeat match goal with
    | |- context[Z.compare ?x ?y] =>
      first [rewrite (proj2 (Z.compare_lt_iff x y) ltac:(lia))
            |rewrite (proj2 (Z.compare_gt_iff x y) ltac:(lia))]
    end; reflexivity.
Qed.

Lemma copy_temp_ranges n s d ms :
  temp_ranges copy_params (copy_fblocks n (moves s d ms)) copy_temps =
    Some (copy_ranges (after_moves 7 ms)).
Proof.
  pose proof (copy_endpoints n s d ms) as Points.
  cbn zeta in Points. unfold endpoints in Points.
  destruct Points as ([Count0 Count1] & [I0 I1] & [More0 More1] &
    [Next0 Next1] & [P0 P1] & [Y0 Y1]).
  unfold temp_ranges. rewrite copy_liveness. cbn [copy_temps all_some fst snd].
  fold (touch_log copy_params (copy_fblocks n (moves s d ms)) (fst copy_live) (snd copy_live)).
  fold (copy_log n s d ms).
  rewrite Count0,Count1,I0,I1,More0,More1,Next0,Next1,P0,P1,Y0,Y1.
  cbn [class_pool]. f_equal. apply sort_support.
  - apply ranges_in_order. unfold after_moves. lia.
  - intros r Seen. cbn [In copy_ranges] in *. tauto.
  - intros r Seen. cbn [In copy_ranges] in *. tauto.
Qed.


Definition copy_slots :=
  mkSlots [(TAtom "count",(PoolScalar,0));(TAtom "i",(PoolScalar,0));
           (TAtom "more",(PoolScalar,0));(TAtom "next",(PoolScalar,1));
           (TAtom "p",(PoolPointer,0));(TAtom "y",(PoolScalar,1))] 2 1 0.

Lemma reuse_copy_slots q :
  7 <= q -> allocate (copy_ranges q) = copy_slots.
Proof.
  intro Later. unfold allocate, copy_ranges.
  cbn [fold_left rg_start rg_stop rg_pool rg_name fst snd reuse_slot].
  change (2 <? 3) with true.
  cbn [fst snd reuse_slot].
  rewrite (proj2 (Z.ltb_ge q 5) ltac:(lia)).
  cbn [fst snd reuse_slot].
  rewrite Z.ltb_irrefl, (proj2 (Z.ltb_lt (q-1) q) ltac:(lia)).
  cbn [fst snd reuse_slot].
  rewrite (proj2 (Z.ltb_lt q (q+1)) ltac:(lia)). reflexivity.
Qed.

Theorem copy_temp_slots n s d ms :
  temp_slots copy_params (copy_fblocks n (moves s d ms)) copy_temps = Some copy_slots.
Proof.
  unfold temp_slots. rewrite copy_temp_ranges.
  rewrite reuse_copy_slots by (unfold after_moves; lia). reflexivity.
Qed.
