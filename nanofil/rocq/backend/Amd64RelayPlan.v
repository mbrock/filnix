(** We prove the frame layout for any list of
    destination addresses. The derived pointer
    overlaps the lifetime of the argument, so the
    plan gives it another pointer slot. The loaded
    word can share a scalar slot with the decremented
    count. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse Amd64CopyLive
  Amd64Overlay Amd64OverlayValid Amd64TwinWords Amd64Relay Amd64RelayFuse Amd64RelayLive
  Amd64AllocatedTouches Amd64CopyTouches Amd64RelayTouches Amd64CopySlots Amd64CopyPlan.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_ranges q last :=
  [mkRange 0 2 PoolScalar (TAtom "count");
   mkRange 0 (q+2) PoolPointer (TAtom "p");
   mkRange 3 q PoolScalar (TAtom "i");
   mkRange 4 (q-1) PoolScalar (TAtom "y");
   mkRange 5 last PoolPointer (TAtom "a");
   mkRange q (q+2) PoolScalar (TAtom "next");
   mkRange (q+1) (q+2) PoolScalar (TAtom "more")].

Lemma ordered_relay q last :
  7 <= q -> strict_order range_compare (relay_ranges q last).
Proof.
  intro Later. unfold relay_ranges.
  cbn [strict_order]. repeat constructor.
  all: unfold range_compare; cbn [rg_start rg_stop rg_pool rg_name].
  all: repeat rewrite Z.compare_refl.
  all: repeat match goal with
    | |- context[Z.compare ?x ?y] =>
      first [rewrite (proj2 (Z.compare_lt_iff x y) ltac:(lia))
            |rewrite (proj2 (Z.compare_gt_iff x y) ltac:(lia))]
    end; reflexivity.
Qed.

Lemma relay_temp_ranges d side ws :
  exists last, temp_ranges copy_params (relay_fblocks d side ws) relay_temps =
    Some (relay_ranges (past_stores 7 ws) last).
Proof.
  pose proof (relay_endpoints d side ws) as Points.
  cbn zeta in Points. unfold endpoints in Points.
  destruct Points as (last & _ & [A0 A1] & [Count0 Count1] & [I0 I1] & [More0 More1] &
    [Next0 Next1] & [P0 P1] & [Y0 Y1]).
  exists last.
  unfold temp_ranges. rewrite relay_liveness. cbn [relay_temps copy_temps all_some fst snd].
  fold (touch_log copy_params (relay_fblocks d side ws) (fst copy_live) (snd copy_live)).
  fold (relay_log d side ws).
  rewrite A0,A1,Count0,Count1,I0,I1,More0,More1,Next0,Next1,P0,P1,Y0,Y1.
  cbn [class_pool]. f_equal. apply sort_support.
  - apply ordered_relay. unfold past_stores. lia.
  - intros r Seen. cbn [In relay_ranges] in *. tauto.
  - intros r Seen. cbn [In relay_ranges] in *. tauto.
Qed.

Definition relay_slots :=
  mkSlots ((TAtom "a",(PoolPointer,1)) :: sl_aliases copy_slots) 2 2 0.

Lemma place_relay q last :
  7 <= q -> allocate (relay_ranges q last) = relay_slots.
Proof.
  intro Later. unfold allocate, relay_ranges.
  cbn [fold_left rg_start rg_stop rg_pool rg_name fst snd reuse_slot].
  change (2 <? 3) with true.
  cbn [fst snd reuse_slot].
  rewrite (proj2 (Z.ltb_ge q 4) ltac:(lia)).
  cbn [fst snd reuse_slot].
  rewrite (proj2 (Z.ltb_ge (q+2) 5) ltac:(lia)).
  cbn [fst snd reuse_slot].
  rewrite Z.ltb_irrefl, (proj2 (Z.ltb_lt (q-1) q) ltac:(lia)).
  cbn [fst snd reuse_slot].
  rewrite (proj2 (Z.ltb_lt q (q+1)) ltac:(lia)). reflexivity.
Qed.

(** ## The compiler's plan

    Two pointer slots also give the plan room for
    two lower bounds. The allocated emitter will
    notice that both bounds come from the same
    parameter and share one of these slots. *)

Definition relay_frame :=
  mkFrame [KStorage PoolScalar 0; KStorage PoolScalar 1; KStorage PoolPointer 0;
           KStorage PoolPointer 1; KShadow (TAtom "i"); KThread; KAux]
    [KLower (KStorage PoolPointer 0); KLower (KStorage PoolPointer 1)]
    ((KTmp (TAtom "a"), KStorage PoolPointer 1) ::
     (KLower (KTmp (TAtom "a")), KLower (KStorage PoolPointer 1)) ::
     fr_aliases copy_frame).

Definition relay_payload :=
  [KShadow (TAtom "i"); KTmp (TAtom "a"); KTmp (TAtom "count"); KTmp (TAtom "i");
   KTmp (TAtom "more"); KTmp (TAtom "next"); KTmp (TAtom "p"); KTmp (TAtom "y")].

Lemma relay_layout d side ws :
  frame_of [] copy_params (relay_fblocks d side ws) Registers =
    Some (relay_frame,relay_payload,0).
Proof.
  unfold frame_of. fold (frame_temps copy_params (relay_fblocks d side ws)).
  rewrite relay_temps_sorted. unfold temp_storage, temp_slots.
  destruct (relay_temp_ranges d side ws) as [last Ranges].
  rewrite Ranges, place_relay by (unfold past_stores; lia).
  cbn [relay_fblocks relay_fused flat_map fb_insts fb_phis app].
  rewrite flat_map_app, mapped_empty; reflexivity.
Qed.

Lemma relay_public d ws : public_object (relay_program d ws) = Some copy_object.
Proof. unfold public_object. rewrite relay_fixed. reflexivity. Qed.

Definition relay_plan d side ws :=
  mkPlan (TAtom "copy_loop") (TAtom "export") RVoid 2528 relay_frame Registers
    (fast_params copy_params) relay_payload (relay_pblocks d side ws) copy_object 0 [].

Theorem relay_lower sy d ws :
  lower_function sy (relay_program d ws) = Some (relay_plan d (relay_side d) ws).
Proof.
  unfold lower_function, body_params.
  rewrite (fused_relay d ws), relay_public, relay_fixed, relay_empty_sites.
  cbn [relay_program relay_loop fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P;L] = Some 2528).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change ([(P,TAtom "p");(L,TAtom "count")]) with copy_params.
  rewrite relay_layout,relay_blocks_lower. reflexivity.
Qed.
