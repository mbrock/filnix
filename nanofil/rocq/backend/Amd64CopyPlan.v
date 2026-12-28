(** We connect the result of [[frame]] allocation to the
    loop that goes to instruction selection. We derive
    the plan from IR validation and the immediate size
    supported by the native check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64WordMoves Amd64MovesFuse Amd64EmitReuse Amd64EmitOrder
  Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges Amd64PatchPlan Amd64MovesPlan
  Amd64EmitSort Amd64CopyLoop Amd64CopyEvidence Amd64CopyFuse
  Amd64CopyLive Amd64AllocatedTouches Amd64CopyTouches Amd64CopySlots.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition copy_frame :=
  mkFrame [KStorage PoolScalar 0; KStorage PoolScalar 1; KStorage PoolPointer 0;
           KShadow (TAtom "i"); KThread; KAux]
    [KLower (KStorage PoolPointer 0)]
    [(KTmp (TAtom "count"), KStorage PoolScalar 0);
     (KTmp (TAtom "i"), KStorage PoolScalar 0);
     (KTmp (TAtom "more"), KStorage PoolScalar 0);
     (KTmp (TAtom "next"), KStorage PoolScalar 1);
     (KTmp (TAtom "p"), KStorage PoolPointer 0);
     (KLower (KTmp (TAtom "p")), KLower (KStorage PoolPointer 0));
     (KTmp (TAtom "y"), KStorage PoolScalar 1)].

Definition copy_payload :=
  [KShadow (TAtom "i"); KTmp (TAtom "count"); KTmp (TAtom "i"); KTmp (TAtom "more");
   KTmp (TAtom "next"); KTmp (TAtom "p"); KTmp (TAtom "y")].

Lemma copy_layout n s d ms :
  frame_of [] copy_params (copy_fblocks n (moves s d ms)) Registers =
    Some (copy_frame,copy_payload,0).
Proof.
  unfold frame_of. fold (frame_temps copy_params (copy_fblocks n (moves s d ms))).
  rewrite copy_sorted. unfold temp_storage. rewrite copy_temp_slots.
  cbn [copy_fblocks copy_fused move_fused move_check flat_map fb_insts fb_phis app].
  rewrite flat_map_app. unfold moves.
  induction ms as [|[[] z] ms IH]; [reflexivity|exact IH|exact IH].
Qed.


Definition copy_object :=
  FastAndGeneric 2528 16 [Wf L (SrcData 0);Wf L (SrcAux 0);Wf L (SrcData 1)]
    (mkAdapterResult Registers AdVoid 8 [] [SrcData 0;SrcAux 0]).

Lemma copy_public n s d ms : public_object (copy_loop n s d ms) = Some copy_object.
Proof. unfold public_object. rewrite copy_fixed. reflexivity. Qed.

Definition copy_plan n ms :=
  mkPlan (TAtom "copy_loop") (TAtom "export") RVoid 2528 copy_frame Registers
    (fast_params copy_params) copy_payload (copy_pblocks n ms) copy_object 0 [].

Theorem copy_lower sy n s d ms :
  valid (loop_module n s d ms) = Some true -> n <= 2147483647 ->
  lower_function sy (copy_loop n s d ms) = Some (copy_plan n (moves s d ms)).
Proof.
  intros Valid Hi. destruct (copy_bounded _ _ _ _ Valid) as [Lo Good].
  unfold lower_function, body_params.
  rewrite (copy_fused_blocks n s d ms (conj Lo Hi) Good), copy_public, copy_fixed.
  rewrite copy_sites_empty.
  cbn [copy_loop fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P;L] = Some 2528).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change ([(P,TAtom "p");(L,TAtom "count")]) with copy_params.
  rewrite copy_layout,copy_pblocks_lower. reflexivity.
Qed.
