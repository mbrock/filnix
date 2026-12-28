(** The patch function has a pointer parameter and no
    other temporary that needs storage. We derive the
    exact frame and plan that the ordinary backend builds.
    Neither the number of stores nor their offsets affect
    the frame. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64AllocatedFrame Amd64EmitRanges.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma patch_temps n x fs : frame_temps patch_params (patch_blocks n x fs) = [(TAtom "p",P)].
Proof.
  unfold frame_temps.
  cbn [patch_blocks patch_params map flat_map patch_fused patch_check
       fb_phis fb_insts finst_defs fst snd app].
  induction fs; [reflexivity|assumption].
Qed.

Definition patch_frame :=
  mkFrame [KStorage PoolPointer 0; KThread; KAux] [KLower (KStorage PoolPointer 0)]
    [(KTmp (TAtom "p"), KStorage PoolPointer 0);
     (KLower (KTmp (TAtom "p")), KLower (KStorage PoolPointer 0))].

Definition patch_payload := [KTmp (TAtom "p")].

Lemma patch_layout n x fs :
  frame_of [] patch_params (patch_blocks n x fs) Registers =
    Some (patch_frame,patch_payload,0).
Proof.
  destruct (returning_liveness (TAtom "entry") [] (patch_fused n x fs) JRetVoid eq_refl)
    as (lin & lout & Live).
  pose proof (one_pointer_slot _ _ _ _ _ Live (patch_temps n x fs)) as Slot.
  fold (patch_blocks n x fs) in Slot.
  unfold frame_of. fold (frame_temps patch_params (patch_blocks n x fs)).
  rewrite patch_temps. unfold temp_storage.
  change (sort temp_compare [(TAtom "p", P)]) with [(TAtom "p", P)].
  setoid_rewrite Slot.

  cbn [patch_blocks patch_fused patch_check flat_map fb_insts fb_phis app].
  clear Live Slot. induction fs; [reflexivity|assumption].
Qed.

Definition patch_object :=
  FastAndGeneric 1065 8 [Wf L (SrcData 0); Wf L (SrcAux 0)]
    (mkAdapterResult Registers AdVoid 8 [] [SrcData 0; SrcAux 0]).

Lemma patch_public n x fs : public_object (patch_function n x fs) = Some patch_object.
Proof.
  unfold public_object. rewrite patch_fixed. reflexivity.
Qed.

Definition patch_plan n x fs :=
  mkPlan (TAtom "patch") (TAtom "export") RVoid 1065 patch_frame Registers
    (fast_params patch_params) patch_payload (patch_pblocks n x fs) patch_object 0 [].

Theorem patch_lower sy n x fs :
  valid (patch_module n x fs) = Some true -> n <= 2147483647 ->
  lower_function sy (patch_function n x fs) = Some (patch_plan n x fs).
Proof.
  intros Valid Hi. destruct (patch_bounds _ _ _ Valid) as [Lo Good].
  unfold lower_function, body_params.
  rewrite (patch_fused_blocks n x fs (conj Lo Hi) Good), patch_public, patch_fixed.
  rewrite patch_sites_empty.
  cbn [patch_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params. rewrite patch_layout.
  rewrite patch_pblocks_lower. reflexivity.
Qed.
