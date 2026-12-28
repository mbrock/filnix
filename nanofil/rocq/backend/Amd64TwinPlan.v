(** The first store and pointer addition already require
    two pointer slots. The remaining stores use those
    pointers without defining any new temporaries, so the
    frame stays the same however many stores follow. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan Fuse Abi Amd64Patch Amd64PatchFuse
  Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame Amd64PatchPlan
  Amd64TwinWords Amd64TwinFuse Amd64Access.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma twin_layout x d y side ws :
  frame_of [] patch_params (twin_fblocks x d y side ws) Registers =
    Some (over_frame,over_payload,0).
Proof.
  apply (derived_layout 8 x d (twin_guard side y :: map twin_reuse ws)).
  constructor; [now split|]. induction ws; constructor; [now split|assumption].
Qed.

Definition twin_plan x d y side ws :=
  mkPlan (TAtom "patch") (TAtom "export") RVoid 1065 over_frame Registers
    (fast_params patch_params) over_payload (twin_pblocks x d y side ws) patch_object 0 [].

Lemma twin_public x d y side ws :
  public_object (twin_function x d y side ws) = Some patch_object.
Proof. unfold public_object. rewrite twin_fixed. reflexivity. Qed.

Theorem twin_lower sy x d y side ws :
  lower_function sy (twin_function x d y side ws) = Some (twin_plan x d y side ws).
Proof.
  unfold lower_function, body_params.
  rewrite (twin_fused_blocks x d y side ws), twin_public, twin_fixed, twin_sites_empty.
  cbn [twin_function fn_params fn_ret map fst return_protocol].
  rewrite (eq_refl : signature RVoid [P] = Some 1065).
  rewrite (eq_refl : return_protocol RVoid = Some Registers).
  change [(P,TAtom "p")] with patch_params. rewrite twin_layout, twin_pblocks_lower.
  reflexivity.
Qed.
