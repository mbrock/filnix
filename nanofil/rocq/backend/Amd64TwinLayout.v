(** The addition can happen in the scratch register,
    in the argument register or in a distinct register.
    We use these cases to describe the actual register
    map and stack layout at the emitter. The last case
    records which pointer has priority. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Inductive address_form :=
| InlineAddress
| InPlace
| Separate (first : destination).

Definition addresses side ws :=
  if combines side ws then InlineAddress
  else if can_share ws then InPlace else Separate (priority ws).

Definition representative form :=
  match form with
  | InlineAddress => home_pointer
  | InPlace => assigned Base true
  | Separate first => assigned first false
  end.

Definition twin_base :=
  entry_plan (twin_function 0 0 0 None []) (twin_plan 0 0 0 None []).

Definition twin_built form :=
  build_rctx twin_base (rev' twin_rev) twin_cm (representative form).

Definition twin_cx form := rc_cx (twin_built form).

Definition twin_rc sy framed form :=
  let built := twin_built form in
  mkRCtx (twin_cx form) (rc_reg built) (rc_class built) (rc_saves built) framed sy.

Lemma build_twin x d y side ws :
  build_rctx (entry_plan (twin_function x d y side ws) (twin_plan x d y side ws))
    (rev' twin_rev) twin_cm (chosen side ws) = twin_built (addresses side ws).
Proof.
  unfold entry_plan, share_param_lowers. rewrite twin_shared.
  unfold chosen, twin_homes, addresses.
  destruct (combines side ws), (can_share ws), (priority ws); reflexivity.
Qed.


(** ## The saved lower word

    A pointer with no register still occupies a plain
    slot in the frame planner. Even when the emitter
    folds the addition into the guard, this slot shifts
    the saved lower word and increases the frame size. *)

Definition saved_lower form : Z :=
  match form with InlineAddress => -40 | _ => -32 end.

Definition twin_bounds form :=
  match form with InlineAddress => CallBounds 88 [RCX] | _ => patch_bounds_abi end.

Definition twin_interface form := Interface (twin_bounds form) patch_entry (twin_cx form).

Lemma twin_from_plan x d y side ws form :
  from_plan (twin_plan x d y side ws) (twin_cx form) = twin_interface form.
Proof. now destruct form as [| |[]]. Qed.

(** When one address register suffices, it holds the
    argument before the addition. After the second guard
    it can hold the argument or the derived address. The
    following predicate distinguishes these two cases. *)

Definition retained form to :=
  match form with
  | InlineAddress => to = Base
  | InPlace => to = Derived
  | Separate _ => True
  end.

Definition address_home form to :=
  match form with
  | Separate first => address_register first false to
  | _ => HR10
  end.

Definition retained_store form (w : write_to) := retained form (fst w).

Lemma only_original ws :
  uses_of Derived ws = 0 ->
  Forall (fun w : write_to => fst w = Base) ws.
Proof.
  induction ws as [|[[|] x] ws IH]; [constructor| |].
  - cbn [uses_of]. intro Same. constructor; [reflexivity|now apply IH].
  - cbn [uses_of]. pose proof (uses_nonnegative Derived ws). lia.
Qed.

Lemma stores_retained side ws :
  Forall (retained_store (addresses side ws)) ws.
Proof.
  unfold addresses. destruct (combines side ws) eqn:Test.
  - exact (only_original _ (combined_uses _ _ Test)).
  - destruct (can_share ws) eqn:Shared.
    + exact (proj1 (shares_iff _) Shared).
    + apply Forall_forall. intros. exact I.
Qed.

Definition fits_form form side : Prop := form = InlineAddress -> side = @None bound.

Lemma consistent side ws : fits_form (addresses side ws) side.
Proof.
  unfold fits_form, addresses. destruct side; [|reflexivity].
  cbn [combines]. destruct (can_share ws); discriminate.
Qed.


Lemma displacement_immediate d :
  -2147483648 <= d <= 2147483647 -> integer_immediate false d = Some d.
Proof.
  intro Range.
  pose proof (literal_delta d ltac:(lia)) as Same.
  change (Some (if two63 <=? d mod two64 then d mod two64 - two64 else d mod two64) =
          Some d) in Same.
  injection Same as Signed.
  unfold integer_immediate. rewrite Z.geb_leb, Signed.
  assert (Fits : (-two31 <=? d) && (d <=? two31 - 1) = true).
  { rewrite andb_true_iff, !Z.leb_le. exact Range. }
  now rewrite Fits.
Qed.
