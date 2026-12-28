(** The fast path contains no call for which the
    runtime needs the current frame. The emitter can
    omit the frame link there. Each failure handler
    must still install it before calling the reporter. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand
  Amd64AllocatedChoice Amd64TwinLayout Amd64WriteChecks Amd64WriteFuse Amd64WritePlan
  Amd64WriteBlocks Amd64WriteNumbers Amd64WriteClasses
  Amd64WriteLayout Amd64TwinBody Amd64EmitReuse Amd64EmitListing Amd64TwinCode Amd64WriteBody.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition write_body sy framed form x d y n m steps :=
  twin_label :: write_payload form x d y n m steps ++ twin_return sy framed form.

Lemma selected_write_lines sy framed cls x d y n m steps :
  -2147483648 <= d <= 2147483647 ->
  let form := write_form steps in
  reblocks_lines_acc (write_rc sy framed form cls) (write_eblocks x d y n m steps) [] =
    write_body sy framed form x d y n m steps.
Proof.
  intros Fits form. unfold write_eblocks. rewrite emitted_cons.
  change (reblocks_lines_acc _ [] []) with (@nil line).
  rewrite app_nil_r. unfold emitted_block.
  cbn [eb_label eb_insts eb_jump]. rewrite Amd64Survives.instruction_lines.
  unfold form. rewrite (write_body_lines _ _ _ _ _ _ _ _ _ _ Fits).
  unfold write_body. cbn [app rev]. fold form.
  cbn [write_rc using_classes twin_rc rc_cx]. rewrite twin_block_label. reflexivity.
Qed.

Lemma no_later_calls form steps :
  lines_reach_safepoint (flat_map (repeated_lines form) steps) = false.
Proof.
  unfold lines_reach_safepoint. induction steps as [|[again [to v]] steps IH]; [reflexivity|].
  cbn [flat_map]. rewrite existsb_app, IH, orb_false_r.
  unfold repeated_lines, twin_lines. cbn [fresh write snd].
  now destruct again, (choose_store v).
Qed.

Lemma write_no_calls sy framed form x d y n m steps :
  lines_reach_safepoint (write_body sy framed form x d y n m steps) = false.
Proof.
  pose proof (no_later_calls form steps) as Tail.
  assert (Exit : lines_reach_safepoint (twin_return sy framed form) = false)
    by now destruct form as [| |[]], framed.
  unfold write_body, write_payload, lines_reach_safepoint in *.
  cbn [existsb]. rewrite !existsb_app, Exit, Tail.
  unfold second_address. destruct (d =? 0), (choose_store x), (choose_store y), form; reflexivity.
Qed.

Theorem write_context sy x d y n m a b steps :
  -2147483648 <= d <= 2147483647 ->
  exists cls, pointer_classes cls /\
    allocated_context sy (write_function x d y n m a b steps) (write_plan x d y n m steps) =
      Some (write_rc sy false (write_form steps) cls).
Proof.
  intro Fits.
  destruct (before_call_scan sy x d y n m a b steps) as (cls & Classes & Result).
  exists cls. split; [exact Classes|].
  cbn zeta in Result. now rewrite (selected_write_lines _ _ _ _ _ _ _ _ _ Fits), write_no_calls in Result.
Qed.

Theorem write_contract sy x d y n m a b steps :
  -2147483648 <= d <= 2147483647 -> 8 <= n <= 2147483647 -> 8 <= m <= 2147483647 ->
  function_interface sy (write_function x d y n m a b steps) =
    Some (twin_interface (write_form steps)).
Proof.
  intros Fits First Second.
  destruct (write_context sy x d y n m a b steps Fits) as (cls & Classes & Ctx).
  unfold function_interface, selected_emitter.
  rewrite (write_lower _ _ _ _ _ _ _ _ _ First Second), writes_no_jump, Ctx.
  destruct (write_form steps) as [| |[]]; reflexivity.
Qed.
