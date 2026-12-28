(** The emitter shares a failure handler between checks
    of the same size, rights and alignment. We show that
    each check in the plan gets a handler even when the
    optimizer widened a check or the function has many
    later checks of the same kind. *)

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
  Amd64WriteLayout Amd64TwinBody Amd64EmitReuse Amd64TwinCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma kinds_equal a b : kind_eqb a b = true -> a = b.
Proof.
  destruct a as [n w al], b as [m v av]. unfold kind_eqb.
  cbn [ck_size ck_write ck_align]. rewrite !andb_true_iff, !Z.eqb_eq.
  intros [[Size Write] Align]. subst. now destruct w,v.
Qed.

Lemma kinds_inserted k x ks : In k (kind_insert x ks) <-> k = x \/ In k ks.
Proof.
  induction ks as [|y ys IH].
  - cbn [kind_insert In]. intuition congruence.
  - cbn [kind_insert]. destruct (kind_eqb x y) eqn:Same.
    + apply kinds_equal in Same. subst y. cbn [In]. intuition congruence.
    + destruct (kind_leb x y); cbn [In]; [|rewrite IH]; intuition congruence.
Qed.

Fixpoint later_kinds steps acc :=
  match steps with
  | [] => acc
  | w :: rest => later_kinds rest (if fresh w then kind_insert (patch_kind 8) acc else acc)
  end.

Definition write_kinds n m steps :=
  later_kinds steps (kind_insert (patch_kind m) [patch_kind n]).

Theorem written_kinds x d y n m steps :
  access_check_kinds (write_pblocks x d y n m steps) = write_kinds n m steps.
Proof.
  unfold access_check_kinds.
  cbn [write_pblocks write_pinsts write_fused pb_insts map fold_left].
  unfold write_kinds.
  change (fold_left
    (fun ks pi => match inst_check_kind pi with
                  | Some k => kind_insert k ks | None => ks end)
    (map PInst (map choose_write steps)) (kind_insert (patch_kind m) [patch_kind n]) =
    later_kinds steps (kind_insert (patch_kind m) [patch_kind n])).
  generalize (kind_insert (patch_kind m) [patch_kind n]) as acc.
  induction steps as [|[[] w] steps IH]; intro acc; [reflexivity|apply IH|apply IH].
Qed.

Definition has_fresh steps := existsb fresh steps.

Lemma later_kinds_spec k steps acc :
  In k (later_kinds steps acc) <->
  (has_fresh steps = true /\ k = patch_kind 8) \/ In k acc.
Proof.
  unfold has_fresh. revert acc. induction steps as [|[[] w] steps IH]; intro acc.
  - cbn [later_kinds existsb]. intuition discriminate.
  - cbn [later_kinds fresh existsb orb]. rewrite IH, kinds_inserted. tauto.
  - cbn [later_kinds fresh existsb orb]. apply IH.
Qed.

Theorem write_kinds_spec k n m steps :
  In k (write_kinds n m steps) <->
  (has_fresh steps = true /\ k = patch_kind 8) \/ k = patch_kind m \/ k = patch_kind n.
Proof.
  unfold write_kinds. rewrite later_kinds_spec, kinds_inserted. cbn [In]. intuition congruence.
Qed.

Lemma later_check_kind n m steps w :
  In w steps -> fresh w = true -> In (patch_kind 8) (write_kinds n m steps).
Proof.
  intros Here Test. apply write_kinds_spec. left. split; [|reflexivity].
  apply existsb_exists. now exists w.
Qed.

Example widened_first :
  write_kinds 12 8 mixed_writes = [patch_kind 8;patch_kind 12] /\
  write_kinds 8 8 mixed_writes = [patch_kind 8].
Proof. now split. Qed.

Lemma write_dispatch x d y n m steps :
  has_dispatch (write_pblocks x d y n m steps) = false.
Proof.
  unfold has_dispatch.
  cbn [write_pblocks write_pinsts write_fused map existsb pb_insts flight test_word].
  induction steps as [|[[] w] steps IH]; [reflexivity|assumption|assumption].
Qed.
