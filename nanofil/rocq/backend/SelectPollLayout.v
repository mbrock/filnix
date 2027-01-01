(** A [[poll]] edge forces the compiler to link the frame even when
    the jump falls through. The allocator reserves the origin word.
    Only the distance from the frame pointer to that word can still
    make the poll check fail. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Emit Regs Located LocatedAllocation
  Amd64Word Amd64Frame Amd64Survives Amd64StaticUsesLines Amd64EmitSafety
  Amd64EmitFrame SelectRep SelectPollFrame.
From Backend Require LocatedSlots Amd64WordCompiler Amd64Layout SelectLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition slow := ins0 "call" [plt "filc_pollcheck_slow"].

Local Lemma moves rc from l tag : In slow (redge_moves rc from (Poll l) tag).
Proof.
  unfold redge_moves. apply in_or_app. right. unfold rpollcheck. apply in_or_app. right.
  apply in_or_app. left. cbn [In]. auto.
Qed.

(** The branch selector can omit an empty move list. A poll makes
    its arm nonempty, so every choice of fallthrough retains the call. *)
Local Lemma branch rc from next c t u l : In (Poll l) [t;u] ->
  In slow (rselected_branch rc c t u from next).
Proof.
  intro Edge. assert (Hit : In slow (redge_moves rc from t "t") \/ In slow (redge_moves rc from u "f")).
  { destruct Edge as [->|[->|[]]]; [left|right]; apply moves. }
  unfold rselected_branch. destruct (redge_moves rc from t "t"), (redge_moves rc from u "f");
    destruct (to_next t next), (to_next u next); cbn [andb]; repeat rewrite in_app_iff;
    cbn [In] in Hit |- *; tauto.
Qed.

Local Lemma jump rc from next j l : In (Poll l) (ejump_targets j) ->
  In slow (rejump_lines rc from next j).
Proof.
  destruct j as [j| |]; cbn [ejump_targets rejump_lines]; intro Edge.
  - destruct j as [j| | | | | |]; try contradiction. destruct j; try contradiction.
    + destruct Edge as [->|[]]. cbn [rpjump_lines]. unfold rselected_edge.
      destruct (to_next _ _); [apply moves|unfold redge; apply in_or_app; left; apply moves].
    + cbn [rpjump_lines]. apply in_or_app. right. now apply (branch _ _ _ _ _ _ l).
  - apply in_or_app. right. now apply (branch _ _ _ _ _ _ l).
  - apply in_or_app. right. apply in_or_app. right. now apply (branch _ _ _ _ _ _ l).
Qed.

Lemma reaches rc bs eb l : In eb bs -> In (Poll l) (ejump_targets (eb_jump eb)) ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B Edge. unfold lines_reach_safepoint. apply existsb_exists. exists slow. split; [|reflexivity].
  induction bs as [|b bs IH]; [contradiction|]. rewrite emitted_cons. apply in_or_app.
  destruct B as [<-|B]; [left|right; now apply IH]. unfold emitted_block. right. apply in_or_app. right.
  exact (jump _ _ _ _ _ Edge).
Qed.

Lemma aligned sy f pl rc : allocated_context sy f pl = Some rc -> depth rc mod 16 = 0.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C. injection C as <-.
  cbn [depth rc_cx]. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [slots' endpos]. apply Amd64Layout.round16_bounds.
Qed.

Lemma linked sy f pl rc eb l : allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (Poll l) (ejump_targets (eb_jump eb)) -> rc_framed rc = true.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C B Edge. injection C as <-.
  exact (reaches _ _ _ _ B Edge).
Qed.

Lemma ready md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  frame_ready rc (root_count (entry_plan f pl)).
Proof.
  intros V M L C. destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & _ & _ & _ & Eq).
  rewrite Eq at 1. exact (assigned_frame _ _ _ _ _ _ _ _ V M L).
Qed.

(** All saved registers, temporaries and pointer lowers end before
    the origin. The displacement of the thread slot is therefore
    smaller in magnitude than the displacement of the origin. *)
Lemma structural md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (check (allocated_placement f pl rc) rc = true <->
    rc_framed rc = true /\ cx_base (rc_cx rc) <= 2147483656).
Proof.
  intros V M L C. destruct (ready _ _ _ _ _ V M L C) as [Bounds _ Slots Thread _ _ Saves _ _ _].
  assert (Spare : forall k d, slot (rc_cx rc) k = Some d -> clear rc d = true).
  { intros k d At. destruct (Slots _ _ At) as [Range _]. unfold clear. apply orb_true_iff. left. apply Z.leb_le. lia. }
  destruct (Slots _ _ Thread) as [Range _]. unfold check. rewrite Thread, !andb_true_iff,
    Z.leb_le, Z.eqb_eq, !fits_signed_iff. unfold eight.
  change (size_modulus S32 / 2) with 2147483648.
  split; [intros [[[[[[F _] _] D] _] _] _]; split; [exact F|lia]|].
  intros [F D]. split; [split|].
  - pose proof (aligned _ _ _ _ C). pose proof (Spare _ _ Thread). intuition lia.
  - unfold clear_saves. apply andb_true_iff. split.
    2: { destruct (slot _ KRetbuf) eqn:At; [exact (Spare _ _ At)|reflexivity]. }
    apply forallb_forall. intros [r d] I. destruct (Saves _ _ I) as [[R _] _].
    unfold clear. apply orb_true_iff. left. apply Z.leb_le. cbn [snd]. lia.
  - apply forallb_forall. intros [n k] _. apply andb_true_iff. split.
    + cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _); [|reflexivity].
      cbn [key_pm_loc]. destruct (nm_find _ _); [reflexivity|].
      destruct (slot (rc_cx rc) (KTmp n)) eqn:At; [exact (Spare _ _ At)|reflexivity].
    + destruct k; try reflexivity. cbn [allocated_placement pm_lower]. unfold lower_home.
      destruct (has_home _ _ _); [|reflexivity].
      destruct (slot (rc_cx rc) (KLower (KTmp n))) eqn:At; [exact (Spare _ _ At)|reflexivity].
Qed.

Theorem emitted md sy f pl rc eb l : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (Poll l) (ejump_targets (eb_jump eb)) ->
  frame_encodable (rc_cx rc) -> check (allocated_placement f pl rc) rc = true.
Proof.
  intros V M L C B Edge Fits. apply (structural _ _ _ _ _ V M L C). split.
  - exact (linked _ _ _ _ _ _ C B Edge).
  - pose proof (base_bounds _ _ (ready _ _ _ _ _ V M L C)). unfold frame_encodable in Fits. lia.
Qed.

Theorem poll md sy f pl rc b l : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In b (fn_blocks f) -> In (Poll l) (Located.jump_targets (b_jump b)) ->
  (check (allocated_placement f pl rc) rc = true <-> cx_base (rc_cx rc) <= 2147483656).
Proof.
  intros V M L C B Edge. apply In_nth_error in B as [n N].
  destruct (SelectLayout.block_groups _ _ _ _ (SelectLayout.lower_aligned _ _ _ L) N)
    as (eb & gs & Here & _ & _ & _ & _ & Targets & _).
  apply nth_error_In in Here. rewrite <- Targets in Edge.
  rewrite (structural _ _ _ _ _ V M L C), (linked _ _ _ _ _ _ C Here Edge). tauto.
Qed.

(** Validation bounds each local separately. One large local already
    needs a second area of the same size for its shadow. We compute
    only the layout to avoid constructing the stores that zero it. *)
Section LargeLocal.
Import IRNotation.
Let f := ir_fn{ "export" "spin"() -> RVoid {
  @"entry": alloca "cell" 1073741824 => goto poll "exit";
  @"exit": => ret void
} }.
Let md := [IFunc f].
Let sy := module_symbols md.

Example outside : valid md = Some true /\ exists pl rc,
  lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
  cx_base (rc_cx rc) = 2147483696 /\ check (allocated_placement f pl rc) rc = false.
Proof.
  assert (V : valid md = Some true) by reflexivity. split; [exact V|].
  assert (Layout : match lower_function sy f with
    | Some pl => match allocated_context sy f pl with
      | Some rc => Some (cx_base (rc_cx rc)) | None => None end
    | None => None end = Some 2147483696) by (lazy; reflexivity).
  destruct (lower_function sy f) as [pl|] eqn:L; [|discriminate].
  destruct (allocated_context sy f pl) as [rc|] eqn:C; [|discriminate]. injection Layout as Base.
  exists pl,rc. split; [reflexivity|]. split; [exact C|]. split; [exact Base|].
  apply not_true_is_false. intro Test.
  destruct (proj1 (structural _ _ _ _ _ V (or_introl eq_refl) L C) Test). lia.
Qed.
End LargeLocal.
