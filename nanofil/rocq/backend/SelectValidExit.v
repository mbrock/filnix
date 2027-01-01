(** Validation fixes the number and classes of a tuple's lanes.
    The compiler can return each accepted pair in registers except
    when the address and lower words make the pair too large. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Cfg Validate.
From Backend Require Import Plan Abi Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation SelectDriver SelectFamilies SelectJumpInput.
From Backend Require ResultRow SelectDataChecks LocatedSlots LocatedBranch
  Amd64WordCompiler Amd64EmitFrame SelectInstall SelectRep SelectPanic SelectUnreachable.
Import ListNotations.

Lemma tuple md f ks : valid md = Some true -> In (IFunc f) md -> fn_ret f = RTuple ks ->
  (length ks = 2)%nat /\ forallb (fun k => existsb (class_eqb k) [L;P;Single;Double]) ks = true.
Proof.
  intros V M R. pose proof (ResultRow.valid_member _ _ V M) as Good.
  unfold valid_func in Good. destruct (fn_blocks f); [discriminate|]. destruct (block_intervals _); [|discriminate].
  rewrite R in Good. do 9 (apply andb_true_iff in Good as [Good _]).
  apply andb_true_iff in Good as [_ Good]. now rewrite andb_true_iff,Nat.eqb_eq in Good.
Qed.

Lemma lanes md x ks vs p : valid md = Some true -> In (IFunc (fn x)) md -> fn_ret (fn x) = RTuple ks ->
  return_protocol (RTuple ks) = Some p -> valid_jump (fn x) (temp_defs (fn x)) (JRets vs) = true ->
  (forall v k, incl (value_temps [v]) (value_temps vs) -> valid_use (temp_defs (fn x)) k v = true -> input x k v = true) ->
  match lower_jump (RTuple ks) p (JRets vs) with
  | PReturnBuffer _ => True
  | j => wide_exit x j = true end.
Proof.
  intros V M R Protocol Good Use. destruct (tuple _ _ _ V M R) as [Size Types].
  cbn [valid_jump] in Good. rewrite R in Good.
  destruct ks as [|k [|h [|]]]; try discriminate. destruct vs as [|v [|w [|]]]; try discriminate.
  cbn [forallb combine fst snd] in Good. repeat rewrite andb_true_iff in Good.
  destruct Good as [_ [A [B _]]].
  assert (First : input x k v = true).
  { apply Use; [|exact A]. change (incl (value_temps [v]) (value_temps ([v] ++ [w]))).
    unfold value_temps. rewrite flat_map_app. apply incl_appl,incl_refl. }
  assert (Second : input x h w = true).
  { apply Use; [|exact B]. change (incl (value_temps [w]) (value_temps ([v] ++ [w]))).
    unfold value_temps. rewrite flat_map_app. apply incl_appr,incl_refl. }
  unfold wide_exit. rewrite R. destruct k; try discriminate; destruct h; try discriminate;
    injection Protocol as <-; try exact I;
    cbn [input] in First,Second; unfold integer_source in First,Second;
    cbn [class_eqb andb] in First,Second; rewrite ?orb_false_r in First; rewrite ?orb_false_r in Second;
    cbn [lower_jump existsb returned_float class_eqb pointer_lane SelectNumericReturn.numeric orb andb];
    now rewrite First,Second.
Qed.

(** An unreachable jump also needs a reporter. In a leaf function
    the reporter links its own frame using the reserved thread slot. *)
Lemma unreachable md sy i f pl rc n eb : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In eb (allocated_blocks pl) -> eb_jump eb = EJumpPlain (PJump JUnreachable) ->
  SelectUnreachable.fam_unreachable (Item i f pl rc (Terminator n eb)) = true.
Proof.
  intros V M L C B J. cbn [SelectUnreachable.fam_unreachable action lowered context]. rewrite J.
  apply andb_true_iff. split.
  - rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Here).
    pose proof (LocatedBranch.branch_choice (plan_read_counts_acc (pl_blocks pl) nm_empty) pb) as Shape.
    rewrite J in Shape. inversion Shape. apply existsb_exists. exists pb. split; [exact Here|].
    match goal with H : pb_jump pb = _ |- _ => now rewrite H end.
  - destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
      as (tm & cm & ns & count & rm & _ & _ & _ & Eq).
    pose proof (Amd64EmitFrame.assigned_frame _ _ _ _ (rev' ns) cm rm (rc_framed rc) V M L) as Frame.
    rewrite <- Eq in Frame. destruct Frame as [Bounds Align Slots Thread _ _ _ _ _ _].
    destruct (Slots _ _ Thread) as [Range Offset]. unfold SelectPanic.link_ok. destruct (rc_framed rc); [reflexivity|].
    rewrite Thread. unfold SelectInstall.slot_test,SelectRep.depth.
    rewrite !andb_true_iff, !Z.leb_le, !Z.eqb_eq. lia.
Qed.
