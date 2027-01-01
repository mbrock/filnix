(** A data return can call the runtime even in a function with no
    other calls. Its helper forces the emitter to link the frame.
    The same return also registers the failure handler for its load. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64EmitAllocation Amd64EmitKinds Amd64EmitSafety SelectDriver
  SelectFamilies SelectRep.
From Backend Require LocatedBranch Amd64Layout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma handler bs b v : In b bs -> pb_jump b = PReturnData v ->
  In (mkKind 8 false 8) (access_check_kinds bs).
Proof.
  intros Member J. unfold access_check_kinds. set (k := mkKind 8 false 8).
  enough (forall acc, In k acc \/ In b bs ->
    In k (fold_left (fun ks b => fold_left record_kind (pb_insts b) (jump_kinds b ks)) bs acc))
    by (apply H; now right).
  clear Member. induction bs as [|head rest IH]; intros acc Here.
  - destruct Here as [Old|[]]. exact Old.
  - cbn [fold_left]. apply IH. destruct Here as [Old|[<-|Later]]; [| |now right].
    + left. apply instruction_kinds. left. unfold jump_kinds.
      destruct (pb_jump head); try exact Old. apply kinds_inserted. now right.
    + left. apply instruction_kinds. left. unfold jump_kinds. rewrite J. apply kinds_inserted. now left.
Qed.

Lemma reaches rc bs eb v : In eb bs -> eb_jump eb = EJumpPlain (PReturnData v) ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B J. unfold lines_reach_safepoint. apply existsb_exists.
  exists (ins0 "call" [plt "filc_prepare_to_return_with_data"]). split; [|reflexivity].
  induction bs as [|b bs IH]; [contradiction|]. rewrite emitted_cons. apply in_or_app.
  destruct B as [<-|B]; [left|right; now apply IH]. unfold emitted_block. right. apply in_or_app. right.
  rewrite J. cbn [rejump_lines rpjump_lines]. apply in_or_app. right. apply in_or_app. left.
  unfold return_data_tail. repeat (apply in_or_app; right). right. now left.
Qed.

Lemma frame sy f pl rc eb v : allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  eb_jump eb = EJumpPlain (PReturnData v) -> rc_framed rc = true /\ depth rc mod 16 = 0.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. intros C B J. injection C as <-.
  split; [now apply (reaches _ _ _ _ B J)|]. cbn [depth rc_cx]. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [slots' endpos]. apply Amd64Layout.round16_bounds.
Qed.

Lemma helpers rc from v next : forallb (uninterrupted SelectExternal.runtime_name)
  (rejump_lines rc from next (EJumpPlain (PReturnData v))) = true.
Proof.
  cbn [rejump_lines rpjump_lines]. rewrite !forallb_app, !andb_true_iff. repeat split.
  - unfold rflight_load,rlower_load. rewrite forallb_app. apply andb_true_iff. split.
    + destruct v; unfold rload; try reflexivity.
      * destruct (nm_find _ _); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
      * cbn [class_half load_const_reg]. repeat match goal with
        | |- context [if ?a && ?b then _ else _] => destruct (a && b)
        end; reflexivity.
    + destruct v; try reflexivity. unfold lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity.
  - unfold return_data_tail,slot_load,with_slot. destruct (slot _ _); reflexivity.
  - unfold rframe_pop,frame_pop,slot_load,with_slot. destruct (rc_framed rc), (slot (rc_cx rc) KThread); reflexivity.
  - unfold rsuccess,rleave_ret,callee_save_restores. cbn [forallb]. rewrite forallb_app.
    assert (All : forallb (uninterrupted SelectExternal.runtime_name) (map save_restore_line (rc_saves rc)) = true).
    { apply forallb_forall. intros l I. apply in_map_iff in I as (p & <- & _). reflexivity. }
    now rewrite All.
Qed.

Theorem checked sy i f pl rc n eb v : allocated_context sy f pl = Some rc -> In eb (allocated_blocks pl) ->
  eb_jump eb = EJumpPlain (PReturnData v) -> fn_ret f = RData ->
  let x := Item i f pl rc (Terminator n eb) in pointer_source x v = true -> fam_data x = true.
Proof.
  intros C B J Ret x Input. destruct (frame _ _ _ _ _ _ C B J) as [Framed Depth].
  assert (Kind : SelectLoadForm.has_kind x 8 Read 8 = true).
  { rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Here).
    pose proof (LocatedBranch.branch_choice (plan_read_counts_acc (pl_blocks pl) nm_empty) pb) as Shape.
    rewrite J in Shape. inversion Shape. apply existsb_exists. exists (mkKind 8 false 8).
    split; [eapply handler; [exact Here|eassumption]|reflexivity]. }
  unfold fam_data. change (action x) with (Terminator n eb). cbn iota.
  change (fn x) with f. change (context x) with rc. rewrite J,Ret,Input,Framed,Depth,Kind.
  unfold emitted. cbn [x action context lowered]. rewrite J. apply helpers.
Qed.
