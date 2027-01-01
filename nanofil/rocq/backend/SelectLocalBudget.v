(** Each nested call must pay for its local objects out of the space
    its machine frame takes on the stack. Even an empty object costs
    sixteen bytes in the IR. The frame gives it an eight-byte header
    in the plain area and an eight-byte [[root]] for its shadow. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Memory.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64Layout
  Amd64StaticUsesLines SelectLocalSpace SelectRep.
From Backend Require SelectRuntime SelectAuxLayout Amd64EmitPools Amd64AllocatedLayout RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition objects (ls : list (name * Z)) := map (fun l => KLocal (fst l) (snd l)) ls.

(** Fusion keeps declarations in order. Register allocation filters
    the plain slots, but it never drops a local object. *)
Local Lemma suffix sy f pl regs : lower_function sy f = Some pl ->
  exists pre, rplain_keys regs (pl_frame (entry_plan f pl)) = pre ++ objects (local_objects f).
Proof.
  assert (Keep : forall test : key -> bool, (forall x n, test (KLocal x n) = true) ->
    forall ls, filter test (objects ls) = objects ls).
  { intros test T ls. induction ls as [|[x n] ls IH]; [reflexivity|].
    cbn [objects map filter fst snd]. rewrite T. now f_equal. }
  intro L.
  enough (exists pre, fr_plain (pl_frame (entry_plan f pl)) = pre ++ objects (local_objects f)) as [pre H].
  { unfold rplain_keys. rewrite H,filter_app,Keep by reflexivity. now eexists. }
  unfold lower_function,Abi.frame_of in L.
  destruct (fused_blocks _ _) as [bs|] eqn:B; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. pose proof (SelectAuxLayout.block_locals _ _ _ B) as Eq.
  change (flat_map (fun b => SelectAuxLayout.emitted_locals (fb_insts b)) bs = local_objects f) in Eq.
  unfold SelectAuxLayout.emitted_locals in Eq. unfold entry_plan,share_param_lowers.
  destruct (shared_flights f); cbn [pl_frame fr_plain]; rewrite Eq;
    match goal with |- context [KThread::KAux::?tail] => replace (KThread::KAux::tail) with ([KThread;KAux] ++ tail) by reflexivity end;
    rewrite !app_assoc; now eexists.
Qed.

Local Lemma space ls slots locals off :
  (forall x n, In (KLocal x n) (objects ls) -> 0 <= n) ->
  let '(_,_,used) := fold_left plain_slot (objects ls) (slots,locals,off) in
  off + budget ls <= used + 8 * Zlength ls.
Proof.
  revert slots locals off. induction ls as [|[x n] ls IH]; intros slots locals off Sized.
  - cbn [objects fold_left map budget]. rewrite Zlength_correct. cbn. lia.
  - assert (N : 0 <= n) by (apply (Sized x); now left).
    cbn [objects map fst snd fold_left plain_slot budget]. fold (objects ls).
    match goal with |- context [fold_left plain_slot _ (?s,?l,?d)] =>
      specialize (IH s l d ltac:(intros y m I; apply (Sized y); now right)) end.
    destruct (fold_left plain_slot _ _) as [[tab objs] used].
    assert (A : Memory.align_up n 16 = round16 n).
    { unfold Memory.align_up,round16,fifteen,sixteen. now replace (n+16-1) with (n+15) by lia. }
    unfold stride. rewrite A. pose proof (round16_bounds n). pose proof (round16_bounds (off + round16 n)).
    rewrite Zlength_correct in IH |- *. cbn [length]. unfold eight in IH. lia.
Qed.

Theorem bound md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  budget (local_objects f) + 16 <= depth rc.
Proof.
  intros V M L C. pose proof (Amd64EmitPools.entry_locals _ _ _ _ V M L) as Sized.
  destruct (SelectAuxLayout.suffix_layout _ _ _ L) as (before & after & Roots & _).
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-.
  unfold depth. cbn [rc_cx]. unfold build_rctx. fold (entry_plan f pl).
  set (regs := build_name_reg_map _ _ _ _).
  destruct (suffix _ _ _ regs L) as [pre Keys].
  pose proof (Amd64AllocatedLayout.allocated_locals _ regs Sized) as All. rewrite Keys in All |- *.
  pose proof (plain_slots_bounded pre nm_empty nm_empty 0
    ltac:(intros x n I; apply (All x); apply in_or_app; now left) ltac:(lia) eq_refl
    ltac:(intros k d H; rewrite nm_find_empty in H; discriminate)) as Start.
  rewrite fold_left_app. destruct (fold_left plain_slot pre _) as [[slots locals] off].
  pose proof (space (local_objects f) slots locals off
    ltac:(intros x n I; apply (All x); apply in_or_app; now right)) as Cost.
  destruct (fold_left plain_slot _ _) as [[tab objs] used]. rewrite RegsProof.place_callee_saves_spec.
  destruct (fold_left (lower_slot _) _ _) as [last i]. cbn [rc_cx cx_size].
  eapply Z.le_trans; [|apply (proj1 (round16_bounds _))].
  rewrite Roots,!Zlength_correct,!length_app,length_map. rewrite Zlength_correct in Cost.
  unfold eight,sixteen. lia.
Qed.

Theorem target md sy f pl rc : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectRuntime.local_target f rc = true.
Proof.
  intros V M L C. pose proof (bound _ _ _ _ _ V M L C) as Fit.
  unfold SelectRuntime.local_target. destruct (local_objects f); [reflexivity|apply Z.leb_le; lia].
Qed.
