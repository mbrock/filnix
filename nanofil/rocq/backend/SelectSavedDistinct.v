(** A caller that reads two results from a buffer must keep their
    destinations separate. Validation gives them different names.
    Lowering puts both names on the same instruction, so the argument
    also covers a caller that never uses either result. *)
From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Validate Semantics Walk.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64StaticUsesLines Amd64Survives
  Located LocatedAllocation LocatedCuts LocatedSlots LocatedCallResults.
From Backend Require LocatedBindings SelectSavedLayout SelectSavedSuspend.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module S := SelectSavedSuspend.
Module L := SelectSavedLayout.

Theorem distinct md f pl rc g b res args eb idx payload reads tag n ch :
  let sy := module_symbols md in
  valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In (IFunc g) md -> In b (fn_blocks f) ->
  In (Call res (Global (fn_name g)) args) (b_insts b) ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi (S.actions g tag n args ch))) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  NoDup (L.homes_for (function_placement sy f) res).
Proof.
  intros sy V M Low C G B I EB Emitted Lower.
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V M B))) _ I) as Ok.
  destruct (L.shape _ _ _ _ _ _ _ _ _ _ V G Ok Lower) as (x & y & i & j & -> & Row & Fast).
  assert (Ne : x <> y).
  { pose proof (valid_function_temps _ _ V M) as U. unfold function_temps in U.
    apply in_split in B as (pre & post & Eq). rewrite Eq,flat_map_app,map_app in U.
    apply NoDup_app_remove_l in U. rewrite map_app in U. apply NoDup_app_remove_l in U.
    cbn [flat_map] in U. rewrite map_app in U. apply NoDup_app_remove_r in U.
    rewrite map_app in U. apply NoDup_app_remove_l in U.
    apply in_split in I as (xs & ys & A). rewrite A,flat_map_app,map_app in U. apply NoDup_app_remove_l in U.
    cbn [flat_map] in U. rewrite map_app in U. apply NoDup_app_remove_r in U.
    change (NoDup [x;y]) in U. inversion U as [|? ? Fresh _]. intros ->. apply Fresh. now left. }
  set (pm := allocated_placement f pl rc).
  assert (Addr : pm_home pm x <> pm_home pm y).
  { intro Eq. apply Ne. destruct (pm_home pm y) as [r|off|a flag] eqn:H.
    - refine (registers _ _ _ _ _ _ _ _ _ C EB Emitted _ _ Eq H).
      all: destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-; injection Fast as <-; simpl; auto.
    - destruct (simultaneous _ _ _ _ _ _ _ Low B I x y (or_introl eq_refl) (or_intror (or_introl eq_refl))) as [p Both].
      exact (overlapping_payloads _ _ _ _ _ _ _ _ V M Low (slot_context _ _ _ _ C) Both (eq_sym Eq) (eq_sym H)).
    - pose proof (ghost_owner sy f) as Owner. unfold function_placement in Owner.
      rewrite Low,C in Owner. transitivity a; [symmetry|]; apply (Owner _ W a flag); left; symmetry; assumption. }
  assert (Root : pm_lower pm x <> pm_lower pm y).
  { intro Eq. apply Ne. exact (roots _ _ _ _ _ _ _ _ V M Low C B I x y
      (or_introl eq_refl) (or_intror (or_introl eq_refl)) Eq). }
  pose proof (apart _ _ _ _ _ _ _ _ V M Low C B I) as Sep.
  unfold function_placement. rewrite Low,C. fold pm.
  destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-.
  all: cbn [L.homes_for LocatedBindings.destinations flat_map fst snd app];
    repeat constructor; cbn [In]; intuition (try congruence).
  all: match goal with
  | H : pm_home _ ?a = pm_lower _ ?d |- _ => exact (Sep a d ltac:(simpl; auto) H)
  | H : pm_lower _ ?d = pm_home _ ?a |- _ => exact (Sep a d ltac:(simpl; auto) (eq_sym H))
  end.
Qed.
