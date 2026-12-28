(** Once the reuse pass has removed the later checks,
    the stores change no definition in the function.
    The following passes need only a fixed set of
    names and the three blocks of the loop. We prove
    this independently of what the pass will choose
    for the second check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_stage d test ws := relay_loop (relay_pair d test ws).
Definition stage_blocks d test ws := fn_blocks (relay_stage d test ws).
Definition stage_once d test := single_definitions_fast (relay_stage d test []).
Definition stage_info d uses :=
  let fixed := build_names_info (relay_stage d (second_check None) []) in
  mkNamesInfo (ni_defs fixed) uses (ni_bases fixed) (ni_base_count fixed).

Lemma stage_definitions d test ws :
  single_definitions_fast (relay_stage d test ws) = stage_once d test.
Proof.
  assert (Defs : all_defs (relay_stage d test ws) = all_defs (relay_stage d test [])).
  { unfold all_defs, relay_stage.
    cbn [relay_loop relay_pair relay_load relay_trip fn_blocks fn_params flat_map b_phis b_insts app].
    rewrite flat_map_app, mapped_empty; reflexivity. }
  unfold single_definitions_fast. rewrite Defs. reflexivity.
Qed.

Lemma stage_index d ws :
  exists uses, build_names_info (relay_stage d (second_check None) ws) = stage_info d uses.
Proof.
  assert (Defs : temp_defs (relay_stage d (second_check None) ws) =
                 temp_defs (relay_stage d (second_check None) [])).
  { unfold temp_defs, relay_stage.
    cbn [relay_loop relay_pair relay_load relay_trip fn_blocks fn_params flat_map b_phis b_insts app].
    rewrite flat_map_app, mapped_empty; reflexivity. }
  unfold stage_info, build_names_info. rewrite Defs.
  match goal with
  | |- context[mkNamesInfo _ ?reads _ _] => generalize reads; intro readers
  end.
  match goal with
  | |- context[mkNamesInfo _ (fold_left ?walk ?bs ?initial) _ _] =>
    generalize (fold_left walk bs initial); intro earlier
  end.
  generalize (temp_defs (relay_stage d (second_check None) [])). intro ds.
  cbn [relay_stage relay_loop relay_trip relay_pair relay_load fn_blocks fold_left b_insts
       app flight_offset second_check].
  rewrite fold_left_app.
  match goal with
  | |- context[fold_left ?scan (map relay_write ws) ?acc] =>
      assert (Same : fold_left scan (map relay_write ws) acc = acc)
  end.
  { clear Defs. match goal with
    | |- fold_left _ _ ?state = _ => generalize state; intros [m count]
    end.
    induction ws; [reflexivity|exact IHws]. }
  rewrite Same. cbn [map app].
  match goal with
  | |- context[let '(_, _) := ?t in _] => destruct t
  end.
  eexists. reflexivity.
Qed.

Lemma stage_sees d :
  sees_flight (stage_once d (second_check None)) d.
Proof. unfold stage_once. rewrite single_definitions_fast_eq. split; reflexivity. Qed.

(** ## The order of the blocks

    All three blocks are reachable. The entry
    dominates the loop and the loop dominates
    the exit. Neither the store list nor the form
    of the second check changes this order. *)

Definition relay_depths :=
  nm_of_list [(TAtom "entry",0); (TAtom "loop",1); (TAtom "exit",2)].

Definition relay_doms :=
  nm_of_list [(TAtom "exit",(2,2)); (TAtom "loop",(1,2)); (TAtom "entry",(0,2))].

Lemma stage_cfg d test ws :
  func_cfg (stage_blocks d test ws) = func_cfg (stage_blocks 0 (second_check None) []).
Proof.
  unfold func_cfg. cbn [stage_blocks relay_stage relay_loop relay_trip fn_blocks
    map b_jump b_label]. reflexivity.
Qed.

Lemma stage_depths d test ws :
  dom_depths_intervals (stage_blocks d test ws) = Some (relay_depths,relay_doms).
Proof.
  unfold dom_depths_intervals. rewrite stage_cfg. vm_compute. reflexivity.
Qed.

Lemma stage_dominators d test ws :
  block_intervals (stage_blocks d test ws) = Some relay_doms.
Proof.
  unfold block_intervals. rewrite stage_cfg. vm_compute. reflexivity.
Qed.

Lemma stage_preorder d test ws :
  preorder_blocks relay_doms (stage_blocks d test ws) = stage_blocks d test ws.
Proof. reflexivity. Qed.

Lemma stage_address d uses to :
  base_of (stage_info d uses) (operand to) = (operand Base, delta d to).
Proof. destruct to, d; reflexivity. Qed.

Lemma stage_single d uses to :
  single_source (stage_info d uses) (twin_name to) (operand to) =
    Some (match to with Base => TAtom "p" | Derived => TAtom "a" end).
Proof. destruct to; reflexivity. Qed.

Lemma stage_no_jump d test ws :
  (match test with Let _ _ (Setjmp _) _ => false | _ => true end) = true ->
  setjmp_func (relay_stage d test ws) = false.
Proof.
  unfold setjmp_func, relay_stage.
  cbn [relay_loop relay_pair relay_trip fn_blocks b_insts existsb orb app relay_load].
  assert (Tail : forall xs,
    existsb (fun i => match i with Let _ _ (Setjmp _) _ => true | _ => false end)
      (map relay_write xs ++ copy_count) = false).
  { intros xs. induction xs; [reflexivity|exact IHxs]. }
  rewrite Tail. destruct test; try reflexivity.
  match goal with
  | |- context[match ?o with Setjmp _ => _ | _ => _ end] => destruct o; try reflexivity; discriminate
  end.
Qed.
