(** The spilled byte argument dies at its store. We check that
    assigning its slot to the result of the next load preserves
    every live register and slot. The same assignment would fail
    the slot test if the source were still live. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Abi Layout Regs RegsProof Amd64Survives
  Amd64AllocatedSpill Amd64AllocatedCollision Amd64AllocatedSpillExample.
Import ListNotations SpillIR.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The allocator checks only indices that received a register.
    We compare the remaining locations with the offsets in the
    selected frame. *)
Definition destination_free rm slots d live after :=
  forallb (fun i =>
    match zmap_find_nat i rm with
    | Some _ => existsb (Nat.eqb i) live
    | None => true
    end) after && free_slot rm slots d after.

Local Opaque register_live_after rblock_liveness.

Lemma destination_free_sound cm params rbs rm rb pre ri tail d slots after :
  valid_alloc cm params rbs rm = true -> In rb rbs ->
  rb_insts rb = pre ++ ri :: tail -> In d (ri_defs ri) ->
  destination_free rm slots d (register_live_after rm rbs rb tail) after = true ->
  dest_no_collision rm slots d after.
Proof.
  intros Valid Block At Def Test. apply andb_true_iff in Test as [Registers Slots].
  eapply validated_destination; [exact Valid|exact Block|exact At|exact Def| |].
  - intros i Mapped Here. apply forallb_forall with (x := i) in Registers; [|exact Here].
    destruct (zmap_find_nat i rm); [|contradiction].
    apply existsb_exists in Registers as [n [Present Same]].
    apply Nat.eqb_eq in Same. subst n. exact Present.
  - now apply free_slot_sound.
Qed.

(** In the spill example the load is the second instruction of
    the only block. We extract its destination and the remaining
    instructions from the numbered block. *)
Definition second_write f after :=
  let sy := module_symbols [IFunc f] in
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let params := names_to_tids tm (map snd (body_params f)) in
  match lower_function sy f with
  | None => None
  | Some plan =>
      match numbered_blocks plan tm with
      | [rb] =>
          match allocate_regs cm (nm_find FrameSlots.va_snapshot tm) params [rb],
                rb_insts rb with
          | Some rm, first :: ri :: tail =>
              match ri_defs ri with
              | [d] =>
                  let names := rev' ns in
                  let rc := build_rctx (entry_plan f plan) names cm rm in
                  let slots := computed_slot_of rc names in
                  let live := register_live_after rm [rb] rb tail in
                  Some (rm, slots, d, destination_free rm slots d live after)
              | _ => None
              end
          | _, _ => None
          end
      | _ => None
      end
  end.

Lemma second_write_sound f after rm slots d :
  second_write f after = Some (rm,slots,d,true) ->
  dest_no_collision rm slots d after.
Proof.
  unfold second_write. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (lower_function _ _) as [plan|]; [|discriminate].
  destruct (numbered_blocks plan tm) as [|rb [|other more]]; try discriminate.
  destruct (allocate_regs _ _ _ _) as [assignment|] eqn:Allocated; [|discriminate].
  destruct (rb_insts rb) as [|first [|ri tail]] eqn:Instructions; try discriminate.
  destruct (ri_defs ri) as [|index [|other more]] eqn:Def; try discriminate.
  intro Result. injection Result as <- <- <- Check.
  eapply destination_free_sound with (pre := [first]) (rbs := [rb]) (rb := rb);
    [|now left|exact Instructions| |exact Check].
  - exact (allocate_regs_valid _ _ _ _ _ Allocated).
  - rewrite Def. now left.
Qed.

Local Transparent register_live_after rblock_liveness.

Definition after_load := [0;1;2;3;4;5;6;11].

Definition shared_slot (rm : ZMap.t hreg) (slots : nat -> Z) d :=
  d = 11 /\ zmap_find_nat d rm = None /\ zmap_find_nat 8 rm = None /\
  slots d = 8%Z /\ slots 8 = 8%Z /\
  free_slot rm slots d (8 :: after_load) = false.

(** The seven live argument registers occupy indices zero through
    six. The load writes index eleven, and the dead argument has
    index eight. *)
Example spill_reuse :
  match second_write spill_test after_load with
  | Some (rm,slots,d,true) =>
      shared_slot rm slots d /\ dest_no_collision rm slots d after_load
  | _ => False
  end.
Proof.
  remember (second_write spill_test after_load) as result eqn:Result.
  assert (Facts :
    match result with
    | Some (rm,slots,d,true) => shared_slot rm slots d
    | _ => False
    end).
  { rewrite Result. vm_compute. repeat split. }
  destruct result as [[[[rm slots] d] pass]|]; [destruct pass|]; try contradiction.
  split; [exact Facts|]. apply (second_write_sound spill_test). now symmetry.
Qed.
