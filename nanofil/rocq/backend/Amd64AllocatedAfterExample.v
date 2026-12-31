(** The spilled byte load leaves seven incoming arguments live
    in registers and defines an eighth value in the frame. We
    apply the combined check to this instruction in the selected
    block and recover the allocator's condition for a safe write. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Abi Layout Regs RegsProof Amd64Layout Amd64Survives
  Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedChoice Amd64AllocatedSlice
  Amd64AllocatedCollision Amd64AllocatedAfter Amd64AllocatedExamples
  Amd64AllocatedSpillExample Amd64AllocatedReuseSlot Amd64AllocatedActiveExample.
Import ListNotations SpillIR.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Definition sy := module_symbols [IFunc spill_test].

(** The suffix starts after the store and load. The register
    checker keeps the seven arguments and the point test also
    accounts for the newly defined spill. *)
Local Definition test_block plan :=
  let f := spill_test in
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let params := names_to_tids tm (map snd (body_params f)) in
  match allocated_blocks plan,
    function_registers f cm (nm_find FrameSlots.va_snapshot tm) params (numbered_blocks plan tm) with
  | eb :: _, Some rm =>
      let tail := skipn 2 (eb_insts eb) in
      eb_label eb = TAtom "entry" /\
      eb_insts eb = store_choice :: load_choice :: tail /\
      nth_error (rev' ns) 11 = Some (TAtom "y") /\
      register_set plan tm rm 0 tail = [0;1;2;3;4;5;6] /\
      checked_after f plan rm 0 tail 11 after_load 3 = true /\
      checked_after f plan rm 0 tail 11 (8 :: after_load) 3 = false
  | _, _ => False
  end.

Example selected_live_test :
  match lower_function sy spill_test with
  | Some plan => test_block plan
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Local Opaque checked_after register_set rblock_liveness.
Local Opaque allocated_blocks number_func_blocks lower_function function_registers spill_test.

(** The destination of the actual load does not collide with any
    other live home. The proof covers all seven live registers
    as well as the reused slot. *)
Example selected_live_write plan code :
  lower_function sy spill_test = Some plan ->
  function_code_allocated sy spill_test plan = Some code ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks spill_test)
    (number_params (body_params spill_test) (nm_empty, ZMap.empty class, [], O)) in
  exists rc rm pre post,
    code = pre ++ reinst_lines rc (TAtom "entry") load_choice ++ post /\
    accepted_map spill_test plan tm cm rm /\
    value_homes rc (rev' ns) cm rm /\
    dest_no_collision rm (computed_slot_of rc (rev' ns)) 11 after_load.
Proof.
  intros Lower Compiled.
  pose proof Amd64AllocatedActiveExample.spill_layout as Sized. fold sy in Sized.
  pose proof selected_live_test as Test. rewrite Lower in Sized, Test.
  unfold test_block in Test.
  destruct (allocated_blocks plan) as [|eb ebs] eqn:Block.
  { destruct (number_func_blocks _ _) as [[[tm cm] ns] count]. contradiction. }
  assert (Entry : nth_error (allocated_blocks plan) 0 = Some eb) by (rewrite Block; reflexivity).
  pose proof (checked_instruction _ _ _ _ _ _ [store_choice] load_choice
    (skipn 2 (eb_insts eb)) Lower Compiled Sized Entry) as Selected.
  unfold at_selected in Selected. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|] eqn:Assigned in Test; [|contradiction].
  destruct Test as [Label [Insts [Name [_ [Checked _]]]]].
  destruct (Selected Insts) as [rc [actual [pre [post [Lines [Map [_ [Homes Safe]]]]]]]].
  assert (Same : rm = actual).
  { destruct Map as [Allocated _]. fold (numbered_blocks plan tm) in Allocated.
    rewrite Assigned in Allocated. now injection Allocated. }
  subst actual. exists rc,rm,pre,post. rewrite Label in Lines.
  split; [exact Lines|]. split; [exact Map|]. split; [exact Homes|].
  exact (Safe (TAtom "y") 11 after_load 3%Z (or_introl eq_refl) Name Checked).
Qed.
