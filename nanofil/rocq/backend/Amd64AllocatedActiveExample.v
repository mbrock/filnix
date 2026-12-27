(** The spill example writes the byte load result into the slot
    that held the store source. The next instruction also spills,
    while the load result remains live. We show that the allocator
    gives these two results different slots. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan Abi Layout Regs RegsProof Amd64Layout Amd64Survives
  Amd64AllocatedSpill Amd64AllocatedChoice Amd64AllocatedActive
  Amd64AllocatedSpillExample Amd64AllocatedReuseSlot.
Import ListNotations SpillIR.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The store consumes the last use of index eight. The load
    defines index eleven at point three, and the first addition
    defines index twelve at point four. *)
Example spill_points :
  active_at spill_test (11 :: after_load) 3 = true /\
  active_at spill_test (12 :: after_load) 4 = true /\
  active_at spill_test (8 :: 11 :: after_load) 3 = false.
Proof. vm_compute. repeat split. Qed.

Example distinct_result_slots :
  match spill_context spill_test with
  | Some rc =>
      key_pm_loc rc (KTmp (TAtom "y")) = Some (PmSlot 8) /\
      key_pm_loc rc (KTmp (TAtom "ab")) = Some (PmSlot 16)
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Local Lemma spill_layout :
  match lower_function (module_symbols [IFunc spill_test]) spill_test with
  | Some plan => locals_sized plan
  | None => False
  end.
Proof. vm_compute. intros n size Here. intuition discriminate. Qed.

(** The same context supplies the code and the offsets for both
    writes. The proof uses the live points and the allocator's
    range computation, without relying on the observed offsets. *)
Example spill_writes plan code :
  let f := spill_test in
  let sy := module_symbols [IFunc f] in
  lower_function sy f = Some plan ->
  function_code_allocated sy f plan = Some code ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists rc rm pre post,
    let slots := computed_slot_of rc (rev' ns) in
    code = pre ++ reblocks_lines_acc rc (allocated_blocks plan) [] ++ post /\
    accepted_map f plan tm cm rm /\
    unmapped_slot_ok rm slots [11] after_load /\
    unmapped_slot_ok rm slots [12] after_load.
Proof.
  intros f sy Lower Compiled.
  pose proof spill_layout as Locals. fold f sy in Locals. rewrite Lower in Locals.
  pose proof (active_spills _ _ _ _ Lower Compiled Locals) as Accepted.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Accepted as [rc [rm [pre [post [Lines [Map [_ Writes]]]]]]].
  exists rc,rm,pre,post. split; [exact Lines|]. split; [exact Map|].
  destruct spill_points as [Load [Add _]]. split.
  - exact (Writes [11] after_load 3%Z Load).
  - exact (Writes [12] after_load 4%Z Add).
Qed.
