(** The register allocator may emit a function twice to decide
    whether it needs a linked frame. Both choices use the same
    register map and the same offsets for spilled temporaries.
    We recover the homes from the version whose lines the
    compiler returns. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Frame Amd64Layout
  Amd64AllocatedHome Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedDefs Amd64Survives.
Import ListNotations.
Local Open Scope list_scope.

(** ## The selected context

    The live indices can change from one instruction to the next.
    Once we know the context, any set of indices in the class
    table has homes if it excludes the proof classes. *)

Definition value_index cm i :=
  exists k, zmap_find_nat i cm = Some k /\ Validate.proof_class k = false.

Definition value_homes rc names cm rm :=
  forall live, (forall i, In i live -> value_index cm i) ->
    numbered_homes rc names rm (computed_slot_of rc names) live.

Lemma value_home rc names cm rm i n :
  value_homes rc names cm rm -> value_index cm i -> nth_error names i = Some n ->
  numbered_home rc rm (computed_slot_of rc names) i n.
Proof.
  intros Homes Value Name.
  assert (Typed : forall j, In j [i] -> value_index cm j).
  { intros j [<-|[]]. exact Value. }
  destruct (Homes [i] Typed i (or_introl eq_refl)) as [m [Index Home]].
  rewrite Name in Index. now injection Index as <-.
Qed.

(** A live index supplies its machine word through the allocator's
    agreement relation, whether the word was spilled or kept in
    a register. *)
Lemma live_word rc names cm rm live tenv s n v :
  value_homes rc names cm rm ->
  (forall i, In i live -> value_index cm i) ->
  RegsProof.state_agrees rm (computed_slot_of rc names) live tenv (allocator_view s) ->
  (exists i, In i live /\ nth_error names i = Some n /\ tenv i = v) ->
  allocated_word rc s n v.
Proof.
  intros Homes Values Agree [i [Here [Index <-]]].
  apply (allocator_word _ _ _ _ _ _ _ (value_home _ _ _ _ _ _ Homes (Values i Here) Index)).
  now apply Agree.
Qed.

Definition accepted_map f p tm cm rm :=
  let ebs := allocated_blocks p in
  let bm := number_eblocks_labels ebs O nm_empty in
  let rbs := eblocks_to_r_acc tm bm O ebs [] in
  let params := names_to_tids tm (map snd (body_params f)) in
  allocate_regs cm (nm_find FrameSlots.va_snapshot tm) params rbs = Some rm /\
  valid_alloc cm params rbs rm = true.

(** The allocator's own acceptance test and the native home
    relation hold for the same assignment. *)
Definition accepted_homes f p rc :=
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists rm, accepted_map f p tm cm rm /\
             value_homes rc (rev' ns) cm rm.

Lemma selected_homes sy f p rc :
  lower_function sy f = Some p ->
  context_selection sy f p rc -> accepted_homes f p rc.
Proof.
  intros Lower Selected. unfold context_selection in Selected.
  pose proof (live_homes sy f p (map snd (body_params f))) as Homes.
  unfold accepted_homes.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Selected as [rm [Allocated Choice]]. exists rm.
  split.
  - split; [exact Allocated|]. now apply allocate_regs_valid in Allocated.
  - intros live Values. rewrite Choice. exact (Homes rm live Lower Values).
Qed.

(** ## Locating an instruction

    We identify the selected instruction by its block and its
    position in the allocator's list. The lines that implement
    it occur together in the emitted function. *)

Theorem accepted_instruction sy f p code eb ei :
  lower_function sy f = Some p ->
  function_code_allocated sy f p = Some code ->
  In eb (allocated_blocks p) -> In ei (eb_insts eb) ->
  exists rc pre post,
    code = pre ++ reinst_lines rc (eb_label eb) ei ++ post /\
    accepted_homes f p rc /\
    (locals_sized p -> slots_laid_out (rc_cx rc) /\ origin_layout (rc_cx rc)) /\
    reads_survive rc (allocated_blocks p).
Proof.
  intros Lower Compiled Block Inst.
  destruct (allocated_body_choice _ _ _ _ Compiled)
    as [rc [pre [gap [post [Selected [Body [Layout [Reads _]]]]]]]].
  destruct (emitted_instruction rc _ [] _ _ Block Inst) as [before [after Lines]].
  rewrite Lines in Body. cbn [rev app] in Body.
  exists rc, (pre ++ rentry_lines rc (entry_plan f p) ++ before).
  rewrite <- !app_assoc in Body. eexists.
  split; [rewrite <- !app_assoc; exact Body|]. split; [exact (selected_homes _ _ _ _ Lower Selected)|].
  auto.
Qed.
