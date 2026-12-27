(** We apply the checker for stack arguments to every
    function the backend emits. The function's ABI gives
    us its entry label, stack extent and argument locations.
    The audit rejects a procedure if it needs more than four
    stack words for pointer arguments.

    The result includes the final IR and exactly the
    assembly pieces the ordinary compiler produced. A
    separate check covers the x87 stack. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64Poll
  Amd64Labels Amd64ControlTargets Amd64Compiled Amd64CompiledMemory
  Amd64NativeGuarantee Amd64AuditWorld Amd64AuditInterface Amd64AuditArguments
  Amd64AuditIncomingCompiler Amd64AuditCompiler Amd64AuditX87
  Amd64AuditPointerArguments Amd64AuditPointerView Amd64AuditPointerRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Where arguments arrive

    We compute stack offsets directly from the function.
    The lowering proof identifies them with the incoming
    locations of the selected plan. *)

Definition pointer_offsets f :=
  let ps := body_params f in
  let '(ls,_,_) := typed_locations (fast_params ps) Plan.Registers in
  flat_map pointer_word (combine (tagged_inputs ps) ls).

Lemma interface_pointers sy f spec :
  function_interface sy f = Some spec ->
  exists pl, lower_function sy f = Some pl /\
    root_registers (bounds spec) = incoming_registers pl /\
    pointer_offsets f = stack_pointers f pl /\ argument_offsets f = stack_arguments f pl.
Proof.
  unfold function_interface. destruct (lower_function sy f) as [pl|] eqn:Lower;
    [|discriminate].
  destruct (pl_return pl) eqn:Return; [|discriminate].
  destruct (Amd64AuditOperand.selected_emitter _ _ _) as [em|]; [|discriminate].
  intro Found. injection Found as <-. exists pl. split; [reflexivity|]. split; [reflexivity|].
  unfold stack_pointers,stack_arguments. rewrite (lowered_words _ _ _ Lower),Return. now split.
Qed.

Lemma parameter_layout sy f spec w :
  function_interface sy f = Some spec ->
  well_placed (pointer_bounds (pointer_offsets f) (bounds spec)) (pointer_view (pointer_offsets f) w)
    <-> well_placed (bounds spec) w /\ stack_authority (pointer_offsets f) w.
Proof.
  intro Found. destruct (interface_pointers _ _ _ Found) as (pl & Lower & Roots & _).
  apply pointer_view_layout. rewrite Roots. apply register_root_external.
Qed.

Theorem parameter_stack_root sy f spec r :
  function_interface sy f = Some spec -> In r (lower_names (pointer_offsets f)) ->
  exists pl d i, lower_function sy f = Some pl /\
    In (P,d) (body_params f) /\ (0 <= i)%Z /\
    named_slot (pointer_offsets f) r = Some (argument_offset i,LowerWord) /\
    In (Wf L (SrcSlot (KLower (KTmp d))),LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).
Proof.
  intro Found. destruct (interface_pointers _ _ _ Found) as (pl & Lower & _ & Pairs & _).
  rewrite Pairs. intro Root.
  destruct (stack_root_parameter _ _ _ _ Lower Root) as (d & i & Declared).
  exists pl,d,i. exact (conj Lower Declared).
Qed.

(** ## Checking all pieces

    We pair each module item with the piece at its index.
    A function must have exactly one assembly listing. The
    global check also rules out duplicate labels and
    placeholder instructions. *)

Definition check_pointer_procedure rounds f spec code :=
  let entry := symbol spec in
  let ps := pointer_offsets f in
  (List.length ps <=? List.length scratch_names) &&
  unique_labels code && checked_targets code entry &&
  audit_pointers rounds ps (argument_offsets f) (bounds spec) code entry (context spec) &&
  audit_x87 rounds 1 [poll_helper] code entry.

Definition check_pointer_piece rounds sy pair :=
  match pair with
  | (IFunc f,piece) =>
      match function_interface sy f, piece with
      | Some spec, [code] => check_pointer_procedure rounds f spec code
      | _,_ => false
      end
  | _ => true
  end.

Definition audit_pointer_output rounds md outputs :=
  let lines := output_lines outputs in
  unique_labels lines && negb (existsb is_todo lines) &&
  (List.length md <=? List.length outputs) &&
  forallb (check_pointer_piece rounds (module_symbols md)) (combine md outputs).

Definition pointer_procedures md outputs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec code,
    function_interface (module_symbols md) f = Some spec /\
    nth_error outputs item = Some [code] /\
    List.length (pointer_offsets f) <= List.length scratch_names /\
    unique_labels code = true /\ checked_targets code (symbol spec) = true /\
    procedure_pointers (pointer_offsets f) (argument_offsets f) (bounds spec) code (symbol spec) /\
    procedure_x87 1 [poll_helper] code (symbol spec).

Record pointer_program md outputs : Prop := {
  pointer_memory : memory_guarantees md outputs;
  pointer_labels : NoDup (symbolic_labels (output_lines outputs));
  pointer_complete : forall l, In l (output_lines outputs) -> is_todo l = false;
  pointer_entries : pointer_procedures md outputs
}.

Local Lemma piece_at {A B} (md : list A) (outputs : list B) index it :
  List.length md <= List.length outputs ->
  nth_error md index = Some it ->
  exists piece, nth_error outputs index = Some piece /\ In (it,piece) (combine md outputs).
Proof.
  revert outputs index. induction md as [|head rest IH]; intros outputs index Count Item.
  - destruct index; discriminate.
  - destruct outputs as [|piece more]; [cbn in Count; lia|].
    destruct index as [|index].
    + injection Item as ->. exists piece. split; [reflexivity|now left].
    + cbn in Count. destruct (IH more index ltac:(lia) Item) as (p & At & Here).
      exists p. split; [exact At|now right].
Qed.

Theorem audit_pointer_output_sound rounds md outputs :
  memory_guarantees md outputs -> audit_pointer_output rounds md outputs = true ->
  pointer_program md outputs.
Proof.
  unfold audit_pointer_output. rewrite !andb_true_iff, unique_labels_spec,
    negb_true_iff, Nat.leb_le, forallb_forall.
  intros IR [[[Names Ready] Count] Functions]. constructor; [exact IR|exact Names| |].
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. now exists l. }
    congruence.
  - intros item f At.
    destruct (piece_at _ _ _ _ Count At) as (piece & Index & Here).
    specialize (Functions _ Here). cbn [check_pointer_piece] in Functions.
    destruct (function_interface _ f) as [spec|] eqn:Spec; [|discriminate].
    destruct piece as [|code [|tail more]]; try discriminate.
    unfold check_pointer_procedure in Functions.
    rewrite !andb_true_iff, Nat.leb_le in Functions.
    destruct Functions as ((((Capacity & Unique) & Targets) & Steps) & Floating).
    exists spec,code. split; [reflexivity|]. split; [exact Index|].
    split; [exact Capacity|]. split; [exact Unique|]. split; [exact Targets|].
    exact (conj (audit_pointers_sound _ _ _ _ _ _ _ Steps) (audit_x87_sound _ _ _ _ _ Floating)).
Qed.

(** ## Compiler results

    We support both compiler entry points. Acceptance
    connects the proof about each procedure to the very
    same assembly that the compiler returned. *)

Definition pointer_result rounds mode source (result : compiled) :=
  match result with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md =>
          if audit_pointer_output rounds md outputs then Some (md,outputs) else None
      | _,_ => None
      end
  | _ => None
  end.

Definition compile_pointers rounds mode source :=
  pointer_result rounds mode source (compile_allocated_checks mode source).

Definition cc_pointers rounds mode source :=
  pointer_result rounds mode source (cc_allocated_checks mode source).

Definition compiled_pointers mode source result md outputs :=
  final_module mode source = Some md /\
  result = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  pointer_program md outputs.

Theorem pointer_result_sound rounds mode source result md outputs :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  pointer_result rounds mode source result = Some (md,outputs) ->
  compiled_pointers mode source result md outputs.
Proof.
  intros Build Success. destruct result as [| |ps]; try discriminate.
  unfold pointer_result in Success.
  destruct (force_pieces ps) as [parts|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (final & Computed & Same & Proofs).
  rewrite Computed in Success. destruct (audit_pointer_output _ _ _) eqn:Checked; [|discriminate].
  injection Success as <- <-. split; [exact Computed|].
  split; [now rewrite Same|]. split; [now rewrite <- Same|].
  exact (audit_pointer_output_sound _ _ _ Proofs Checked).
Qed.

Theorem compile_pointers_sound rounds mode source md outputs :
  compile_pointers rounds mode source = Some (md,outputs) ->
  compiled_pointers mode source (compile_allocated_checks mode source) md outputs.
Proof. exact (pointer_result_sound _ _ _ _ _ _ (or_introl eq_refl)). Qed.

Theorem cc_pointers_sound rounds mode source md outputs :
  cc_pointers rounds mode source = Some (md,outputs) ->
  compiled_pointers mode source (cc_allocated_checks mode source) md outputs.
Proof. exact (pointer_result_sound _ _ _ _ _ _ (or_intror eq_refl)). Qed.
