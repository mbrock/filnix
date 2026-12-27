(** We check one selected procedure in the output of the
    ordinary compiler. We obtain the integer stack arguments
    from its parameter classes and the ABI assignment of
    its incoming words.

    Acceptance gives a native execution theorem for that
    procedure. The selected piece and the final IR come
    from the same compilation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64Poll
  Amd64Labels Amd64ControlTargets Amd64Compiled Amd64CompiledMemory
  Amd64AuditInterface Amd64AuditArguments Amd64AuditIncoming Amd64AuditIncomingRun
  Amd64AuditX87.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The selected entry

    We use the same typed entry as the ordinary audit.
    Functions returning a result in a buffer require a
    different convention and remain outside this check. *)

Definition argument_offsets f :=
  let ps := body_params f in
  let '(ls,_,_) := typed_locations (fast_params ps) Plan.Registers in
  flat_map scalar_word (combine (tagged_inputs ps) ls).

Lemma interface_arguments sy f spec :
  function_interface sy f = Some spec ->
  exists pl, lower_function sy f = Some pl /\ argument_offsets f = stack_arguments f pl.
Proof.
  unfold function_interface. destruct (lower_function sy f) as [pl|] eqn:Lower;
    [|discriminate].
  destruct (pl_return pl) eqn:Return; [|discriminate].
  intro Found. exists pl. split; [reflexivity|]. unfold stack_arguments.
  now rewrite (lowered_words _ _ _ Lower),Return.
Qed.

Record argument_entry := ArgumentEntry {
  input_spec : interface;
  input_offsets : list Z;
  input_code : list line
}.

Definition check_argument_entry rounds p :=
  let spec := input_spec p in
  let code := input_code p in
  let entry := symbol spec in
  unique_labels code && checked_targets code entry &&
  audit_arguments rounds (input_offsets p) (bounds spec) code entry (context spec) &&
  audit_x87 rounds 1 [poll_helper] code entry.

Definition checked_entry p :=
  let spec := input_spec p in
  let code := input_code p in
  let entry := symbol spec in
  unique_labels code = true /\ checked_targets code entry = true /\
  procedure_arguments (input_offsets p) (bounds spec) code entry /\
  procedure_x87 1 [poll_helper] code entry.

Lemma check_argument_entry_sound rounds p :
  check_argument_entry rounds p = true -> checked_entry p.
Proof.
  unfold check_argument_entry, checked_entry. rewrite !andb_true_iff.
  intros (((Unique & Targets) & Steps) & Floating).
  split; [exact Unique|]. split; [exact Targets|].
  exact (conj (audit_arguments_sound _ _ _ _ _ _ Steps) (audit_x87_sound _ _ _ _ _ Floating)).
Qed.

Definition select_arguments rounds md outputs item :=
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f), Some [code] =>
      match function_interface (module_symbols md) f with
      | Some spec =>
          let p := ArgumentEntry spec (argument_offsets f) code in
          if check_argument_entry rounds p then Some p else None
      | None => None
      end
  | _, _ => None
  end.

Definition selected_arguments md outputs item p :=
  exists f pl, nth_error md item = Some (IFunc f) /\
    nth_error outputs item = Some [input_code p] /\
    lower_function (module_symbols md) f = Some pl /\
    function_interface (module_symbols md) f = Some (input_spec p) /\
    input_offsets p = stack_arguments f pl.

Lemma select_arguments_sound rounds md outputs item p :
  select_arguments rounds md outputs item = Some p ->
  checked_entry p /\ selected_arguments md outputs item p.
Proof.
  unfold select_arguments. destruct (nth_error md item) as [it|] eqn:Item; [|discriminate].
  destruct it; try discriminate.
  destruct (nth_error outputs item) as [[|code [|extra more]]|] eqn:Piece; try discriminate.
  destruct (function_interface _ _) as [spec|] eqn:Interface; [|discriminate].
  destruct (check_argument_entry _ _) eqn:Checked; [|discriminate].
  intro Found. injection Found as <-.
  split; [exact (check_argument_entry_sound _ _ Checked)|].
  destruct (interface_arguments _ _ _ Interface) as (pl & Lower & Offset).
  do 2 eexists. exact (conj Item (conj Piece (conj Lower (conj Interface Offset)))).
Qed.

(** ## Connecting the result to the backend

    We force the assembly pieces and select a function by
    item index. The backend's existing memory theorem
    identifies the corresponding final module and proves
    the IR guarantees for all its functions. *)

Definition inspect_arguments rounds mode source item result :=
  match result with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md => select_arguments rounds md outputs item
      | _,_ => None
      end
  | _ => None
  end.

Definition compile_arguments rounds mode source item :=
  inspect_arguments rounds mode source item (compile_allocated_checks mode source).

Definition cc_arguments rounds mode source item :=
  inspect_arguments rounds mode source item (cc_allocated_checks mode source).

Definition compiled_arguments mode source item result p :=
  checked_entry p /\
  exists md outputs, final_module mode source = Some md /\
    result = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\ selected_arguments md outputs item p.

Theorem inspect_arguments_sound rounds mode source item result p :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  inspect_arguments rounds mode source item result = Some p ->
  compiled_arguments mode source item result p.
Proof.
  intros Build Found. destruct result as [| |parts]; try discriminate.
  unfold inspect_arguments in Found.
  destruct (force_pieces parts) as [outputs|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (md & Final & Same & Proofs).
  rewrite Final in Found.
  destruct (select_arguments_sound _ _ _ _ _ Found) as [Checked Selected].
  split; [exact Checked|]. exists md,outputs. split; [exact Final|].
  split; [now rewrite Same|]. split; [now rewrite <- Same|].
  exact (conj Proofs Selected).
Qed.

Theorem compile_arguments_sound rounds mode source item p :
  compile_arguments rounds mode source item = Some p ->
  compiled_arguments mode source item (compile_allocated_checks mode source) p.
Proof. exact (inspect_arguments_sound _ _ _ _ _ _ (or_introl eq_refl)). Qed.

Theorem cc_arguments_sound rounds mode source item p :
  cc_arguments rounds mode source item = Some p ->
  compiled_arguments mode source item (cc_allocated_checks mode source) p.
Proof. exact (inspect_arguments_sound _ _ _ _ _ _ (or_intror eq_refl)). Qed.

(** A permission in an accepted entry always comes from a
    scalar source parameter placed in the specified stack
    word. It cannot come from stack padding. *)

Theorem selected_argument_parameter md outputs item p base :
  selected_arguments md outputs item p -> In base (input_offsets p) ->
  exists f pl k d i, nth_error md item = Some (IFunc f) /\
    lower_function (module_symbols md) f = Some pl /\
    (k = W \/ k = L) /\ In (k,d) (body_params f) /\
    (0 <= i)%Z /\ base = argument_offset i /\
    In (Wf k (SrcSlot (KTmp d)),LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).
Proof.
  intros (f & pl & Item & _ & Lower & _ & Offsets) Member.
  rewrite Offsets in Member.
  destruct (stack_argument_spec _ _ _ _ Lower Member) as (k & d & i & Declared).
  exists f,pl,k,d,i. exact (conj Item (conj Lower Declared)).
Qed.
