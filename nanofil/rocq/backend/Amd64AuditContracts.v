(** A caller can pass arguments in registers and on the
    stack. A function that reads a pointer from an object
    can also consult a shadow array. We tell the caller
    which memory the proof needs at each typed entry.
    If the function follows a pointer, the caller must
    also supply valid [[capability|capabilities]] in the
    shadow array. A pointer store can use a separate
    contract for preallocated arrays and the marking
    barrier. A procedure that allocates can instead
    request a fresh object from the runtime.

    We first try the ordinary audit. Only a function that
    fails it can require an extra contract. The assembly
    remains the same in all cases. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Poll
  Amd64Labels Amd64ControlTargets Amd64Compiled Amd64CompiledMemory
  Amd64AuditWorld Amd64AuditABIRun Amd64AuditX87 Amd64AuditInterface
  Amd64AuditCompiler Amd64AuditProcedureExplain Amd64AuditCompilerExplain
  Amd64AuditSafety Amd64AuditSelected Amd64AuditShadowABI Amd64AuditShadowCompiler
  Amd64AuditIncomingCompiler Amd64AuditPointerRun Amd64AuditPointerCompiler
  Amd64AuditPointerSelected Amd64AuditDerefInfer Amd64AuditWriteRun Amd64AuditWriteCompiler
  Amd64AuditLocal Amd64AuditLocalCompiler Amd64AuditAlloc Amd64AuditAllocCompiler.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The contract at an entry

    A contract names a proved way to check the instructions
    of a procedure. We check the labels, branch targets
    and x87 stack depth using the list of helpers that
    the contract admits. *)

Inductive entry_contract :=
| RegisterInputs
| StackInputs
| ShadowInputs
| FollowInputs
| StoreInputs
| LocalInputs
| AllocationInputs.

Definition contract_helpers c :=
  match c with
  | StoreInputs => write_helpers
  | LocalInputs => local_helpers
  | AllocationInputs => allocation_helpers
  | _ => [poll_helper]
  end.

Definition register_entry rounds p :=
  let spec := entry_spec p in
  audit_abi rounds (bounds spec) (entry_code p) (symbol spec) (context spec).

Definition check_contract rounds c :=
  match c with
  | RegisterInputs => register_entry rounds
  | StackInputs => pointer_entry rounds
  | ShadowInputs => shadow_entry rounds
  | FollowInputs => inferred_entry rounds
  | StoreInputs => write_entry rounds
  | LocalInputs => Amd64AuditLocalCompiler.local_entry rounds
  | AllocationInputs => allocation_entry rounds
  end.

Definition common_checks helpers rounds spec code :=
  let entry := symbol spec in
  unique_labels code && checked_targets code entry &&
  audit_x87 rounds 1 helpers code entry.

Definition read_contract rounds p : entry_contract + procedure_issue :=
  let spec := entry_spec p in
  let code := entry_code p in
  match diagnose_procedure rounds spec code with
  | None => inl RegisterInputs
  | Some why =>
      if common_checks [poll_helper] rounds spec code then
        if pointer_entry rounds p then inl StackInputs
        else if shadow_entry rounds p then inl ShadowInputs
        else if inferred_entry rounds p then inl FollowInputs
        else inr why
      else inr why
  end.

Lemma read_contract_chosen rounds p c :
  read_contract rounds p = inl c ->
  common_checks (contract_helpers c) rounds (entry_spec p) (entry_code p) = true /\
  check_contract rounds c p = true.
Proof.
  unfold read_contract. destruct (diagnose_procedure _ _ _) as [why|] eqn:Basic.
  - destruct (common_checks _ _ _ _) eqn:Checks; [|discriminate].
    destruct (pointer_entry _ _) eqn:Stack.
    + intro Found. injection Found as <-. exact (conj Checks Stack).
    + destruct (shadow_entry _ _) eqn:Shadow.
      * intro Found. injection Found as <-. exact (conj Checks Shadow).
      * destruct (inferred_entry _ _) eqn:Follow; [|discriminate].
        intro Found. injection Found as <-. exact (conj Checks Follow).
  - intro Found. injection Found as <-.
    apply diagnose_procedure_spec in Basic.
    unfold check_procedure in Basic. rewrite !andb_true_iff in Basic.
    destruct Basic as (((Labels & Targets) & Registers) & Floating).
    split; [|exact Registers]. unfold common_checks.
    cbn [contract_helpers]. now rewrite Labels, Targets, Floating.
Qed.

(** The remaining contracts admit different runtime calls.
    Check each candidate with its own list of helpers. *)
Definition accepts_entry rounds p c :=
  common_checks (contract_helpers c) rounds (entry_spec p) (entry_code p) &&
  check_contract rounds c p.

Definition additional_contracts := [LocalInputs; StoreInputs; AllocationInputs].

Definition choose_contract rounds p : entry_contract + procedure_issue :=
  match read_contract rounds p with
  | inl c => inl c
  | inr why =>
      match find (accepts_entry rounds p) additional_contracts with
      | Some c => inl c
      | None => inr why
      end
  end.

Lemma chosen_contract rounds p c :
  choose_contract rounds p = inl c ->
  common_checks (contract_helpers c) rounds (entry_spec p) (entry_code p) = true /\
  check_contract rounds c p = true.
Proof.
  unfold choose_contract. destruct (read_contract _ _) as [old|why] eqn:First.
  - intro Found. injection Found as <-. exact (read_contract_chosen _ _ _ First).
  - destruct (find _ _) as [extra|] eqn:Search; [|discriminate].
    intro Found. injection Found as <-.
    apply find_some in Search as [_ Test].
    exact (proj1 (andb_true_iff _ _) Test).
Qed.

Lemma register_priority rounds p :
  check_procedure rounds (entry_spec p) (entry_code p) = true ->
  choose_contract rounds p = inl RegisterInputs.
Proof.
  intro Basic. unfold choose_contract, read_contract. rewrite <- diagnose_procedure_spec in Basic.
  now rewrite Basic.
Qed.

(** ## Checking all the entries

    We put the contracts in module order. A data item
    leaves an empty place in the list. We stop at the
    first unsupported function and report why the ordinary
    checker refused it. *)

Definition piece_contract rounds md sy lines item it piece
    : option entry_contract + compiler_issue :=
  match it with
  | IFunc f =>
      match function_interface sy f, piece with
      | Some spec, [code] =>
          match choose_contract rounds (SelectedEntry f spec code lines) with
          | inl c => inl (Some c)
          | inr why =>
              inr (RejectedProcedure item (symbol spec) why (procedure_detail md item code why))
          end
      | None,_ => inr (MissingInterface item (name_text (fn_name f)))
      | _,_ => inr (UnexpectedPiece item (name_text (fn_name f)))
      end
  | _ => inl None
  end.

Fixpoint scan_contracts rounds md sy lines item items outputs
    : list (option entry_contract) + compiler_issue :=
  match items, outputs with
  | [],_ => inl []
  | _::_,[] => inr (MissingPiece item)
  | it::tail,piece::rest =>
      match piece_contract rounds md sy lines item it piece with
      | inr why => inr why
      | inl c =>
          match scan_contracts rounds md sy lines (S item) tail rest with
          | inl cs => inl (c::cs)
          | inr why => inr why
          end
      end
  end.

Definition audit_contracts rounds md outputs :=
  let lines := output_lines outputs in
  if unique_labels lines then
    if existsb is_todo lines then inr UnfinishedInstruction
    else scan_contracts rounds md (module_symbols md) lines 0 md outputs
  else inr RepeatedSymbol.

Lemma scanned_contract rounds md sy lines item items outputs cs k f :
  scan_contracts rounds md sy lines item items outputs = inl cs ->
  nth_error items k = Some (IFunc f) ->
  exists spec code c,
    function_interface sy f = Some spec /\
    nth_error outputs k = Some [code] /\ nth_error cs k = Some (Some c) /\
    choose_contract rounds (SelectedEntry f spec code lines) = inl c.
Proof.
  revert outputs cs item k. induction items as [|it tail IH]; intros outputs cs item k.
  - destruct k; discriminate.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [scan_contracts].
    destruct (piece_contract _ _ _ _ _ _ _) as [c|] eqn:Checked; [|discriminate].
    destruct (scan_contracts _ _ _ _ _ _ _) as [more|] eqn:Scanned; [|discriminate].
    intro Found. injection Found as <-. destruct k as [|k].
    + intro At. injection At as ->. unfold piece_contract in Checked.
      destruct (function_interface sy f) as [spec|] eqn:Spec; [|discriminate].
      destruct piece as [|code [|extra other]]; try discriminate.
      destruct (choose_contract _ _) as [choice|] eqn:Chosen; [|discriminate].
      injection Checked as <-. exists spec,code,choice.
      exact (conj eq_refl (conj eq_refl (conj eq_refl Chosen))).
    + exact (IH _ _ _ _ Scanned).
Qed.

(** ## The selected procedure in the whole file

    The procedure can appear anywhere in the output.
    The global label check and the control table confine
    execution to this piece, even on a backward branch. *)

Theorem audited_contract rounds md outputs cs k f :
  audit_contracts rounds md outputs = inl cs ->
  nth_error md k = Some (IFunc f) ->
  exists spec code c,
    nth_error cs k = Some (Some c) /\
    select_entry_for (contract_helpers c) rounds (check_contract rounds c) md outputs k =
      Some (SelectedEntry f spec code (output_lines outputs)).
Proof.
  unfold audit_contracts. destruct (unique_labels _) eqn:Global; [|discriminate].
  destruct (existsb _ _); [discriminate|].
  intros Checked At.
  destruct (scanned_contract _ _ _ _ _ _ _ _ _ _ Checked At)
    as (spec & code & c & Spec & Piece & Choice & Chosen).
  exists spec,code,c. split; [exact Choice|].
  destruct (chosen_contract _ _ _ Chosen) as (Common & Good).
  unfold common_checks in Common. rewrite !andb_true_iff in Common.
  destruct Common as ((_ & Targets) & Floating).
  unfold select_entry_for. rewrite At, Piece, Spec.
  unfold test_entry_for. cbn [entry_file entry_code entry_spec] in *.
  now rewrite Global, Targets, Floating, Good.
Qed.

Definition entry_safe c sy f spec lines :=
  let a := bounds spec in
  let entry := symbol spec in
  match c with
  | RegisterInputs => safe_entry sy f spec lines
  | StackInputs =>
      procedure_pointers (pointer_offsets f) (argument_offsets f) a lines entry
  | ShadowInputs => shadow_procedure_abi a lines entry
  | FollowInputs => procedure_inferred a lines entry (context spec)
  | StoreInputs => write_safe a lines entry
  | LocalInputs => local_safe_entry sy f spec lines
  | AllocationInputs => allocation_safe_entry sy f spec lines
  end.

Theorem contract_sound rounds outputs item p c sy :
  selected_control_for (contract_helpers c) outputs item p ->
  function_interface sy (entry_function p) = Some (entry_spec p) ->
  check_contract rounds c p = true ->
  entry_safe c sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros Compiled Spec Checked. destruct c.
  - apply entry_permissions; [exact Spec|].
    unfold check_contract, register_entry in Checked.
    pose proof (audit_abi_sound _ _ _ _ _ Checked) as Local.
    intros w rt hs Layout Poll tick pc v Seen.
    destruct (control_arrival _ _ _ _ _ _ _ _ _ Compiled Seen)
      as (choices & off & Here & Flags & At).
    rewrite Flags, At. exact (Local _ _ _ Layout Poll _ _ _ Here).
  - exact (proj2 (pointer_control_sound _ _ _ _ Compiled Checked)).
  - exact (proj2 (shadow_control_sound _ _ _ _ Compiled Checked)).
  - exact (inferred_entry_sound _ _ Checked).
  - exact (proj2 (write_control_sound _ _ _ _ Compiled Checked)).
  - exact (proj2 (local_control_sound _ _ _ _ _ Compiled Spec Checked)).
  - exact (proj2 (allocation_control_sound _ _ _ _ _ Compiled Spec Checked)).
Qed.
