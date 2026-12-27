(** We prove what the assembly audit guarantees for
    indexed memory operands across the entire file.
    Such a load must read the exact shadow slot of
    a pointer the function may read through an
    argument. The register and stack contracts
    exclude indexed reads altogether. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditCompiler Amd64AuditSelected
  Amd64AuditPointerRun Amd64AuditShadowLayout Amd64AuditShadowABI
  Amd64AuditShadowRoots Amd64AuditDerefInfer Amd64AuditIndexed
  Amd64AuditContracts Amd64AuditContractReport Amd64AuditContractSafety
  Amd64AuditIsolation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The selected procedure

    Declaring a shadow contract permits us to consider
    an indexed load. At every attempted access, we must
    still prove the exact array and slot from the
    caller's metadata. *)

Definition indexed_contract c sy f spec code :=
  forall w rt hs, contract_caller c f (bounds spec) w rt ->
  at_indexed w rt hs (symbol spec) code
    (fun v addr index =>
       c <> RegisterInputs /\ c <> StackInputs /\
       exists storage, shadow_layout (bounds spec) w storage /\ shadow_poll w storage rt /\
         indexed_permission sy f (bounds spec) w storage v addr index).

Lemma register_control_abi rounds outputs item p :
  selected_control outputs item p ->
  register_entry rounds p = true ->
  procedure_abi (bounds (entry_spec p)) (entry_file p) (symbol (entry_spec p)).
Proof.
  intros Control Checked. unfold register_entry in Checked.
  pose proof (audit_abi_sound _ _ _ _ _ Checked) as Local.
  intros w rt hs Layout Poll tick pc v Seen.
  destruct (control_arrival _ _ _ _ _ _ _ _ _ Control Seen)
    as (choices & off & Here & Flags & At).
  rewrite Flags, At. exact (Local _ _ _ Layout Poll _ _ _ Here).
Qed.

Lemma indexed_contract_sound rounds outputs item p c sy :
  selected_control outputs item p ->
  function_interface sy (entry_function p) = Some (entry_spec p) ->
  check_contract rounds c p = true ->
  indexed_contract c sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros Control Spec Checked w rt hs Caller n pc v Seen name suffix os op addr index At Decode Read.
  pose proof (contract_sound _ _ _ _ _ _ Control Spec Checked) as Entry.
  destruct c.
  - destruct Caller as (Layout & Poll). exfalso.
    exact (register_indexed_visits _ _ _ _ _ _
      (register_control_abi _ _ _ _ Control Checked) Layout Poll
      _ _ _ Seen _ _ _ _ _ _ At Decode Read).
  - destruct Caller as (Layout & Poll). exfalso.
    exact (stacked_indexed_visits _ _ _ _ _ _ _ _ Entry Layout Poll
      _ _ _ Seen _ _ _ _ _ _ At Decode Read).
  - destruct Caller as (Layout & Poll & storage & Metadata & Stable).
    split; [discriminate|]. split; [discriminate|]. exists storage.
    split; [exact Metadata|]. split; [exact Stable|].
    exact (shadow_indexed_visits _ _ _ _ _ _ _ _ Spec Entry Layout Poll Metadata Stable
      _ _ _ Seen _ _ _ _ _ _ At Decode Read).
  - destruct Caller as (Layout & Poll & storage & Metadata & Stable & Roots).
    split; [discriminate|]. split; [discriminate|]. exists storage.
    split; [exact Metadata|]. split; [exact Stable|].
    exact (inferred_indexed_visits _ _ _ _ _ _ _ _ Spec Entry Layout Poll Metadata Stable Roots
      _ _ _ Seen _ _ _ _ _ _ At Decode Read).
Qed.

(** ## The compiler result

    Every accepted translation unit has one report
    entry per function. We use its position in that
    report to recover the proof for this procedure,
    including calls that begin after other functions. *)

Definition indexed_contracts md outputs cs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec c, nth_error cs item = Some (Some c) /\
    function_interface (module_symbols md) f = Some spec /\
    indexed_contract c (module_symbols md) f spec (output_lines outputs).

Theorem audited_indexed rounds md outputs cs :
  audit_contracts rounds md outputs = inl cs ->
  indexed_contracts md outputs cs.
Proof.
  intros Checked item f At.
  destruct (audited_contract _ _ _ _ _ _ Checked At)
    as (spec & code & c & Choice & Selected).
  destruct (select_entry_sound _ _ _ _ _ _ Selected)
    as ((_ & _ & Spec & _) & Control & Good).
  exists spec,c. exact (conj Choice (conj Spec
    (indexed_contract_sound _ _ _ _ _ _ Control Spec Good))).
Qed.

Theorem indexed_report rounds final result md outputs cs :
  report_contracts rounds final result = AcceptedContracts md outputs cs ->
  indexed_contracts md outputs cs.
Proof.
  unfold report_contracts. destruct result as [| |parts]; try discriminate.
  destruct (force_pieces parts) as [pieces|]; [|discriminate].
  destruct (final tt) as [ir|]; [|discriminate].
  destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Success. injection Success as <- <- <-. exact (audited_indexed _ _ _ _ Checked).
Qed.

Theorem indexed_program md outputs cs :
  contract_program md outputs cs -> indexed_contracts md outputs cs.
Proof.
  intro Program.
  destruct (contract_checked _ _ _ Program) as [rounds Checked].
  exact (audited_indexed _ _ _ _ Checked).
Qed.

(** The ordinary contract rules out an indexed memory
    operand. At such an entry, no instruction can read
    even one byte of an object the caller withheld. *)
Theorem register_isolation md outputs cs item f :
  contract_program md outputs cs ->
  nth_error md item = Some (IFunc f) ->
  nth_error cs item = Some (Some RegisterInputs) ->
  exists spec, function_interface (module_symbols md) f = Some spec /\
    isolates (bounds spec) (output_lines outputs) (symbol spec).
Proof.
  intros Program At Register.
  destruct (contract_checked _ _ _ Program) as [rounds Checked].
  destruct (audited_contract _ _ _ _ _ _ Checked At)
    as (spec & code & c & Choice & Selected).
  rewrite Register in Choice. injection Choice as <-.
  destruct (select_entry_sound _ _ _ _ _ _ Selected)
    as ((_ & _ & Spec & _) & Control & Good).
  exists spec. split; [exact Spec|]. apply procedure_isolation, abi_safe.
  exact (register_control_abi _ _ _ _ Control Good).
Qed.
