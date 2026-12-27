(** We ask the compiler to check one procedure that
    can read pointers from memory. It supplies the
    incoming [[capability]] registers, stack extent
    and symbol of the typed entry.

    Acceptance gives a theorem for the ordinary
    compiler's complete assembly file. The theorem
    also applies to the selected procedure by itself. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Checks Compile Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditABIRun Amd64AuditInterface Amd64AuditSelected
  Amd64AuditShadowLayout Amd64AuditShadowABI.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking the selected entry

    We recover the argument registers from the function
    signature and use the emitted frame size. The check
    uses the assembly after register allocation. *)

Definition shadow_entry rounds p :=
  let spec := entry_spec p in
  audit_shadow_abi rounds (bounds spec) (entry_code p) (symbol spec) (context spec).

Definition compile_shadow rounds mode source item :=
  compile_selected rounds (shadow_entry rounds) mode source item.

Definition cc_shadow rounds mode source item :=
  cc_selected rounds (shadow_entry rounds) mode source item.

Definition compiled_shadow mode source item result p :=
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  selected_program mode source item result p /\
  shadow_procedure_abi a (entry_code p) entry /\
  shadow_procedure_abi a (entry_file p) entry.

Lemma shadow_control_sound rounds outputs item p :
  selected_control outputs item p ->
  shadow_entry rounds p = true ->
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  shadow_procedure_abi a (entry_code p) entry /\
  shadow_procedure_abi a (entry_file p) entry.
Proof.
  intros Compiled Checked.
  pose proof (audit_shadow_abi_sound _ _ _ _ _ Checked) as Local.
  split; [exact Local|].
  intros w storage rt hs Layout Metadata Contract Poll n pc v Seen.
  destruct (control_arrival _ _ _ _ _ _ _ _ _ Compiled Seen)
    as (choices & off & Here & Flags & At).
  rewrite Flags, At. exact (Local _ _ _ _ Layout Metadata Contract Poll _ _ _ Here).
Qed.

Theorem shadow_entry_sound rounds mode source item result p :
  selected_program mode source item result p ->
  shadow_entry rounds p = true ->
  compiled_shadow mode source item result p.
Proof.
  intros Compiled Checked. split; [exact Compiled|].
  destruct Compiled as (md & outputs & _ & _ & _ & _ & _ & Control).
  exact (shadow_control_sound _ _ _ _ Control Checked).
Qed.

Theorem compile_shadow_sound rounds mode source item p :
  compile_shadow rounds mode source item = Some p ->
  compiled_shadow mode source item (compile_allocated_checks mode source) p.
Proof.
  intro Found. destruct (compile_selected_sound _ _ _ _ _ _ Found) as (Compiled & Test).
  exact (shadow_entry_sound _ _ _ _ _ _ Compiled Test).
Qed.

Theorem cc_shadow_sound rounds mode source item p :
  cc_shadow rounds mode source item = Some p ->
  compiled_shadow mode source item (cc_allocated_checks mode source) p.
Proof.
  intro Found. destruct (cc_selected_sound _ _ _ _ _ _ Found) as (Compiled & Test).
  exact (shadow_entry_sound _ _ _ _ _ _ Compiled Test).
Qed.

(** ## Execution from the typed entry

    A completed run can stop at a return or at a
    failure handler. Both outcomes preserve all the
    metadata bytes. A return also restores the
    registers the caller expects to keep. *)

Theorem compiled_shadow_exit mode source item result p w storage rt hs fuel why t trace :
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  compiled_shadow mode source item result p ->
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  run_loop fuel rt hs entry (entry_file p) (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros a entry (_ & _ & Whole).
  exact (shadow_abi_run_loop a (entry_file p) entry w storage rt hs fuel why t trace Whole).
Qed.

Theorem compiled_shadow_forward mode source item result p w storage rt hs why t trace :
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  compiled_shadow mode source item result p ->
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  run_procedure rt hs entry (entry_file p) (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros a entry (Program & _ & Whole) Layout Metadata Contract Poll.
  destruct Program as (md & outputs & _ & _ & _ & _ & _ & _ & Unique & _).
  exact (shadow_abi_run_procedure a (entry_file p) entry w storage rt hs why t trace Whole
           Layout Metadata Contract Poll Unique).
Qed.
