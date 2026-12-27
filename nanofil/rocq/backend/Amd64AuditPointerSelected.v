(** We can check a single procedure with stack arguments
    and then run it in the complete assembly file. The
    compiler supplies the entry, the parameter locations
    and the frame extent.

    The control check confines every arrival to the
    selected procedure. We use the same machine state and
    the same choice of undefined flags at the corresponding
    instruction in the procedure's own listing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Checks Compile Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditInterface Amd64AuditSelected Amd64AuditIncoming Amd64AuditIncomingCompiler
  Amd64AuditPointerArguments Amd64AuditPointerView Amd64AuditPointerRun
  Amd64AuditPointerCompiler.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The selected entry

    We reserve one input name per pointer word on the
    stack. An integer argument needs no extra name. *)

Definition pointer_entry rounds p :=
  let spec := entry_spec p in
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  (List.length ps <=? List.length scratch_names) &&
  audit_pointers rounds ps args (bounds spec) (entry_code p) (symbol spec) (context spec).

Definition compile_pointer rounds mode source item :=
  compile_selected rounds (pointer_entry rounds) mode source item.

Definition cc_pointer rounds mode source item :=
  cc_selected rounds (pointer_entry rounds) mode source item.

Definition compiled_pointer mode source item result p :=
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  selected_program mode source item result p /\
  procedure_pointers ps args a (entry_code p) entry /\
  procedure_pointers ps args a (entry_file p) entry.

Lemma pointer_control_sound rounds outputs item p :
  selected_control outputs item p ->
  pointer_entry rounds p = true ->
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  procedure_pointers ps args a (entry_code p) entry /\
  procedure_pointers ps args a (entry_file p) entry.
Proof.
  intros Compiled Checked.
  apply andb_true_iff in Checked as [_ Audit].
  pose proof (audit_pointers_sound _ _ _ _ _ _ _ Audit) as Local.
  split; [exact Local|].
  intros w rt hs Layout Contract n pc v Seen.
  destruct (control_arrival _ _ _ _ _ _ _ _ _ Compiled Seen)
    as (choices & off & Here & Flags & At).
  rewrite Flags, At. exact (Local _ _ _ Layout Contract _ _ _ Here).
Qed.

Theorem pointer_entry_sound rounds mode source item result p :
  selected_program mode source item result p ->
  pointer_entry rounds p = true ->
  compiled_pointer mode source item result p.
Proof.
  intros Compiled Checked. split; [exact Compiled|].
  destruct Compiled as (md & outputs & _ & _ & _ & _ & _ & Control).
  exact (pointer_control_sound _ _ _ _ Control Checked).
Qed.

Theorem compile_pointer_sound rounds mode source item p :
  compile_pointer rounds mode source item = Some p ->
  compiled_pointer mode source item (compile_allocated_checks mode source) p.
Proof.
  intro Found. destruct (compile_selected_sound _ _ _ _ _ _ Found) as [Compiled Test].
  exact (pointer_entry_sound _ _ _ _ _ _ Compiled Test).
Qed.

Theorem cc_pointer_sound rounds mode source item p :
  cc_pointer rounds mode source item = Some p ->
  compiled_pointer mode source item (cc_allocated_checks mode source) p.
Proof.
  intro Found. destruct (cc_selected_sound _ _ _ _ _ _ Found) as [Compiled Test].
  exact (pointer_entry_sound _ _ _ _ _ _ Compiled Test).
Qed.

(** ## Return and failure

    A failure must respect the memory contract and leave
    the caller's argument bytes intact. A return also
    restores the stack pointer and saved registers. *)

Definition pointer_exit p w why t :=
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  let a := bounds (entry_spec p) in
  intact (pointer_bounds ps a) (pointer_view ps w) t /\
  arguments_preserved (pointer_inputs ps args) w t /\
  forall target, why = Returned target -> pointer_return w target t.

Theorem compiled_pointer_exit mode source item result p w rt hs fuel why t trace :
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  compiled_pointer mode source item result p ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  run_loop fuel rt hs entry (entry_file p) (initial w) = Some (why,t,trace) ->
  pointer_exit p w why t.
Proof.
  intros ps args a entry (_ & _ & Whole).
  exact (pointers_exit ps args a w rt hs (entry_file p) entry fuel why t trace Whole).
Qed.

Theorem compiled_pointer_forward mode source item result p w rt hs why t trace :
  let ps := pointer_offsets (entry_function p) in
  let args := argument_offsets (entry_function p) in
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  compiled_pointer mode source item result p ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  run_procedure rt hs entry (entry_file p) (initial w) = Some (why,t,trace) ->
  pointer_exit p w why t.
Proof.
  intros ps args a entry Compiled Layout Contract Run.
  destruct (proj1 Compiled) as (md & outputs & _ & _ & _ & _ & _ & _ & Unique & _).
  exact (compiled_pointer_exit _ _ _ _ _ _ _ _ _ _ _ _ Compiled Layout Contract
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.
