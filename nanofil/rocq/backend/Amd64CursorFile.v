(** We prove the same procedure guarantees for both
    paths through the scanner. Every entry has a memory
    proof, a control flow check and an x87 stack proof.
    A distinct label space lets us lift the result from
    the isolated procedure to the whole assembly file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Labels Amd64Poll
  Amd64ControlTargets Amd64CompiledMemory Amd64AuditInterface Amd64AuditX87
  Amd64AuditCompiler Amd64AuditABIRun Amd64AuditModule Amd64AuditPiece
  Amd64AuditSelected Amd64CursorEntry Amd64CursorScan.
Import ListNotations.
Local Open Scope list_scope.

(** ## Procedures checked in isolation

    The procedure can use either set of rules. Both
    start at the typed entry supplied by the compiler
    and check the same assembly instructions. *)

Lemma either_audit rounds md sy f piece :
  check_piece rounds sy (IFunc f) piece = true \/
  cursor_fallback rounds md sy (IFunc f) piece = true ->
  exists spec code,
    function_interface sy f = Some spec /\ piece = [code] /\
    unique_labels code = true /\ checked_targets code (symbol spec) = true /\
    procedure_abi (bounds spec) code (symbol spec) /\
    audit_x87 rounds 1 [poll_helper] code (symbol spec) = true.
Proof.
  unfold check_piece, cursor_fallback.
  destruct (function_interface sy f) as [spec|],piece as [|code [|other rest]];
    try solve [intros [H|H]; discriminate].
  intro Choice. exists spec,code. split; [reflexivity|].
  split; [reflexivity|]. destruct Choice as [Basic|Cursor].
  - unfold check_procedure in Basic. rewrite !andb_true_iff in Basic.
    destruct Basic as (((Labels & Targets) & ABI) & Floating).
    exact (conj Labels (conj Targets (conj (audit_abi_sound _ _ _ _ _ ABI) Floating))).
  - unfold test_entry, test_entry_for in Cursor. rewrite !andb_true_iff in Cursor.
    destruct Cursor as (((Labels & Targets) & Floating) & Check).
    exact (conj Labels (conj Targets (conj (proj1 (cursor_entry_rows _ _ _ Check)) Floating))).
Qed.

Lemma cursor_functions rounds md outputs sites :
  cursor_output rounds md outputs = inl sites -> all_procedures md outputs.
Proof.
  intros Scan item f At.
  destruct (cursor_output_piece _ _ _ _ _ _ Scan At) as (piece & Found & Test & _).
  destruct (either_audit _ _ _ _ _ Test)
    as (spec & code & Spec & -> & Labels & Targets & ABI & FP).
  exists spec,code. split; [exact Spec|]. split; [exact Found|].
  exact (conj Labels (conj Targets (conj ABI (audit_x87_sound _ _ _ _ _ FP)))).
Qed.

Lemma cursor_file_ready rounds md outputs sites :
  cursor_output rounds md outputs = inl sites ->
  unique_labels (output_lines outputs) = true /\
  forall l, In l (output_lines outputs) -> is_todo l = false.
Proof.
  unfold cursor_output. cbv zeta.
  destruct (unique_labels _); [|discriminate].
  destruct (existsb _ _) eqn:Ready; [discriminate|].
  intros _. split; [reflexivity|]. intros l Member.
  destruct (is_todo l) eqn:Todo; [|reflexivity].
  assert (Bad : existsb is_todo (output_lines outputs) = true).
  { apply existsb_exists. now exists l. }
  congruence.
Qed.

Theorem cursor_program rounds md outputs sites :
  memory_guarantees md outputs ->
  cursor_output rounds md outputs = inl sites ->
  audited_program md outputs.
Proof.
  intros IR Scan. destruct (cursor_file_ready _ _ _ _ Scan) as [Labels Ready].
  constructor; [exact IR|now apply unique_labels_spec|exact Ready|].
  exact (cursor_functions _ _ _ _ Scan).
Qed.

(** ## Running in the whole file

    The x87 checker already accounts for all possible
    branch targets. Its control table confines execution
    to the selected piece. We can therefore keep the
    procedure proof when we prepend and append other pieces. *)

Theorem cursor_entries rounds md outputs sites :
  cursor_output rounds md outputs = inl sites -> module_entries md outputs.
Proof.
  intros Scan item f At.
  pose proof (proj1 (cursor_file_ready _ _ _ _ Scan)) as Global.
  destruct (cursor_output_piece _ _ _ _ _ _ Scan At) as (piece & Found & Test & _).
  destruct (either_audit _ _ _ _ _ Test)
    as (spec & code & Spec & -> & _ & _ & ABI & FP).
  exists spec,code. split; [exact Spec|]. split; [exact Found|].
  rewrite (output_slice _ _ _ Found) in Global |- *.
  pose proof (audit_x87_sound _ _ _ _ _ FP) as Stack.
  unfold audit_x87 in FP. apply andb_true_iff in FP as [_ Valid].
  pose proof (checked_piece_confined _ _ _ _ _ _ _ _ Global Valid) as Local.
  split; [exact Local|]. split; [exact (checked_piece_runs _ _ _ _ _ _ _ _ Global Valid)|].
  exact (conj (piece_abi _ _ _ _ _ Local ABI) (piece_x87 _ _ _ _ _ _ Local Stack)).
Qed.
