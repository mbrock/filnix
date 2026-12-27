(** We select one procedure in the output of the
    ordinary compiler and check its actual assembly.
    The chosen audit sees the function in the final IR,
    its calling convention and its emitted lines.

    A separate control table confines execution to
    those lines even when the caller uses the whole
    assembly file. Other procedures need distinct labels,
    but they need not pass the chosen audit. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Poll
  Amd64Labels Amd64Machine Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64ControlTargets Amd64Compiled Amd64CompiledMemory
  Amd64AuditInterface Amd64AuditX87 Amd64AuditCompiler Amd64AuditPiece Amd64AuditModule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Selecting the item

    We look up the same index in the final IR and
    the emitted pieces. The entry records both the
    procedure in isolation and the complete file
    in which the caller can execute it. *)

Record selected_entry := SelectedEntry {
  entry_function : func;
  entry_spec : interface;
  entry_code : list line;
  entry_file : list line
}.

(** Calls can require different contracts on the x87 stack.
    We use the specified set of helpers for this entry. *)
Definition test_entry_for helpers rounds (test : selected_entry -> bool) p :=
  let code := entry_code p in
  let entry := symbol (entry_spec p) in
  unique_labels (entry_file p) && checked_targets code entry &&
  audit_x87 rounds 1 helpers code entry && test p.

Definition select_entry_for helpers rounds test md outputs item :=
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f), Some [code] =>
      match function_interface (module_symbols md) f with
      | Some spec =>
          let p := SelectedEntry f spec code (output_lines outputs) in
          if test_entry_for helpers rounds test p then Some p else None
      | None => None
      end
  | _, _ => None
  end.

Definition test_entry := test_entry_for [poll_helper].
Definition select_entry := select_entry_for [poll_helper].

Definition selected_at md outputs item p :=
  nth_error md item = Some (IFunc (entry_function p)) /\
  nth_error outputs item = Some [entry_code p] /\
  function_interface (module_symbols md) (entry_function p) = Some (entry_spec p) /\
  entry_file p = output_lines outputs.

Lemma select_entry_for_at helpers rounds test md outputs item p :
  select_entry_for helpers rounds test md outputs item = Some p ->
  selected_at md outputs item p /\ test_entry_for helpers rounds test p = true.
Proof.
  unfold select_entry_for. destruct (nth_error md item) as [it|] eqn:Item; [|discriminate].
  destruct it; try discriminate.
  destruct (nth_error outputs item) as [[|code [|extra more]]|] eqn:Piece; try discriminate.
  destruct (function_interface _ _) as [spec|] eqn:Spec; [|discriminate].
  destruct (test_entry_for _ _ _ _) eqn:Checked; [|discriminate].
  intro Found. injection Found as <-. split; [|exact Checked].
  exact (conj Item (conj Piece (conj Spec eq_refl))).
Qed.

Lemma select_entry_at rounds test md outputs item p :
  select_entry rounds test md outputs item = Some p ->
  selected_at md outputs item p /\ test_entry rounds test p = true.
Proof. exact (select_entry_for_at [poll_helper] _ _ _ _ _ _). Qed.

(** ## Execution in the complete file

    The audit of the x87 stack already checks the
    possible successors of every reachable instruction.
    We reuse that table to prove that execution stays
    within the selected piece. *)

Definition selected_control_for helpers outputs item p :=
  let entry := symbol (entry_spec p) in
  let code := entry_code p in
  let before := lines_before outputs item in
  let after := lines_after outputs item in
  entry_file p = before ++ code ++ after /\
  unique_labels (entry_file p) = true /\ checked_targets code entry = true /\
  piece_confined before code after entry /\ piece_runs before code after entry /\
  procedure_x87 1 helpers code entry /\
  procedure_x87 1 helpers (entry_file p) entry.

Definition selected_control := selected_control_for [poll_helper].

Theorem select_entry_for_sound helpers rounds test md outputs item p :
  select_entry_for helpers rounds test md outputs item = Some p ->
  selected_at md outputs item p /\ selected_control_for helpers outputs item p /\ test p = true.
Proof.
  intro Found. destruct (select_entry_for_at _ _ _ _ _ _ _ Found) as (At & Checked).
  split; [exact At|]. unfold test_entry_for in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as (((Unique & Targets) & Floating) & Good).
  split; [|exact Good]. unfold selected_control_for.
  destruct At as (_ & Piece & _ & Whole).
  rewrite (output_slice _ _ _ Piece) in Whole.
  split; [exact Whole|]. split; [exact Unique|]. split; [exact Targets|].
  pose proof (audit_x87_sound _ _ _ _ _ Floating) as Stack.
  unfold audit_x87 in Floating. apply andb_true_iff in Floating as [_ Valid].
  rewrite Whole in Unique |- *.
  pose proof (checked_piece_confined _ _ _ _ _ _ _ _ Unique Valid) as Local.
  split; [exact Local|]. split; [exact (checked_piece_runs _ _ _ _ _ _ _ _ Unique Valid)|].
  exact (conj Stack (piece_x87 _ _ _ _ _ _ Local Stack)).
Qed.

Theorem select_entry_sound rounds test md outputs item p :
  select_entry rounds test md outputs item = Some p ->
  selected_at md outputs item p /\ selected_control outputs item p /\ test p = true.
Proof. exact (select_entry_for_sound [poll_helper] _ _ _ _ _ _). Qed.

(** ## Identifying the compiler result

    The backend proves the memory guarantees for
    every function in the final IR. We retain that
    result alongside the stronger check of the selected
    procedure. The two compiler front ends use the
    same selection. *)

Definition inspect_selected rounds test mode source item result :=
  match result with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md => select_entry rounds test md outputs item
      | _,_ => None
      end
  | _ => None
  end.

Definition compile_selected rounds test mode source item :=
  inspect_selected rounds test mode source item (compile_allocated_checks mode source).

Definition cc_selected rounds test mode source item :=
  inspect_selected rounds test mode source item (cc_allocated_checks mode source).

Definition selected_program mode source item result p :=
  exists md outputs, final_module mode source = Some md /\
    result = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\
    selected_at md outputs item p /\ selected_control outputs item p.

Theorem inspect_selected_sound rounds test mode source item result p :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  inspect_selected rounds test mode source item result = Some p ->
  selected_program mode source item result p /\ test p = true.
Proof.
  intros Build Found. destruct result as [| |parts]; try discriminate.
  unfold inspect_selected in Found.
  destruct (force_pieces parts) as [outputs|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (md & Final & Same & Proofs).
  rewrite Final in Found.
  destruct (select_entry_sound _ _ _ _ _ _ Found) as (At & Control & Good).
  split; [|exact Good]. exists md,outputs. split; [exact Final|].
  split; [now rewrite Same|]. split; [now rewrite <- Same|].
  exact (conj Proofs (conj At Control)).
Qed.

Theorem compile_selected_sound rounds test mode source item p :
  compile_selected rounds test mode source item = Some p ->
  selected_program mode source item (compile_allocated_checks mode source) p /\ test p = true.
Proof. exact (inspect_selected_sound _ _ _ _ _ _ _ (or_introl eq_refl)). Qed.

Theorem cc_selected_sound rounds test mode source item p :
  cc_selected rounds test mode source item = Some p ->
  selected_program mode source item (cc_allocated_checks mode source) p /\ test p = true.
Proof. exact (inspect_selected_sound _ _ _ _ _ _ _ (or_intror eq_refl)). Qed.

(** On a visit to a line in the full file we recover
    its position in the procedure. The choice of undefined
    flags at those two positions is identical. *)

Lemma control_arrival_for helpers outputs item p rt hs s n pc v :
  selected_control_for helpers outputs item p ->
  arrives rt hs (symbol (entry_spec p)) (entry_file p) s n pc v ->
  exists choices off,
    arrives rt choices (symbol (entry_spec p)) (entry_code p) s n off v /\
    hs n pc = choices n off /\ nth_error (entry_file p) pc = nth_error (entry_code p) off.
Proof.
  intros (Whole & _ & _ & Confined & _) Seen.
  rewrite Whole in Seen |- *.
  destruct (Confined _ _ _ _ _ _ Seen) as (off & -> & Inside & Here).
  eexists _,off. split; [exact Here|]. split; [reflexivity|now apply piece_line].
Qed.

Lemma control_arrival outputs item p rt hs s n pc v :
  selected_control outputs item p ->
  arrives rt hs (symbol (entry_spec p)) (entry_file p) s n pc v ->
  exists choices off,
    arrives rt choices (symbol (entry_spec p)) (entry_code p) s n off v /\
    hs n pc = choices n off /\ nth_error (entry_file p) pc = nth_error (entry_code p) off.
Proof. exact (control_arrival_for [poll_helper] _ _ _ _ _ _ _ _ _). Qed.

Lemma selected_arrival mode source item result p rt hs s n pc v :
  selected_program mode source item result p ->
  arrives rt hs (symbol (entry_spec p)) (entry_file p) s n pc v ->
  exists choices off,
    arrives rt choices (symbol (entry_spec p)) (entry_code p) s n off v /\
    hs n pc = choices n off /\ nth_error (entry_file p) pc = nth_error (entry_code p) off.
Proof.
  intros (md & outputs & _ & _ & _ & _ & _ & Control).
  exact (control_arrival _ _ _ _ _ _ _ _ _ Control).
Qed.
