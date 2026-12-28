(** We run a separate checker for the model that
    knows about a direct call to [free]. The input
    is the ordinary compiler result. A successful
    selection returns the original function, its
    emitted piece and the complete assembly file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect Amd64ReleaseRun Amd64AuditEffectProof Amd64AuditPermit
  Amd64AuditInterface Amd64AuditSafety Amd64AuditAllocCompiler Amd64ReleaseSafety
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected
  Abi Regs Checks Compile Amd64ControlTargets Amd64Compiled
  Amd64CompiledMemory Amd64AuditCompiler Amd64ReleaseFile.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition release_helpers := release_target :: allocation_helpers.

Definition check_release_entry rounds p :=
  let spec := entry_spec p in
  let code := entry_code p in
  let entry := symbol spec in
  unique_labels (release_code (entry_file p)) &&
  checked_targets code entry &&
  audit_x87 rounds 1 release_helpers (release_code code) entry &&
  audit_release rounds (bounds spec) code entry (context spec).

Definition select_release rounds md outputs item :=
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f), Some [code] =>
      match function_interface (module_symbols md) f with
      | Some spec =>
          let p := SelectedEntry f spec code (output_lines outputs) in
          if check_release_entry rounds p then Some p else None
      | None => None
      end
  | _, _ => None
  end.

Definition compile_release rounds mode source item :=
  match compile_allocated_checks mode source with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md => select_release rounds md outputs item
      | _,_ => None
      end
  | _ => None
  end.

Lemma selected_release_at rounds md outputs item p :
  select_release rounds md outputs item = Some p ->
  selected_at md outputs item p /\ check_release_entry rounds p = true.
Proof.
  unfold select_release. destruct (nth_error md item) as [it|] eqn:Item; [|discriminate].
  destruct it; try discriminate.
  destruct (nth_error outputs item) as [[|code [|extra more]]|] eqn:Piece; try discriminate.
  destruct (function_interface _ _) as [spec|] eqn:Spec; [|discriminate].
  destruct (check_release_entry _ _) eqn:Checked; [|discriminate].
  intro Found. injection Found as <-. split; [|exact Checked].
  exact (conj Item (conj Piece (conj Spec eq_refl))).
Qed.

(** ## The execution guarantee

    The procedure can reach the direct call through
    any number of branches or loop iterations. We
    use the checked control graph to place each
    visit in the original file. *)

Definition release_safe_program sy p :=
  let f := entry_function p in
  let spec := entry_spec p in
  release_safe_entry sy f spec (entry_code p) /\
  release_safe_entry sy f spec (entry_file p) /\
  procedure_x87 1 release_helpers (release_code (entry_file p)) (symbol spec).

Theorem selected_release_safe rounds md outputs item p :
  selected_at md outputs item p -> check_release_entry rounds p = true ->
  release_safe_program (module_symbols md) p.
Proof.
  intros (_ & Piece & InterfaceOf & Whole) Checked.
  unfold check_release_entry in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as (((Unique & Targets) & Floating) & Good).
  pose proof (release_entry_permissions _ _ _ _ _ InterfaceOf Good) as Safe.
  pose proof (audit_x87_sound _ _ _ _ _ Floating) as Stack.
  unfold audit_x87 in Floating. apply andb_true_iff in Floating as [_ Valid].
  unfold release_safe_program. split; [exact Safe|].
  rewrite (output_slice _ _ _ Piece) in Whole.
  rewrite Whole, release_append in Unique |- *.
  pose proof (checked_piece_confined _ _ _ _ _ _ _ _ Unique Valid) as Local.
  split; [exact (release_safe_file _ _ _ _ _ _ Unique Local Safe)|].
  exact (piece_x87 _ _ _ _ _ _ Local Stack).
Qed.

Theorem compile_release_sound rounds mode source item p :
  compile_release rounds mode source item = Some p ->
  exists md outputs, final_module mode source = Some md /\
    compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\
    selected_at md outputs item p /\ check_release_entry rounds p = true /\
    release_safe_program (module_symbols md) p.
Proof.
  unfold compile_release.
  destruct (compile_allocated_checks _ _) as [| |parts] eqn:Build; try discriminate.
  destruct (force_pieces parts) as [outputs|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ (or_introl Build) Forced) as (md & Final & Same & Proofs).
  rewrite Final. intro Selected.
  destruct (selected_release_at _ _ _ _ _ Selected) as (At & Good).
  exists md,outputs. split; [reflexivity|]. split; [now rewrite Same|].
  split; [now rewrite <- Same|]. split; [exact Proofs|]. split; [exact At|]. split; [exact Good|].
  exact (selected_release_safe _ _ _ _ _ At Good).
Qed.
