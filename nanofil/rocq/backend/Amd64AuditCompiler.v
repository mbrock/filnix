(** Nanofil can check the machine code of a whole procedure.
    The compiler supplies the entry label, stack extent and
    incoming [[capability]] registers. We check the actual
    assembly after register allocation.

    This is an optional, conservative check. An unsupported
    operation on a reachable path or a missing proof at a
    join stops this compilation. The original backend still
    accepts programs outside this fragment. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure
  Amd64NativeReuseSetup Amd64AuditWorld Amd64AuditOperand Amd64Compiled
  Amd64CompiledMemory Amd64NativeGuarantee Amd64Labels Amd64ControlTargets
  Amd64AuditInterface Amd64AuditRun Amd64AuditABIRun Amd64AuditX87 Amd64Poll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking all function pieces

    The ABI checker follows registers and memory. A second
    checker follows the x87 stack, allowing the procedure
    one free slot above the caller's words. Both analyses
    start at the typed entry to the same assembly. *)

Definition check_procedure rounds spec code :=
  let entry := symbol spec in
  unique_labels code && checked_targets code entry &&
  audit_abi rounds (bounds spec) code entry (context spec) &&
  audit_x87 rounds 1 [poll_helper] code entry.

Definition check_piece rounds sy it piece :=
  match it with
  | IFunc f =>
      match function_interface sy f, piece with
      | Some spec, [code] => check_procedure rounds spec code
      | _,_ => false
      end
  | _ => true
  end.

Fixpoint check_functions rounds sy (md : Syntax.module) outputs :=
  match md,outputs with
  | [],_ => true
  | _::_,[] => false
  | it::items,piece::rest =>
      check_piece rounds sy it piece && check_functions rounds sy items rest
  end.

Definition output_lines (outputs : list (list (list line))) :=
  List.concat (List.concat outputs).

Definition audit_output rounds md outputs :=
  let lines := output_lines outputs in
  unique_labels lines && negb (existsb is_todo lines) &&
  check_functions rounds (module_symbols md) md outputs.

Lemma checked_piece rounds sy md outputs index f :
  check_functions rounds sy md outputs = true ->
  nth_error md index = Some (IFunc f) ->
  exists spec code, function_interface sy f = Some spec /\
    nth_error outputs index = Some [code] /\ check_procedure rounds spec code = true.
Proof.
  revert outputs index. induction md as [|it md IH]; intros outputs index Good Item.
  - destruct index; discriminate.
  - destruct outputs as [|piece rest]; [discriminate|].
    cbn [check_functions] in Good. apply andb_true_iff in Good as [Pass Later].
    destruct index as [|index]; [|exact (IH _ _ Later Item)].
    injection Item as ->. cbn [check_piece] in Pass.
    destruct (function_interface sy f) as [spec|] eqn:Spec; [|discriminate].
    destruct piece as [|code [|tail more]]; try discriminate.
    exists spec,code. exact (conj eq_refl (conj eq_refl Pass)).
Qed.

(** ## The compiler with the final check enabled

    The result contains exactly the same pieces as the ordinary
    backend. We keep the final IR beside them to explain the
    permissions. We refuse the whole result if any piece fails. *)

Definition audited_result rounds mode source (result : compiled) :=
  match result with
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | Some outputs, Some md =>
          if audit_output rounds md outputs then Some (md,outputs) else None
      | _,_ => None
      end
  | _ => None
  end.

Definition compile_audited rounds mode source :=
  audited_result rounds mode source (compile_allocated_checks mode source).

Definition cc_audited rounds mode source :=
  audited_result rounds mode source (cc_allocated_checks mode source).

Definition all_procedures md outputs :=
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec code,
    function_interface (module_symbols md) f = Some spec /\
    nth_error outputs item = Some [code] /\
    unique_labels code = true /\ checked_targets code (symbol spec) = true /\
    procedure_abi (bounds spec) code (symbol spec) /\
    procedure_x87 1 [poll_helper] code (symbol spec).

Record audited_program md outputs : Prop := {
  memory_proofs : memory_guarantees md outputs;
  symbolic_names_distinct : NoDup (symbolic_labels (output_lines outputs));
  no_placeholders : forall l, In l (output_lines outputs) -> is_todo l = false;
  procedure_proofs : all_procedures md outputs
}.

Lemma audit_output_sound rounds md outputs :
  memory_guarantees md outputs -> audit_output rounds md outputs = true ->
  audited_program md outputs.
Proof.
  unfold audit_output. rewrite !andb_true_iff, unique_labels_spec, negb_true_iff.
  intros IR [[Names Ready] Functions]. constructor; [exact IR|exact Names| |].
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. now exists l. }
    congruence.
  - intros item f At.
    destruct (checked_piece _ _ _ _ _ _ Functions At)
      as (spec & code & InterfaceOf & Piece & Checked).
    exists spec,code. split; [exact InterfaceOf|]. split; [exact Piece|].
    unfold check_procedure in Checked. rewrite !andb_true_iff in Checked.
    destruct Checked as (((Unique & Targets) & ABI) & Floating).
    split; [exact Unique|]. split; [exact Targets|].
    exact (conj (audit_abi_sound _ _ _ _ _ ABI) (audit_x87_sound _ _ _ _ _ Floating)).
Qed.

Theorem audited_result_sound rounds mode source result md outputs :
  (compile_allocated_checks mode source = result \/ cc_allocated_checks mode source = result) ->
  audited_result rounds mode source result = Some (md,outputs) ->
  final_module mode source = Some md /\
  result = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  audited_program md outputs.
Proof.
  intros Build Success. destruct result as [| |ps]; try discriminate.
  unfold audited_result in Success.
  destruct (force_pieces ps) as [parts|] eqn:Forced; [|discriminate].
  destruct (compiled_memory _ _ _ _ Build Forced) as (final & Computed & Same & Proofs).
  rewrite Computed in Success. destruct (audit_output _ _ _) eqn:Checked; [|discriminate].
  injection Success as <- <-. split; [exact Computed|].
  split; [now rewrite Same|]. split; [now rewrite <- Same|].
  exact (audit_output_sound _ _ _ Proofs Checked).
Qed.

Theorem compile_audited_sound rounds mode source md outputs :
  compile_audited rounds mode source = Some (md,outputs) ->
  final_module mode source = Some md /\
  compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  audited_program md outputs.
Proof. exact (audited_result_sound _ _ _ _ _ _ (or_introl eq_refl)). Qed.

Theorem cc_audited_sound rounds mode source md outputs :
  cc_audited rounds mode source = Some (md,outputs) ->
  final_module mode source = Some md /\
  cc_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  audited_program md outputs.
Proof. exact (audited_result_sound _ _ _ _ _ _ (or_intror eq_refl)). Qed.
