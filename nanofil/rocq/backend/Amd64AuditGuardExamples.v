(** We run the guard finder on three procedures emitted
    by the compiler. One repeatedly writes a word in a loop.
    The second uses a [[half_check|half check]] on a load.
    The third stores the same byte repeatedly but performs
    only one [[check]].

    We obtain each context from the actual allocation of
    the final IR. The guard finder only needs the function
    name from that context to recognize failure labels. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Compile Amd64Compiled
  Amd64CompiledExamples Amd64HalfReachExamples Amd64ProcedureExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR Amd64NativeLoopEntry
  Amd64StaticUsesLines Amd64StaticUsesExamples Amd64AuditGuard Amd64AuditFindGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The context used at emission

    These examples each have one function. We lower that
    function and run the same allocation that determines
    the assembly lines. *)

Definition procedure_context (md : Syntax.module) :=
  let sy := module_symbols md in
  match md with
  | [IFunc f] =>
      match lower_function sy f with
      | Some pl => option_map rc_cx (allocated_context sy f pl)
      | None => None
      end
  | _ => None
  end.

Definition procedure_guard md code pc :=
  match procedure_context md with
  | Some cx => find_guard code pc cx
  | None => None
  end.

Example procedure_names :
  option_map cx_name (procedure_context repeat_module) = Some (cx_name count_context) /\
  option_map cx_name (procedure_context reads_module) = Some (cx_name (rc_cx read_context)).
Proof. vm_compute. split; reflexivity. Qed.

Lemma find_guard_name code pc cx other :
  cx_name cx = cx_name other -> find_guard code pc cx = find_guard code pc other.
Proof.
  intro Name.
  assert (Same : guard_before code pc cx = guard_before code pc other).
  { unfold guard_before, test_lines, Amd64Guarded.guard_lines, heap_check,
      access_check, check_fail_label. now rewrite Name. }
  unfold find_guard. rewrite Same. unfold guard_candidates, read_test_kind. now rewrite Name.
Qed.

Lemma procedure_guard_name md code pc cx :
  option_map cx_name (procedure_context md) = Some (cx_name cx) ->
  procedure_guard md code pc = find_guard code pc cx.
Proof.
  unfold procedure_guard. destruct (procedure_context md) as [actual|]; [|discriminate].
  intro Name. apply find_guard_name. now injection Name.
Qed.

(** ## Every match in the emitted code

    We record the line immediately after each guard. The
    null test also appears separately because it protects
    the first read from the object header. *)

Definition guard_sites code cx :=
  flat_map (fun pc => match find_guard code pc cx with
                      | Some g => [(pc,g)]
                      | None => []
                      end)
    (seq 0 (List.length code)).

Definition nonzero_sites code := filter (nonzero_before code) (seq 0 (List.length code)).

Example count_down_guards :
  guard_sites repeat_code count_context = [(37,GuardTest None 8 Write 1)] /\
  nonzero_sites repeat_code = [28] /\
  procedure_guard repeat_module repeat_code 37 = Some (GuardTest None 8 Write 1).
Proof. vm_compute. repeat split. Qed.

Example read_back_guards :
  guard_sites read_back_code (rc_cx read_context) =
    [(25,GuardTest None 8 Read 1);(32,GuardTest (Some Lower) 8 Read 1)] /\
  nonzero_sites read_back_code = [18] /\
  procedure_guard reads_module read_back_code 25 = Some (GuardTest None 8 Read 1) /\
  procedure_guard reads_module read_back_code 32 = Some (GuardTest (Some Lower) 8 Read 1).
Proof. vm_compute. repeat split. Qed.

Local Definition clear_code :=
  match force_pieces (module_code_allocated repeated_stores) with
  | Some ([code] :: _) => code
  | _ => []
  end.

Example clear_guards :
  procedure_guard repeated_stores clear_code 27 = Some (GuardTest None 1 Write 1) /\
  procedure_guard repeated_stores clear_code 29 = None /\
  procedure_guard repeated_stores clear_code 31 = None /\
  nonzero_sites clear_code = [18].
Proof. vm_compute. repeat split. Qed.
