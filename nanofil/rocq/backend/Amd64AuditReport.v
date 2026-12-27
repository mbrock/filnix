(** The command line compiler must decide whether to print
    an assembly file or explain a refusal. It makes this
    decision once for the whole module. No instruction is
    printed before the last function passes the check.

    We prove that the assembly and the diagnostic agree
    with the two specifications. Thus a caller can use the
    memory safety theorem directly on a successful result. *)

From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Abi Checks Compile Amd64Compiled
  Amd64AuditCompiler Amd64AuditInterface Amd64AuditCompilerExplain
  Amd64AuditSafety.
Import ListNotations.
Local Open Scope list_scope.

Inductive audit_result :=
| AcceptedAssembly (md : Syntax.module) (outputs : list (list (list line)))
| RejectedAssembly (issue : compiler_issue).

Definition report_result rounds mode source (result : compiled) :=
  match result with
  | Refused why => RejectedAssembly (CompilerRefused why)
  | Outside why => RejectedAssembly (CompilerOutside why)
  | Pieces ps =>
      match force_pieces ps, final_module mode source with
      | None,_ => RejectedAssembly EmissionFailed
      | Some _,None => RejectedAssembly MissingFinalModule
      | Some outputs,Some md =>
          match explain_output rounds md outputs with
          | None => AcceptedAssembly md outputs
          | Some issue => RejectedAssembly issue
          end
      end
  end.

Definition compile_report rounds mode source :=
  report_result rounds mode source (compile_allocated_checks mode source).

Definition report_program result :=
  match result with AcceptedAssembly md outputs => Some (md,outputs) | _ => None end.

Definition report_problem result :=
  match result with RejectedAssembly why => Some why | _ => None end.

Theorem compile_report_spec rounds mode source :
  report_program (compile_report rounds mode source) = compile_audited rounds mode source /\
  report_problem (compile_report rounds mode source) = explain_compile rounds mode source.
Proof.
  unfold compile_report, compile_audited, explain_compile, report_result,
    audited_result, explain_result.
  destruct (compile_allocated_checks _ _) as [| |ps]; try solve [split; reflexivity].
  destruct (force_pieces ps) as [outputs|], (final_module mode source) as [md|];
    try solve [split; reflexivity].
  pose proof (explain_output_spec rounds md outputs) as Spec.
  destruct (explain_output _ _ _), (audit_output _ _ _); intuition discriminate.
Qed.

Theorem accepted_memory_safety rounds mode source md outputs :
  compile_report rounds mode source = AcceptedAssembly md outputs ->
  forall item f, nth_error md item = Some (IFunc f) ->
  exists spec,
    function_interface (module_symbols md) f = Some spec /\
    safe_entry (module_symbols md) f spec (output_lines outputs).
Proof.
  intro Success. apply (audited_memory_safety rounds mode source md outputs).
  left. rewrite <- (proj1 (compile_report_spec rounds mode source)), Success.
  reflexivity.
Qed.
