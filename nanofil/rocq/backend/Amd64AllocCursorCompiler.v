(** We connect each reported success to the compiler
    invocation that produced the file. The standalone
    compiler and both paths from the C frontend supply
    the same evidence about their final IR. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64CompiledMemory Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditCompilerExplain Amd64AuditSelected Amd64AuditContracts
  Amd64AuditContractReport Amd64AuditContractSafety Amd64AuditOptimized
  Amd64AllocCursorEntry Amd64AllocCursorScan Amd64AllocCursorFile Amd64AllocCursorReport.
Import ListNotations.
Local Open Scope list_scope.

(** ## The compiler path

    Each path determines both the IR and the assembly
    pieces. An optimized input skips the passes that
    its frontend has already run. *)

Inductive result_build mode source : (unit -> option Syntax.module) -> compiled -> Prop :=
| StandaloneBuild :
    result_build mode source (fun _ => final_module mode source)
      (compile_allocated_checks mode source)
| FrontendBuild :
    result_build mode source (fun _ => final_module mode source)
      (cc_allocated_checks mode source)
| OptimizedBuild :
    result_build mode source (fun _ => checked_final mode source)
      (checked_lines_allocated_checks mode source).

Lemma result_build_valid mode source final result ps outputs :
  result_build mode source final result ->
  result = Pieces ps -> force_pieces ps = Some outputs ->
  exists md, final tt = Some md /\ ps = module_code_allocated md /\ memory_guarantees md outputs.
Proof.
  intros Path. destruct Path; intros Build Forced.
  - exact (compiled_memory _ _ _ _ (or_introl Build) Forced).
  - exact (compiled_memory _ _ _ _ (or_intror Build) Forced).
  - destruct (checked_allocated_valid _ _ _ Build) as (md & Final & Valid & Same).
    exists md. split; [exact Final|]. split; [exact Same|].
    subst ps. exact (validated_memory _ _ Valid Forced).
Qed.

Theorem certified_output rounds mode source final result md outputs cs extra :
  result_build mode source final result ->
  report_alloc_contracts rounds final result = (AcceptedContracts md outputs cs,extra) ->
  final tt = Some md /\ result = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  result_program rounds md outputs cs extra.
Proof.
  intros Path Report.
  destruct (report_success _ _ _ _ _ _ _ Report) as (ps & Build & Forced & Final & Checked).
  destruct (result_build_valid _ _ _ _ _ _ Path Build Forced) as (m & Same & -> & IR).
  rewrite Final in Same. injection Same as <-.
  split; [exact Final|]. split; [exact Build|]. split; [exact Forced|].
  exact (result_program_sound _ _ _ _ _ IR Checked).
Qed.

Corollary compiled_output rounds mode source md outputs cs extra :
  compile_alloc_contracts rounds mode source = (AcceptedContracts md outputs cs,extra) ->
  final_module mode source = Some md /\
  compile_allocated_checks mode source = Pieces (module_code_allocated md) /\
  force_pieces (module_code_allocated md) = Some outputs /\
  result_program rounds md outputs cs extra.
Proof. exact (certified_output _ _ _ _ _ _ _ _ _ (StandaloneBuild mode source)). Qed.

(** ## The certificate for one addition

    Even if the final answer is a refusal, a marked
    entry has a proof in the complete file that ordinary
    compilation would emit. Its first contract search
    really did fail. This claim concerns a run starting
    at that entry alone. *)

Theorem certified_addition rounds mode source final result report extra item entry :
  result_build mode source final result ->
  report_alloc_contracts rounds final result = (report,extra) ->
  In (item,entry) extra ->
  exists md outputs answer p why,
    final tt = Some md /\ result = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\
    audit_results rounds md outputs = (answer,extra) /\
    report = finish_results md outputs answer /\
    select_result rounds md outputs item = Some p /\
    symbol (entry_spec p) = entry /\ choose_contract rounds p = inr why /\
    contract_safe_entry AllocationInputs (module_symbols md) (entry_function p)
      (entry_spec p) (output_lines outputs).
Proof.
  intros Path Report Marker.
  destruct (report_extra _ _ _ _ _ _ _ Report Marker)
    as (ps & md & outputs & answer & Build & Forced & Final & Checked & Response).
  destruct (result_build_valid _ _ _ _ _ _ Path Build Forced) as (m & Same & -> & IR).
  rewrite Final in Same. injection Same as <-.
  destruct (additional_result _ _ _ _ _ _ _ Checked Marker)
    as (p & why & Selected & Name & Rejected).
  destruct (select_result_sound _ _ _ _ _ Selected)
    as ((_ & _ & Spec & File) & _ & _ & Safety).
  exists md,outputs,answer,p,why.
  split; [exact Final|]. split; [exact Build|]. split; [exact Forced|].
  split; [exact IR|]. split; [exact Checked|]. split; [exact Response|].
  split; [exact Selected|]. split; [exact Name|]. split; [exact Rejected|].
  rewrite <- File. exact (entry_contract_safe AllocationInputs _ _ _ _ Spec Safety).
Qed.
