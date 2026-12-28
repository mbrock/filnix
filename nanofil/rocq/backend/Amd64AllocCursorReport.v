(** We run the allocation extension on exactly the
    pieces emitted by the ordinary compiler. We return
    assembly only when every procedure passes. We can
    still tell the caller which procedures gained a proof
    if another procedure in the file fails. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64CompiledMemory Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditCompilerExplain Amd64AuditSelected Amd64AuditContracts
  Amd64AuditContractReport Amd64AuditContractSafety Amd64AuditOptimized
  Amd64AllocCursorEntry Amd64AllocCursorScan Amd64AllocCursorFile.
Import ListNotations.
Local Open Scope list_scope.

(** ## The report

    We return the ordinary result type with a list
    of item indices and entry names. We never include
    code in the list. A compiler error or a failed
    file check gives an empty list. *)

Definition finish_results md outputs (answer : list (option entry_contract) + compiler_issue) :=
  match answer with
  | inl cs => AcceptedContracts md outputs cs
  | inr why => RejectedContracts why
  end.

Definition report_alloc_contracts rounds (final : unit -> option Syntax.module) (result : compiled) :=
  match result with
  | Refused why => (RejectedContracts (CompilerRefused why),[])
  | Outside why => (RejectedContracts (CompilerOutside why),[])
  | Pieces ps =>
      match force_pieces ps, final tt with
      | None,_ => (RejectedContracts EmissionFailed,[])
      | Some _,None => (RejectedContracts MissingFinalModule,[])
      | Some outputs,Some md =>
          let '(answer,extra) := audit_results rounds md outputs in
          (finish_results md outputs answer,extra)
      end
  end.

Definition compile_alloc_contracts rounds mode source :=
  report_alloc_contracts rounds (fun _ => final_module mode source)
    (compile_allocated_checks mode source).

Definition cc_alloc_contracts rounds mode source :=
  report_alloc_contracts rounds (fun _ => final_module mode source)
    (cc_allocated_checks mode source).

Definition optimized_alloc_contracts rounds mode source :=
  report_alloc_contracts rounds (fun _ => checked_final mode source)
    (checked_lines_allocated_checks mode source).

Theorem report_preserved rounds final result md outputs cs :
  report_contracts rounds final result = AcceptedContracts md outputs cs ->
  report_alloc_contracts rounds final result = (AcceptedContracts md outputs cs,[]).
Proof.
  unfold report_contracts, report_alloc_contracts.
  destruct result as [| |parts]; try discriminate.
  destruct (force_pieces _) as [pieces|]; [|discriminate].
  destruct (final tt) as [accepted|]; [|discriminate].
  destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Done. injection Done as <- <- <-. now rewrite (audited_preserved _ _ _ _ Checked).
Qed.

(** ## A complete success

    The [[validator]] covers every IR access. The
    machine proofs cover the instructions of every
    typed entry under its reported caller contract. *)

Record result_program rounds md outputs cs extra : Prop := {
  result_memory : memory_guarantees md outputs;
  result_labels : NoDup (symbolic_labels (output_lines outputs));
  result_complete : forall l, In l (output_lines outputs) -> is_todo l = false;
  result_entries : checked_entries md outputs cs;
  result_guarantee : contract_guarantee md outputs cs;
  result_checked : audit_results rounds md outputs = (inl cs,extra);
  result_additions : additional_entries rounds md outputs extra
}.

Lemma result_program_sound rounds md outputs cs extra :
  memory_guarantees md outputs ->
  audit_results rounds md outputs = (inl cs,extra) ->
  result_program rounds md outputs cs extra.
Proof.
  intros IR Pass. pose proof Pass as Checked. unfold audit_results in Checked. cbv zeta in Checked.
  destruct (unique_labels _) eqn:Global; [|discriminate].
  destruct (existsb _ _) eqn:Ready; [discriminate|].
  constructor; [exact IR|now apply unique_labels_spec| | | |exact Pass|].
  - intros l Member. destruct (is_todo l) eqn:Todo; [|reflexivity].
    assert (Bad : existsb is_todo (output_lines outputs) = true).
    { apply existsb_exists. exists l. now split. } congruence.
  - exact (results_entries _ _ _ _ _ Pass).
  - exact (results_safe _ _ _ _ _ Pass).
  - exact (additional_entries_sound _ _ _ _ _ Pass).
Qed.

(** ## Retaining the compiler inputs

    We recover the inputs to the checker from either
    a complete success or a named addition. In the
    second case the answer can still be a refusal. *)

Theorem report_success rounds final result md outputs cs extra :
  report_alloc_contracts rounds final result = (AcceptedContracts md outputs cs,extra) ->
  exists ps, result = Pieces ps /\ force_pieces ps = Some outputs /\ final tt = Some md /\
    audit_results rounds md outputs = (inl cs,extra).
Proof.
  unfold report_alloc_contracts. destruct result as [| |parts]; try discriminate.
  destruct (force_pieces _) as [pieces|] eqn:Forced; [|discriminate].
  destruct (final tt) as [accepted|] eqn:Final; [|discriminate].
  destruct (audit_results _ _ _) as [[found|] sites] eqn:Scan; [|discriminate].
  intro Done. injection Done as <- <- <- <-. exists parts. now repeat split.
Qed.

Theorem report_extra rounds final result report extra item entry :
  report_alloc_contracts rounds final result = (report,extra) ->
  In (item,entry) extra ->
  exists ps md outputs answer,
    result = Pieces ps /\ force_pieces ps = Some outputs /\ final tt = Some md /\
    audit_results rounds md outputs = (answer,extra) /\ report = finish_results md outputs answer.
Proof.
  unfold report_alloc_contracts.
  destruct result as [| |parts]; try solve [intro Done; injection Done as <- <-; contradiction].
  destruct (force_pieces _) as [pieces|] eqn:Forced;
    [|intro Done; injection Done as <- <-; contradiction].
  destruct (final tt) as [accepted|] eqn:Final;
    [|intro Done; injection Done as <- <-; contradiction].
  destruct (audit_results _ _ _) as [answer sites] eqn:Scan.
  intro Done. injection Done as <- <-. intro Member.
  exists parts,accepted,pieces,answer. now repeat split.
Qed.
