(** We explain individual accesses when an allocation
    report certifies additional procedures. The compiler
    and the contract scan each run once. We can retain
    evidence for an earlier entry even if a later entry
    makes the report refuse the file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Labels
  Amd64Compiled Amd64CompiledMemory Amd64AuditInterface Amd64AuditCompiler
  Amd64AuditCompilerExplain Amd64AuditContracts Amd64AuditContractReport
  Amd64AllocCursorScan Amd64AllocCursorFile Amd64AllocCursorReport
  Amd64AllocCursorCompiler Amd64AllocCursorSite Amd64AllocCursorSites.
Import ListNotations.
Local Open Scope list_scope.

(** ## Requesting the extra information

    An assembly command can use the compact report.
    A reader who wants to inspect the additional sites
    gets the same answer and an optional list of operands. *)

Definition report_alloc_details rounds (final : unit -> option Syntax.module) (result : compiled) :=
  match result with
  | Refused why => ((RejectedContracts (CompilerRefused why),[]),[])
  | Outside why => ((RejectedContracts (CompilerOutside why),[]),[])
  | Pieces ps =>
      match force_pieces ps, final tt with
      | None,_ => ((RejectedContracts EmissionFailed,[]),[])
      | Some _,None => ((RejectedContracts MissingFinalModule,[]),[])
      | Some outputs,Some md =>
          let '(answer,extra) := audit_results rounds md outputs in
          ((finish_results md outputs answer,extra),allocation_sites rounds md outputs extra)
      end
  end.

Definition compile_alloc_details rounds mode source :=
  report_alloc_details rounds (fun _ => final_module mode source)
    (compile_allocated_checks mode source).

Definition cc_alloc_details rounds mode source :=
  report_alloc_details rounds (fun _ => final_module mode source)
    (cc_allocated_checks mode source).

Definition optimized_alloc_details rounds mode source :=
  report_alloc_details rounds (fun _ => checked_final mode source)
    (checked_lines_allocated_checks mode source).

Theorem details_preserve_report rounds final result :
  fst (report_alloc_details rounds final result) = report_alloc_contracts rounds final result.
Proof.
  unfold report_alloc_details, report_alloc_contracts.
  destruct result as [| |parts]; try reflexivity.
  destruct (force_pieces _), (final tt); try reflexivity.
  destruct (audit_results _ _ _). reflexivity.
Qed.

Theorem details_preserve_success rounds final result md outputs cs :
  report_contracts rounds final result = AcceptedContracts md outputs cs ->
  report_alloc_details rounds final result = ((AcceptedContracts md outputs cs,[]),[]).
Proof.
  unfold report_contracts, report_alloc_details.
  destruct result as [| |parts]; try discriminate.
  destruct (force_pieces _) as [pieces|]; [|discriminate].
  destruct (final tt) as [accepted|]; [|discriminate].
  destruct (audit_contracts _ _ _) as [found|] eqn:Checked; [|discriminate].
  intro Done. injection Done as <- <- <-. now rewrite (audited_preserved _ _ _ _ Checked).
Qed.

(** ## Every site that the reader sees

    The site identifies a reused IR operation and its
    matching operand in ordinary assembly. The guarantee
    applies to every visit from the named entry. A
    refusal does not authorize running the whole file. *)

Lemma details_file rounds final result report extra sites s :
  report_alloc_details rounds final result = ((report,extra),sites) ->
  In s sites ->
  exists ps md outputs answer,
    result = Pieces ps /\ force_pieces ps = Some outputs /\ final tt = Some md /\
    audit_results rounds md outputs = (answer,extra) /\
    report = finish_results md outputs answer /\
    sites = allocation_sites rounds md outputs extra.
Proof.
  unfold report_alloc_details.
  destruct result as [| |parts]; try solve [intro Done; injection Done as <- <- <-; contradiction].
  destruct (force_pieces _) as [pieces|] eqn:Forced;
    [|intro Done; injection Done as <- <- <-; contradiction].
  destruct (final tt) as [accepted|] eqn:Final;
    [|intro Done; injection Done as <- <- <-; contradiction].
  destruct (audit_results _ _ _) as [answer marks] eqn:Scan.
  intro Done. injection Done as <- <- <-. intro Member.
  exists parts,accepted,pieces,answer. now repeat split.
Qed.

Theorem certified_detail rounds mode source final result report extra sites s :
  result_build mode source final result ->
  report_alloc_details rounds final result = ((report,extra),sites) ->
  In s sites ->
  In (site_item s,site_entry s) extra /\
  exists md outputs answer,
    final tt = Some md /\ result = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs /\
    memory_guarantees md outputs /\
    audit_results rounds md outputs = (answer,extra) /\
    report = finish_results md outputs answer /\ site_certified md outputs s.
Proof.
  intros Path Report Member.
  destruct (details_file _ _ _ _ _ _ _ Report Member)
    as (ps & md & outputs & answer & Build & Forced & Final & Checked & Response & ->).
  destruct (result_build_valid _ _ _ _ _ _ Path Build Forced) as (m & Same & -> & IR).
  rewrite Final in Same. injection Same as <-.
  destruct (allocation_sites_sound _ _ _ _ _ _ (all_positions _ _ IR) Checked Member)
    as [Marker Payload].
  split; [exact Marker|]. exists md,outputs,answer.
  split; [exact Final|]. split; [exact Build|]. split; [exact Forced|].
  exact (conj IR (conj Checked (conj Response Payload))).
Qed.
