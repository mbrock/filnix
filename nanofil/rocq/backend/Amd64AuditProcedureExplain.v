(** We explain a failed audit of one emitted procedure.
    The compiler checks the labels, the calling convention
    and memory accesses, and the depth of the x87 stack.
    The diagnostic follows those checks in the same order.

    At a return, the checker must establish that the callee
    restored each saved register. If a transfer fails that
    test, we list the registers that still need evidence. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64ProcedureLoop
  Amd64Labels Amd64ControlTargets Amd64Poll Amd64AuditWorld Amd64AuditState
  Amd64AuditClaims Amd64AuditDecode Amd64AuditSpans Amd64AuditRegisters
  Amd64AuditCheck Amd64AuditDirect Amd64AuditControl Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AuditInterface Amd64AuditX87 Amd64AuditCompiler
  Amd64AuditDiagnostic Amd64AuditRefusal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Restoring the caller's registers

    A register outside the caller's scratch set must
    again refer to its original input word. The missing
    list contains exactly the registers that failed this
    comparison. *)

Definition missing_saves k :=
  filter (fun r => negb (existsb (gpr_eqb r) caller_saved || at_input k r 0)) all_regs.

Lemma saves_complete k : missing_saves k = [] <-> saves_restored k = true.
Proof.
  unfold missing_saves, saves_restored. rewrite forallb_forall. split.
  - intros Missing r Member.
    destruct (existsb _ _ || at_input _ _ _) eqn:Test; [reflexivity|].
    assert (Seen : In r (missing_saves k)).
    { unfold missing_saves. apply filter_In. split; [exact Member|]. now rewrite Test. }
    unfold missing_saves in Seen. rewrite Missing in Seen. contradiction.
  - generalize all_regs. intros regs All.
    induction regs as [|r regs IH]; [reflexivity|]. cbn [filter].
    rewrite (All r (or_introl eq_refl)). apply IH. intros q Member. apply All. now right.
Qed.

Inductive abi_refusal :=
| Unrestored (regs : list gpr)
| NoPermission (why : refusal).

Definition abi_explanation a code cx pre pc op :=
  if check_saves pre op then
    option_map NoPermission (explain_check a code pc cx (learn a code pc cx pre) op)
  else Some (Unrestored (missing_saves pre)).

Lemma abi_explanation_spec a code cx pre pc op :
  abi_explanation a code cx pre pc op = None <->
  exists post, abi_transfer a code cx pc pre op = Some post.
Proof.
  unfold abi_explanation, abi_transfer, with_saves, audit_transfer.
  destruct (check_saves pre op); [|split; [discriminate|intros (? & Bad); discriminate]].
  pose proof (check_explained a code pc cx (learn a code pc cx pre) op) as Decision.
  destruct (explain_check _ _ _ _ _ _) as [why|] eqn:Reason.
  - split; [discriminate|]. intros (post & Accepted).
    destruct (check_permission _ _ _ _ _ _) as [stack|] eqn:Permitted; [|discriminate].
    exfalso. pose proof (proj2 Decision (ex_intro _ stack eq_refl)). discriminate.
  - destruct (proj1 Decision eq_refl) as (stack & Permitted).
    rewrite Permitted. split; [eexists|]; reflexivity.
Qed.

Lemma unrestored_nonempty a code cx pre pc op regs :
  abi_explanation a code cx pre pc op = Some (Unrestored regs) ->
  op = Return /\ regs = missing_saves pre /\ regs <> [].
Proof.
  unfold abi_explanation. destruct (check_saves pre op) eqn:Saved.
  - destruct (explain_check _ _ _ _ _ _); discriminate.
  - intro Found. injection Found as <-. destruct op; try discriminate.
    split; [reflexivity|]. split; [reflexivity|]. rewrite saves_complete. cbn [check_saves] in Saved. congruence.
Qed.

(** ## Checking the two tables

    The register analysis carries the facts needed for
    the current memory access. The x87 analysis uses just
    a count, so its diagnostic can report the depth at
    the failing line directly. *)

Definition explain_abi_line a code cx table pc :=
  match nth_error table pc, nth_error code pc with
  | Some (Some pre),Some l =>
      match audit_decode l with
      | Some op => abi_explanation a code cx pre pc op
      | None => None
      end
  | _,_ => None
  end.

Inductive procedure_issue :=
| DuplicateLabel
| InvalidTargets
| AbiFailure (issue : control_issue) (why : option abi_refusal)
| DepthFailure (issue : control_issue) (depth : option nat).

Definition abi_diagnostic rounds spec code :=
  let entry := symbol spec in
  let cx := context spec in
  let a := bounds spec in
  let transfer := abi_transfer a code cx in
  let table := infer_table rounds code entry starts weaker transfer common in
  match diagnose_control code entry starts weaker transfer table with
  | None => None
  | Some issue =>
      if known_abi rounds a code entry cx then None else
      let detail :=
        match issue with
        | RejectedLine pc RejectedTransfer => explain_abi_line a code cx table pc
        | _ => None
        end in
      Some (AbiFailure issue detail)
  end.

Definition depth_diagnostic rounds entry code :=
  let transfer := x87_depth 1 [poll_helper] in
  let table := infer_table rounds code entry 0 Nat.eqb transfer Nat.min in
  match diagnose_control code entry 0 Nat.eqb transfer table with
  | None => None
  | Some issue =>
      let depth :=
        match issue with
        | RejectedLine pc _ => nth pc table None
        | _ => None
        end in
      Some (DepthFailure issue depth)
  end.

Definition diagnose_procedure rounds spec code :=
  if unique_labels code then
    if checked_targets code (symbol spec) then
      match abi_diagnostic rounds spec code with
      | Some issue => Some issue
      | None => depth_diagnostic rounds (symbol spec) code
      end
    else Some InvalidTargets
  else Some DuplicateLabel.

Lemma abi_diagnostic_spec rounds spec code :
  abi_diagnostic rounds spec code = None <->
  audit_abi rounds (bounds spec) code (symbol spec) (context spec) = true.
Proof.
  unfold abi_diagnostic, audit_abi, plain_abi, abi_table. cbn zeta.
  pose proof (diagnose_control_spec code (symbol spec) starts weaker
    (abi_transfer (bounds spec) code (context spec))
    (infer_table rounds code (symbol spec) starts weaker
      (abi_transfer (bounds spec) code (context spec)) common)) as Same.
  destruct (known_abi _ _ _ _ _), (diagnose_control _ _ _ _ _ _),
    (check_control _ _ _ _ _ _); intuition discriminate.
Qed.

Lemma depth_diagnostic_spec rounds entry code :
  depth_diagnostic rounds entry code = None <-> audit_x87 rounds 1 [poll_helper] code entry = true.
Proof.
  unfold depth_diagnostic, audit_x87. cbn zeta.
  rewrite andb_true_iff, <- diagnose_control_spec.
  destruct (diagnose_control _ _ _ _ _ _); intuition discriminate.
Qed.

Theorem diagnose_procedure_spec rounds spec code :
  diagnose_procedure rounds spec code = None <-> check_procedure rounds spec code = true.
Proof.
  unfold diagnose_procedure, check_procedure.
  rewrite !andb_true_iff, <- abi_diagnostic_spec, <- depth_diagnostic_spec.
  destruct (unique_labels code), (checked_targets code (symbol spec)),
    (abi_diagnostic rounds spec code); intuition discriminate.
Qed.

(** A rejected ABI transfer always has a concrete reason.
    Its input facts come from the same table as the failed
    check, including the register restoration step. *)
Theorem abi_rejection rounds spec code pc detail :
  let a := bounds spec in
  let cx := context spec in
  let transfer := abi_transfer a code cx in
  let table := infer_table rounds code (symbol spec) starts weaker transfer common in
  abi_diagnostic rounds spec code = Some (AbiFailure (RejectedLine pc RejectedTransfer) detail) ->
  exists pre l op why, detail = Some why /\
    nth_error table pc = Some (Some pre) /\ nth_error code pc = Some l /\
    audit_decode l = Some op /\ transfer pc pre op = None /\
    abi_explanation a code cx pre pc op = Some why.
Proof.
  intros a cx transfer table. unfold abi_diagnostic. fold a cx transfer table.
  destruct (diagnose_control _ _ _ _ _ _) as [issue|] eqn:Bad; [|discriminate].
  destruct (known_abi _ _ _ _ _); [discriminate|].
  intro Found. injection Found as -> <-.
  destruct (diagnose_first_line _ _ _ _ _ _ _ _ Bad) as (pre & Slot & Issue & _).
  destruct (line_explained _ _ _ _ _ _ _ Issue) as (l & op & At & Decoded & Failed).
  cbn iota. unfold explain_abi_line. rewrite Slot, At, Decoded.
  destruct (abi_explanation _ _ _ _ _ _) as [why|] eqn:Cause.
  - exists pre,l,op,why. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Decoded
      (conj Failed Cause))))).
  - apply abi_explanation_spec in Cause as (post & Accepted).
    unfold transfer in Failed. congruence.
Qed.
