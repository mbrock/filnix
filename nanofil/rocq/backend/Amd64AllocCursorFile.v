(** We prove that the additional allocation check gives
    the same contract as the original one. Every accepted
    procedure also passes the checks that keep branches
    within its own piece of the file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Compile Amd64Labels
  Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditSelected Amd64AuditContracts Amd64AuditContractReport
  Amd64AuditContractSafety Amd64AuditAlloc Amd64AllocCursorEntry Amd64AllocCursorScan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The reason for acceptance

    An allocation procedure can pass either test. Other
    contracts still require the original test. We verify
    the helper list for the reported contract in both
    cases. *)

Lemma fallback_success rounds md sy lines it piece entry :
  result_fallback rounds md sy lines it piece = Some entry ->
  exists f spec code,
    it = IFunc f /\ function_interface sy f = Some spec /\ piece = [code] /\
    symbol spec = entry /\ common_checks allocation_helpers rounds spec code = true /\
    result_entry rounds md (SelectedEntry f spec code lines) = true.
Proof.
  unfold result_fallback.
  destruct it as [f| | |]; try discriminate.
  destruct piece as [|code [|extra rest]]; try discriminate.
  destruct (existsb _ _); [|discriminate].
  destruct (function_interface _ _) as [spec|] eqn:Spec; [|discriminate].
  destruct (_ && _) eqn:Passed; [|discriminate].
  intro Name. injection Name as <-. apply andb_true_iff in Passed.
  exists f,spec,code. exact (conj eq_refl (conj Spec (conj eq_refl (conj eq_refl Passed)))).
Qed.

Definition contract_test rounds md c p :=
  check_contract rounds c p ||
  match c with AllocationInputs => result_entry rounds md p | _ => false end.

Lemma accepted_piece rounds md sy lines item f piece c marker :
  try_result rounds md sy lines item (IFunc f) piece = inl (c,marker) ->
  exists spec code kind,
    function_interface sy f = Some spec /\ piece = [code] /\ c = Some kind /\
    common_checks (contract_helpers kind) rounds spec code = true /\
    contract_test rounds md kind (SelectedEntry f spec code lines) = true.
Proof.
  unfold try_result. destruct (piece_contract _ _ _ _ _ _ _) as [chosen|] eqn:Ordinary.
  - intro Pass. injection Pass as <- <-. unfold piece_contract in Ordinary.
    destruct (function_interface sy f) as [spec|] eqn:Spec; [|discriminate].
    destruct piece as [|code [|extra rest]]; try discriminate.
    destruct (choose_contract _ _) as [kind|] eqn:Basic; [|discriminate].
    injection Ordinary as <-. destruct (chosen_contract _ _ _ Basic) as [Common Good].
    exists spec,code,kind. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Common|].
    unfold contract_test. now rewrite Good.
  - destruct (result_fallback _ _ _ _ _ _) as [entry|] eqn:Fresh; [|discriminate].
    intro Pass. injection Pass as <- <-.
    destruct (fallback_success _ _ _ _ _ _ _ Fresh)
      as (g & spec & code & Same & Interface & -> & _ & Common & Good).
    injection Same as <-. exists spec,code,AllocationInputs.
    split; [exact Interface|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Common|]. unfold contract_test. now rewrite Good, orb_true_r.
Qed.

(** ## Execution in the complete file

    We recover the exact piece and the caller contract
    at each function index. The checked branch targets
    and stack depths supply the same control guarantees
    for both routes. *)

Lemma contract_test_sound rounds md outputs item p c :
  selected_control_for (contract_helpers c) outputs item p ->
  function_interface (module_symbols md) (entry_function p) = Some (entry_spec p) ->
  contract_test rounds md c p = true ->
  entry_safe c (module_symbols md) (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros Control Interface Check. apply orb_true_iff in Check as [Basic|Fresh].
  - exact (contract_sound _ _ _ _ _ _ Control Interface Basic).
  - destruct c; try discriminate.
    exact (allocation_in_file _ _ _ _ Control (result_permissions _ _ _ Interface Fresh)).
Qed.

Theorem results_entries rounds md outputs cs extra :
  audit_results rounds md outputs = (inl cs,extra) ->
  checked_entries md outputs cs.
Proof.
  unfold audit_results. cbv zeta.
  destruct (unique_labels _) eqn:Global; [|discriminate].
  destruct (existsb _ _); [discriminate|].
  intros Scan item f At.
  destruct (scanned_result _ _ _ _ _ _ _ _ _ _ _ Scan At) as (piece & c & marker & Found & Choice & Test).
  destruct (accepted_piece _ _ _ _ _ _ _ _ _ Test) as (spec & code & kind & Interface & -> & -> & Common & Good).
  unfold common_checks in Common. rewrite !andb_true_iff in Common.
  destruct Common as ((_ & Targets) & Floating).
  set (p := SelectedEntry f spec code (output_lines outputs)).
  assert (Selected : select_entry_for (contract_helpers kind) rounds (contract_test rounds md kind)
      md outputs item = Some p).
  { unfold select_entry_for. rewrite At, Found, Interface. unfold test_entry_for.
    cbn [entry_file entry_code entry_spec]. now rewrite Global, Targets, Floating, Good. }
  destruct (select_entry_for_sound _ _ _ _ _ _ _ Selected) as (_ & Control & Checked).
  exists spec,code,kind. split; [exact Choice|]. split; [exact Interface|]. split; [exact Found|].
  split; [exact Control|]. exact (contract_test_sound _ _ _ _ _ _ Control Interface Checked).
Qed.

Corollary results_safe rounds md outputs cs extra :
  audit_results rounds md outputs = (inl cs,extra) ->
  contract_guarantee md outputs cs.
Proof.
  intros Scan item f At.
  destruct (results_entries _ _ _ _ _ Scan _ _ At)
    as (spec & code & c & Choice & Spec & _ & _ & Safe).
  exists spec,c. exact (conj Choice (conj Spec (entry_contract_safe _ _ _ _ _ Spec Safe))).
Qed.

(** ## Explaining a partial result

    A later item can fail the checker. A marked item
    still comes with the whole-file proof for a call
    to its own entry. No claim follows for an entry
    that the checker has yet to visit. *)

Theorem additional_result rounds md outputs answer extra item entry :
  audit_results rounds md outputs = (answer,extra) ->
  In (item,entry) extra ->
  exists p why,
    select_result rounds md outputs item = Some p /\
    symbol (entry_spec p) = entry /\ choose_contract rounds p = inr why.
Proof.
  unfold audit_results. cbv zeta.
  destruct (unique_labels _) eqn:Global; [|intro Done; injection Done as <- <-; contradiction].
  destruct (existsb _ _); [intro Done; injection Done as <- <-; contradiction|].
  intros Scan Marker.
  destruct (scanned_extra _ _ _ _ _ _ _ _ _ _ _ Scan Marker)
    as (k & it & piece & -> & At & Here & [refusal Ordinary] & Fresh).
  destruct (fallback_success _ _ _ _ _ _ _ Fresh)
    as (f & spec & code & -> & Interface & -> & Name & Common & Good).
  unfold piece_contract in Ordinary. rewrite Interface in Ordinary.
  destruct (choose_contract _ _) as [c|why] eqn:Original; [discriminate|].
  exists (SelectedEntry f spec code (output_lines outputs)),why. split; [|now split].
  unfold common_checks in Common. rewrite !andb_true_iff in Common.
  destruct Common as ((_ & Targets) & Floating).
  unfold select_result, select_entry_for. rewrite Nat.add_0_l, At, Here, Interface.
  unfold test_entry_for. cbn [entry_file entry_code entry_spec]. now rewrite Global, Targets, Floating, Good.
Qed.

Definition additional_entries rounds md outputs extra :=
  forall item entry, In (item,entry) extra ->
  exists p why,
    selected_at md outputs item p /\ symbol (entry_spec p) = entry /\
    choose_contract rounds p = inr why /\
    selected_control_for allocation_helpers outputs item p /\
    contract_safe_entry AllocationInputs (module_symbols md) (entry_function p)
      (entry_spec p) (output_lines outputs).

Theorem additional_entries_sound rounds md outputs answer extra :
  audit_results rounds md outputs = (answer,extra) ->
  additional_entries rounds md outputs extra.
Proof.
  intros Scan item entry Marker.
  destruct (additional_result _ _ _ _ _ _ _ Scan Marker)
    as (p & why & Selected & Name & Failed).
  destruct (select_result_sound _ _ _ _ _ Selected) as (At & Control & _ & Whole).
  exists p,why. split; [exact At|]. split; [exact Name|]. split; [exact Failed|].
  split; [exact Control|].
  destruct At as (_ & _ & Spec & File). rewrite <- File.
  exact (entry_contract_safe AllocationInputs _ _ _ _ Spec Whole).
Qed.
