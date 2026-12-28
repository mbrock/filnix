(** We collect the operand evidence for the additional
    entries of an allocation report. We inspect only
    those entries and compute one table for each of
    them. A report that keeps all the original contracts
    needs no additional table. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64Labels Amd64StaticUsesMapped
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64AuditPiece
  Amd64AuditModule Amd64AuditSelected Amd64AuditContracts
  Amd64AuditAlloc Amd64AuditAllocCall Amd64AuditAllocCompiler
  Amd64AllocCursor Amd64AllocCursorEntry Amd64AllocCursorScan
  Amd64AllocCursorFile Amd64AllocCursorSite Amd64AllocCursorRows.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Sites in one procedure

    The earlier scan established that this table
    satisfies the control checks. We reuse the same
    entries at all the reused accesses in the procedure. *)

Definition sites_for_result rounds md outputs (mark : nat * string) :=
  let '(item,entry) := mark in
  match nth_error md item, nth_error outputs item with
  | Some (IFunc f),Some [code] =>
      match function_interface (module_symbols md) f with
      | Some spec =>
          let rules := result_rules md f in
          let table := result_rows rounds rules (bounds spec) code entry (context spec) in
          let before := List.length (lines_before outputs item) in
          result_sites md item entry before f code table
      | None => []
      end
  | _,_ => []
  end.

Definition allocation_sites rounds md outputs extra :=
  flat_map (sites_for_result rounds md outputs) extra.

Lemma local_site rounds md outputs item p s :
  mapped_positions md outputs ->
  select_result rounds md outputs item = Some p ->
  In s (sites_for_result rounds md outputs (item,symbol (entry_spec p))) ->
  site_item s = item /\ site_entry s = symbol (entry_spec p) /\
  exists pc,
    site_pc s = List.length (lines_before outputs item) + pc /\
    reported_reuse md outputs (entry_function p) s pc /\
    site_shape (entry_code p) pc s /\
    site_visits (bounds (entry_spec p)) (symbol (entry_spec p)) (entry_code p) pc s.
Proof.
  intros Positions Selected.
  destruct (select_entry_for_sound _ _ _ _ _ _ _ Selected)
    as ((Fn & Piece & Interface & _) & _ & Check).
  apply andb_true_iff in Check as [_ Passed].
  destruct (results_checked _ _ _ _ _ _ Passed) as [Free Table].
  unfold sites_for_result. rewrite Fn, Piece, Interface. intro Member.
  destruct (result_sites_test _ _ _ _ _ _ _ _ _ Positions Fn Member)
    as (Item & Entry & pc & Global & Source & Test).
  split; [exact Item|]. split; [exact Entry|]. exists pc.
  split; [exact Global|]. split; [exact Source|].
  exact (site_test_sound _ _ _ _ _ _ _ _ (result_rules_ok _ _) Free Table Test).
Qed.

(** ## Sites in the whole file

    A visit to the payload instruction depends on
    an earlier visit to the allocating call. The same
    shift puts both instructions at their positions
    in the complete file. *)

Lemma allocation_in_trace before code after rt hs entry a w tick e :
  unique_labels (before ++ code ++ after) = true ->
  allocation_occurred rt (piece_choices before hs) entry code a w tick e ->
  allocation_occurred rt hs entry (before ++ code ++ after) a w tick e.
Proof.
  intros Unique (Event & Done & time & pc & l & Earlier & Seen & At & Decode & Step).
  split; [exact Event|]. split; [exact Done|].
  exists time,(List.length before + pc),l. split; [exact Earlier|].
  split; [exact (allocation_visit _ _ _ _ _ _ _ _ _ _ Unique Seen)|].
  rewrite piece_line by (apply nth_error_Some; congruence). now repeat split.
Qed.

Lemma site_in_file before code after a entry pc s :
  unique_labels (before ++ code ++ after) = true ->
  piece_confined before code after entry ->
  site_shape code pc s -> site_visits a entry code pc s ->
  site_shape (before ++ code ++ after) (List.length before + pc) s /\
  site_visits a entry (before ++ code ++ after) (List.length before + pc) s.
Proof.
  intros Unique Confined (l & op & Here & Shape) Local. split.
  - exists l,op. rewrite piece_line by (apply nth_error_Some; congruence). now split.
  - intros w rt hs Layout Poll Handler tick v Seen.
    destruct (Confined _ _ _ _ _ _ Seen) as (off & Same & _ & Visit).
    apply Nat.add_cancel_l in Same. subst off.
    destruct (Local _ _ _ Layout Poll Handler _ _ Visit) as (e & Earlier & Payload).
    exists e. split; [|exact Payload]. exact (allocation_in_trace _ _ _ _ _ _ _ _ _ _ Unique Earlier).
Qed.

(** Both the IR range and the operand refer to this
    function. Even when the report rejects the module,
    the PC counts lines in the complete ordinary output,
    without dropping any other procedure. *)

Definition site_certified md outputs s :=
  let file := output_lines outputs in
  exists f spec pc,
    nth_error md (site_item s) = Some (IFunc f) /\
    function_interface (module_symbols md) f = Some spec /\
    symbol spec = site_entry s /\
    site_pc s = List.length (lines_before outputs (site_item s)) + pc /\
    reported_reuse md outputs f s pc /\
    site_shape file (site_pc s) s /\
    site_visits (bounds spec) (site_entry s) file (site_pc s) s.

Theorem allocation_sites_sound rounds md outputs answer extra s :
  mapped_positions md outputs ->
  audit_results rounds md outputs = (answer,extra) ->
  In s (allocation_sites rounds md outputs extra) ->
  In (site_item s,site_entry s) extra /\ site_certified md outputs s.
Proof.
  intros Positions Scan. unfold allocation_sites. rewrite in_flat_map.
  intros ([item entry] & Marker & Member).
  destruct (additional_result _ _ _ _ _ _ _ Scan Marker)
    as (p & why & Selected & <- & _).
  destruct (local_site _ _ _ _ _ _ Positions Selected Member)
    as (Item & Entry & pc & Offset & Source & Shape & Visits).
  destruct (select_result_sound _ _ _ _ _ Selected)
    as ((Fn & _ & Spec & File) & (Whole & Unique & _ & Confined & _) & _).
  split; [now rewrite Item, Entry|]. unfold site_certified. cbv zeta.
  exists (entry_function p),(entry_spec p),pc. rewrite Item, Entry.
  split; [exact Fn|]. split; [exact Spec|]. split; [reflexivity|].
  split; [exact Offset|]. split; [exact Source|].
  rewrite Offset, <- File, Whole. rewrite Whole in Unique.
  exact (site_in_file _ _ _ _ _ _ _ Unique Confined Shape Visits).
Qed.
