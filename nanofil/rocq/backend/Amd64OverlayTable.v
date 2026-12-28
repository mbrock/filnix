(** The saved lower bound and the failure link have
    moved within the frame. We compute new rows for the
    prologue and the failure path. The check and the
    stores can still use the same permission argument as
    before because the function name and calling convention
    have stayed the same. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64PatchPath Amd64EmitBuffer Amd64OverlayCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma transfer_by_name a code cx other :
  cx_name cx = cx_name other -> abi_transfer a code cx = abi_transfer a code other.
Proof.
  destruct cx, other. cbn [Layout.cx_name]. intro Same. subst. reflexivity.
Qed.

Definition over_prologue := skipn 5 over_header.
Definition over_entry_rows := local_rows patch_bounds_abi starts over_prologue.
Definition over_report := firstn 10 (skipn 1 over_handler).
Definition over_report_lines := over_report ++ [report_call].
Definition over_report_rows := closing_rows patch_bounds_abi patch_ready over_report.

Lemma enter_over code table pc :
  segment patch_bounds_abi code patch_cx table pc starts
    over_prologue over_entry_rows (Some patch_ready).
Proof. apply reaches_segment. vm_compute. reflexivity. Qed.

Lemma over_failed code table pc :
  segment patch_bounds_abi code patch_cx table pc patch_ready
    over_report_lines over_report_rows None.
Proof. unfold over_report_lines. apply closing_segment. reflexivity. Qed.


(** ## Retaining the permission

    The addition only writes R11. Neither the saved lower
    bound nor the address in R10 depends on that register.
    The same write permission therefore reaches the first
    field even when the addition becomes a move. *)

Lemma keep_span code table pc d :
  (0 <= d < 8)%Z ->
  segment patch_bounds_abi code patch_cx table pc (between_fields 8)
    [calculate d] [Some (between_fields 8)] (Some (between_fields 8)).
Proof.
  intro Range. each_byte d Range.
  all: eapply segment_weaken; [eapply segment_local; reflexivity|reflexivity].
Qed.

Definition over_main form d fs :=
  over_prologue ++ buffer_guard 8 ++ store_lines form ++ [calculate d] ++
    flat_map field_lines fs ++ patch_exit.

Definition over_rows form fs :=
  over_entry_rows ++ buffer_checks 8 ++ first_rows 8 form ++ [Some (between_fields 8)] ++
    flat_map (field_rows 8) fs ++ return_rows.

Definition over_tail := ins0 "ud2" [] :: over_data.
Definition over_table form fs :=
  pair_rows patch_prefix (over_rows form fs) (patch_gap 8) over_report_rows over_tail.

Lemma over_size form d fs :
  List.length (over_rows form fs) = List.length (over_main form d fs).
Proof.
  pose proof (main_size 8 form fs) as Same.
  unfold over_rows, over_main, main_rows, patch_main in *.
  rewrite !length_app in *.
  change (List.length over_entry_rows) with (List.length entry_rows).
  change (List.length over_prologue) with (List.length patch_prologue).
  unfold buffer_guard, buffer_checks. cbn [List.length] in *. lia.
Qed.

Lemma over_pieces form d fs :
  over_listing form d fs =
    patch_prefix ++ over_main form d fs ++ patch_gap 8 ++ over_report_lines ++ over_tail.
Proof.
  unfold over_listing, over_main, patch_gap, over_tail, buffer_guard.
  change over_header with (patch_prefix ++ over_prologue).
  change over_handler with
    (label (patch_failure 8) :: over_report_lines ++ [ins0 "ud2" []]).
  rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.


(** ## Closing both paths

    All three conditional branches go to the common
    reporter. We locate its label after the last store.
    On the fallthrough path the full guard supplies the
    span used by the first store and all its successors. *)

Lemma over_failure form d fs :
  label_pc (over_listing form d fs) (patch_failure 8) =
    Some (List.length patch_prefix + List.length (over_main form d fs) +
          List.length (patch_gap 8)).
Proof.
  set (before := patch_prefix ++ over_main form d fs ++ patch_exception).
  assert (Fresh : skips_label (patch_failure 8) before = true).
  { unfold before, over_main. rewrite !skips_app, fields_skip_label.
    unfold calculate. destruct form, (d =? 0)%Z; reflexivity. }
  pose proof (first_label _ _ (over_report_lines ++ over_tail) Fresh) as Label.
  rewrite over_pieces. unfold before in Label. unfold patch_gap.
  rewrite <- !app_assoc in Label. rewrite <- !app_assoc. cbn [app].
  rewrite Label, !length_app. cbn [List.length]. f_equal. lia.
Qed.

Lemma over_guard_position form d fs :
  placed (over_listing form d fs) (List.length patch_prefix + List.length over_prologue)
    (buffer_guard 8).
Proof.
  unfold over_listing, buffer_guard.
  change (List.length patch_prefix + List.length over_prologue) with (List.length over_header).
  apply placed_slice.
Qed.

Lemma over_main_segment form d fs table :
  (0 <= d < 8)%Z -> Forall (inside 8) fs -> fits_store form = true ->
  let code := over_listing form d fs in
  checked_edge weaker table patch_ready (label_pc code (patch_failure 8)) = true ->
  segment patch_bounds_abi code patch_cx table (List.length patch_prefix) starts
    (over_main form d fs) (over_rows form fs) None.
Proof.
  intros Range Fields Fits code Handler.
  assert (Supported : supported_check 8 1) by (split; [lia|now left]).
  destruct (full_segment patch_bounds_abi code patch_cx table _ patch_ready RCX 8 Write 1
    Supported eq_refl eq_refl eq_refl (over_guard_position form d fs) Handler)
    as [Guard Grant].
  unfold over_main, over_rows.
  eapply segment_join; [apply enter_over|].
  eapply segment_join; [exact Guard|].
  eapply segment_join.
  - exact (first_segment _ _ _ 8 _ ltac:(lia) Fits (Grant (Origin RDX 0) eq_refl)).
  - eapply segment_join; [now apply keep_span|apply fields_return; [lia|assumption]].
Qed.

Theorem over_checked form d fs :
  (0 <= d < 8)%Z -> Forall (inside 8) fs -> fits_store form = true ->
  abi_table patch_bounds_abi (over_listing form d fs) patch_entry over_cx
    (over_table form fs) = true.
Proof.
  intros Range Fields Fits.
  unfold abi_table. rewrite (transfer_by_name _ _ over_cx patch_cx eq_refl).
  fold (abi_table patch_bounds_abi (over_listing form d fs) patch_entry patch_cx).
  assert (Entry : label_pc (over_listing form d fs) patch_entry =
                  Some (List.length patch_prefix)) by reflexivity.
  refine (pair_checked patch_bounds_abi _ patch_cx patch_entry _ _ _ _ _ _ (over_rows form fs) over_report_rows patch_ready
    (over_pieces form d fs) Entry (over_failure form d fs) (over_size form d fs) _ _).
  - apply over_failed.
  - now apply over_main_segment.
Qed.
