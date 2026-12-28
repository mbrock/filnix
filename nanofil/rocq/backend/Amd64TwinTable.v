(** The compiler supplies a row for each instruction
    of the two guarded stores, the later stores and the
    return. Both guards send their failure edges to the
    same rows. We prove that the ordinary checker accepts
    this table for either frame layout. *)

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
  Amd64EmitPair Amd64PatchPath Amd64EmitBuffer Amd64OverlayCode Amd64OverlayTable Amd64EmitHalf
  Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinDistance Amd64EmitGuardStore Amd64AllocatedHome
  Amd64TwinStores.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition twin_main form x d y side ws :=
  twin_entry form ++ checked_write None 8 x ++
  second_setup form d ++ checked_write side 8 y ++
  flat_map (twin_lines form) ws ++ patch_exit.

Definition twin_rows form x d y side ws :=
  prologue_rows form ++ initial_rows form 8 x ++
  setup_rows form d 8 ++ second_rows form d 8 8 side y ++
  flat_map (selected_rows form d 8 8) ws ++ twin_return_rows form.

Definition twin_tail form := ins0 "ud2" [] :: twin_data form.

Definition twin_table form x d y side ws :=
  pair_rows patch_prefix (twin_rows form x d y side ws) (patch_gap 8)
    (failure_rows form) (twin_tail form).

Lemma twin_head_split form : twin_head form = patch_prefix ++ skipn 5 (twin_head form).
Proof.
  pose proof (firstn_skipn 5 (twin_head form)) as Pieces.
  assert (Prefix : firstn 5 (twin_head form) = patch_prefix)
    by now destruct form as [| |[]].
  now rewrite <- Prefix.
Qed.

Lemma twin_handler_split form :
  twin_handler form = label (patch_failure 8) :: failure_lines form ++ [ins0 "ud2" []].
Proof. destruct form as [| |[]]; vm_compute; reflexivity. Qed.

Lemma twin_pieces form x d y side ws :
  twin_listing form x d y side ws =
    patch_prefix ++ twin_main form x d y side ws ++ patch_gap 8 ++
    failure_lines form ++ twin_tail form.
Proof.
  unfold twin_listing, twin_payload, twin_main, twin_entry, checked_write,
    guarded_store_lines, patch_gap, twin_tail.
  rewrite twin_handler_split, twin_head_split at 1.
  rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.


Lemma tail_skips_label form target ws :
  skips_label target (flat_map (twin_lines form) ws) = true.
Proof.
  induction ws as [|[to x] ws IH]; [reflexivity|].
  cbn [flat_map]. rewrite skips_app, IH, andb_true_r.
  unfold twin_lines. cbn [snd]. now destruct (choose_store x).
Qed.

Lemma check_skips_label side target n x :
  skips_label target (checked_write side n x) = true.
Proof.
  unfold checked_write, guarded_store_lines. rewrite skips_app.
  cbn [field_store]. now destruct side as [[]|],(choose_store x).
Qed.

Lemma twin_failure form x d y side ws :
  label_pc (twin_listing form x d y side ws) (patch_failure 8) =
    Some (List.length patch_prefix + List.length (twin_main form x d y side ws) +
          List.length (patch_gap 8)).
Proof.
  set (before := patch_prefix ++ twin_main form x d y side ws ++ patch_exception).
  assert (Fresh : skips_label (patch_failure 8) before = true).
  { unfold before, twin_main.
    rewrite !skips_app, !check_skips_label, tail_skips_label.
    destruct form as [| |[]]; vm_compute; reflexivity. }
  pose proof (first_label _ _ (failure_lines form ++ twin_tail form) Fresh) as Label.
  rewrite twin_pieces. unfold before in Label. unfold patch_gap.
  rewrite <- !app_assoc in Label. rewrite <- !app_assoc. cbn [app].
  rewrite Label, !length_app. cbn [List.length]. f_equal. lia.
Qed.

Lemma twin_entry_symbol form x d y side ws :
  label_pc (twin_listing form x d y side ws) patch_entry = Some (List.length patch_prefix).
Proof. rewrite twin_pieces. reflexivity. Qed.


(** ## The body and the complete function

    The second guard can rely on the first because
    every fallthrough path reaches it with the first
    permission intact. A failure at either guard has
    enough information to run the common handler. *)

Lemma twin_body_checked code table pc form x d y side ws :
  (-2147483648 <= d <= 2147483647)%Z ->
  justified_second d side ->
  Forall (retained_store form) ws ->
  checked_edge weaker table (on_failure form) (label_pc code (patch_failure 8)) = true ->
  segment (twin_bounds form) code patch_cx table pc starts
    (twin_main form x d y side ws) (twin_rows form x d y side ws) None.
Proof.
  intros Fits Known Kept Handler.
  unfold twin_main,twin_rows.
  eapply segment_join; [apply enters_first|].
  eapply segment_join; [apply first_write; [lia|exact Handler]|].
  eapply segment_join; [now apply setup_segment|].
  eapply segment_join.
  - apply second_write; [lia|now apply second_justified|exact Handler].
  - apply stores_then_return; [lia|lia|exact Kept].
Qed.

Theorem twin_checked form x d y side ws :
  (-2147483648 <= d <= 2147483647)%Z ->
  justified_second d side ->
  Forall (retained_store form) ws ->
  abi_table (twin_bounds form) (twin_listing form x d y side ws) patch_entry (twin_cx form)
    (twin_table form x d y side ws) = true.
Proof.
  intros Fits Known Kept. unfold abi_table.
  assert (Name : cx_name (twin_cx form) = cx_name patch_cx) by now destruct form as [| |[]].
  rewrite (transfer_by_name _ _ _ patch_cx Name).
  fold (abi_table (twin_bounds form) (twin_listing form x d y side ws) patch_entry patch_cx).
  refine (pair_from_segments _ _ _ _ _ _ _ _ _ _ (twin_rows form x d y side ws)
    (failure_rows form) (on_failure form) (twin_pieces _ _ _ _ _ _)
    (twin_entry_symbol _ _ _ _ _ _) (twin_failure _ _ _ _ _ _) _ _).
  - intro table. apply reports_either.
  - intro table. now apply twin_body_checked.
Qed.
