(** We assemble the certificate for a sequence of
    stores with full checks. Each check can use the
    handler for its own width. We show that the
    checker accepts the table for every allocation
    the compiler selects for this family. *)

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
  Amd64TwinStores Amd64TwinTable Amd64EmitLinks Amd64EmitGraph
  Amd64WriteChecks Amd64WriteLayout Amd64WriteBody Amd64WriteKinds Amd64WriteCode
  Amd64WriteHandlers Amd64WriteRepeat.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition write_main form x d y n m steps :=
  twin_entry form ++ checked_write None n x ++
  second_address form d ++ checked_write None m y ++
  flat_map (repeated_lines form) steps ++ patch_exit.

Definition write_rows_for_body form x d y n m steps :=
  prologue_rows form ++ initial_rows form n x ++
  write_setup_rows form d n ++ second_rows form d n m None y ++
  flat_map (repeated_rows form d n m) steps ++ twin_return_rows form.

Definition write_table form x d y n m steps :=
  report_table form (write_main form x d y n m steps)
    (write_rows_for_body form x d y n m steps) (write_kinds n m steps).

Lemma write_pieces form x d y n m steps :
  write_listing form x d y n m steps =
    patch_prefix ++ write_main form x d y n m steps ++ writes_after form (write_kinds n m steps).
Proof.
  unfold write_listing, write_main, twin_entry, write_payload, checked_write, guarded_store_lines.
  rewrite twin_head_split at 1.
  rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.

Lemma repeated_skip form target steps :
  skips_label target (flat_map (repeated_lines form) steps) = true.
Proof.
  induction steps as [|[again [to x]] steps IH]; [reflexivity|].
  cbn [flat_map]. rewrite skips_app, IH, andb_true_r.
  unfold repeated_lines, twin_lines. cbn [fresh write snd].
  now destruct again,(choose_store x).
Qed.

Lemma write_skip form x d y n m steps target :
  skips_label target (twin_entry form) = true ->
  skips_label target (write_main form x d y n m steps) = true.
Proof.
  intro Prologue. unfold write_main.
  rewrite !skips_app, !check_skips_label, repeated_skip, Prologue.
  unfold second_address. destruct (d =? 0)%Z,form as [| |[]]; reflexivity.
Qed.

Lemma write_names form x d y n m steps :
  body_names (write_main form x d y n m steps) (write_kinds n m steps).
Proof.
  split.
  - apply write_skip. now destruct form as [| |[]].
  - intros k _. apply write_skip. now destruct form as [| |[]].
Qed.

Lemma main_opens form x d y n m steps :
  write_main form x d y n m steps <> [] /\
  hd_error (write_rows_for_body form x d y n m steps) = Some (Some starts).
Proof.
  destruct form as [| |[]]; split.
  all: first [discriminate|reflexivity].
Qed.


(** ## Checking the body

    The membership proof for each handler comes from
    the plan. Later stores only need a further handler
    if some store actually performs a fresh check. *)

Lemma write_main_checked form x d y n m steps code table pc :
  (-2147483648 <= d <= 2147483647)%Z ->
  (8 <= n <= 2147483647)%Z -> (8 <= m <= 2147483647)%Z ->
  Forall (retained_store form) (map write steps) ->
  report_edges form code table (write_kinds n m steps) ->
  segment (twin_bounds form) code patch_cx table pc starts
    (write_main form x d y n m steps) (write_rows_for_body form x d y n m steps) None.
Proof.
  intros Fits First Second Kept Edges.
  unfold write_main,write_rows_for_body.
  eapply segment_join; [apply enters_first|].
  eapply segment_join.
  - apply first_write; [exact First|].
    apply Edges, write_kinds_spec. right. now right.
  - eapply segment_join; [now apply next_address|].
    eapply segment_join.
    + apply second_write; [exact Second|reflexivity|].
      apply Edges, write_kinds_spec. right. now left.
    + apply writes_then_return; [lia|lia|assumption|].
      intro Fresh. apply Edges, write_kinds_spec. left. now split.
Qed.

Theorem write_checked form x d y n m steps :
  (-2147483648 <= d <= 2147483647)%Z ->
  (8 <= n <= 2147483647)%Z -> (8 <= m <= 2147483647)%Z ->
  Forall (retained_store form) (map write steps) ->
  abi_table (twin_bounds form) (write_listing form x d y n m steps) patch_entry (twin_cx form)
    (write_table form x d y n m steps) = true.
Proof.
  intros Fits First Second Kept. unfold abi_table.
  assert (Name : cx_name (twin_cx form) = cx_name patch_cx) by now destruct form as [| |[]].
  rewrite (transfer_by_name _ _ _ patch_cx Name).
  destruct (main_opens form x d y n m steps) as [Nonempty Start].
  refine (reports_checked _ _ _ _ _ (write_pieces _ _ _ _ _ _ _) (write_names _ _ _ _ _ _ _)
    Nonempty Start _).
  intros table pc. now apply write_main_checked.
Qed.
