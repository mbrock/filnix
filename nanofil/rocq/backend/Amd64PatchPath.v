(** The failure label of a patch moves with every field.
    Its position also depends on which constants fit in a
    single instruction. We place a row at each instruction
    of both paths and resolve every branch in the actual
    listing. *)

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
  Amd64EmitPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition patch_prefix := firstn 5 patch_header.
Definition patch_main n form fs :=
  patch_prologue ++ access_check patch_cx (patch_kind n) ++
  store_lines form ++ flat_map field_lines fs ++ patch_exit.
Definition patch_gap n := patch_exception ++ [label (patch_failure n)].
Definition patch_tail n := ins0 "ud2" [] :: patch_info n.

Lemma patch_pieces n form fs :
  patch_listing n form fs =
    patch_prefix ++ patch_main n form fs ++ patch_gap n ++ report_lines n ++ patch_tail n.
Proof.
  unfold patch_listing, patch_prefix, patch_main, patch_prologue, patch_gap, patch_tail.
  rewrite patch_handler_parts. rewrite <- !app_assoc. cbn [app].
  rewrite <- !app_assoc. reflexivity.
Qed.

Definition main_rows n form fs :=
  entry_rows ++ full_rows patch_ready RCX patch_cx (patch_kind n) ++
  first_rows n form ++ flat_map (field_rows n) fs ++ return_rows.

Definition patch_table n form fs :=
  pair_rows patch_prefix (main_rows n form fs) (patch_gap n) (report_rows n) (patch_tail n).

Lemma main_size n form fs :
  List.length (main_rows n form fs) = List.length (patch_main n form fs).
Proof.
  assert (Fields : List.length (flat_map (field_rows n) fs) =
                   List.length (flat_map field_lines fs)).
  { induction fs as [|[sz d v] fs IH]; [reflexivity|].
    cbn [flat_map]. rewrite !length_app, IH.
    destruct sz; try reflexivity.
    cbn [field_rows field_lines field_store field_kind field_value store_rows write_rows List.length].
    now destruct (choose_store v). }
  unfold main_rows, patch_main. rewrite !length_app, Fields.
  now destruct form.
Qed.

(** ## Resolving the two labels

    The fast entry has a fixed position. For the handler
    we show that the rest of the function contains no
    earlier definition of the failure label, even when
    the stores contain arbitrary data. *)

Lemma fields_skip_label target fs :
  skips_label target (flat_map field_lines fs) = true.
Proof.
  induction fs as [|[sz d v] fs IH]; [reflexivity|].
  cbn [flat_map]. rewrite skips_app, IH, andb_true_r.
  destruct sz; try reflexivity.
  unfold field_lines. cbn [field_kind field_value field_store]. now destruct (choose_store v).
Qed.

Lemma patch_failure_pc n form fs :
  label_pc (patch_listing n form fs) (patch_failure n) =
    Some (List.length patch_prefix + List.length (patch_main n form fs) +
          List.length (patch_gap n)).
Proof.
  set (before := patch_prefix ++ patch_main n form fs ++ patch_exception).
  assert (Fresh : skips_label (patch_failure n) before = true).
  { unfold before, patch_main. rewrite !skips_app, fields_skip_label. now destruct form. }
  pose proof (first_label _ _ (report_lines n ++ patch_tail n) Fresh) as Label.
  rewrite patch_pieces. unfold before in Label. unfold patch_gap.
  rewrite <- !app_assoc in Label. rewrite <- !app_assoc. cbn [app].
  rewrite Label, !length_app. cbn [List.length]. f_equal. lia.
Qed.

Lemma patch_entry_pc n form fs :
  label_pc (patch_listing n form fs) patch_entry = Some (List.length patch_prefix).
Proof. reflexivity. Qed.

(** ## Both paths pass

    The guard branches need only the facts that the
    prologue supplies. The success path gains a new claim
    twice, first for the header and then for the payload.
    It uses the second claim at every field. *)

Lemma patch_guard_position n form fs :
  placed (patch_listing n form fs) (List.length patch_prefix + List.length patch_prologue)
    (access_check patch_cx (patch_kind n)).
Proof.
  unfold patch_listing. change (List.length patch_prefix + List.length patch_prologue)
    with (List.length patch_header). apply placed_slice.
Qed.

Lemma patch_main_segment n form fs table :
  (8 <= n <= 2147483647)%Z ->
  Forall (inside n) fs ->
  fits_store form = true ->
  let code := patch_listing n form fs in
  checked_edge weaker table patch_ready (label_pc code (patch_failure n)) = true ->
  segment patch_bounds_abi code patch_cx table (List.length patch_prefix) starts
    (patch_main n form fs) (main_rows n form fs) None.
Proof.
  intros Size Fields Fits code Handler.
  assert (Supported : supported_check n 1) by (split; [lia|now left]).
  destruct (full_segment patch_bounds_abi code patch_cx table _ patch_ready RCX n Write 1
    Supported eq_refl eq_refl eq_refl (patch_guard_position n form fs) Handler)
    as [Guard Grant].
  unfold patch_main, main_rows.
  eapply segment_join; [apply enter_patch|].
  eapply segment_join; [exact Guard|].
  eapply segment_join; [|exact (fields_return _ _ _ n fs (proj2 Size) Fields)].
  exact (first_segment _ _ _ _ _ (proj1 Size) Fits (Grant (Origin RDX 0) eq_refl)).
Qed.

Theorem patch_table_checked n form fs :
  (8 <= n <= 2147483647)%Z ->
  Forall (inside n) fs ->
  fits_store form = true ->
  abi_table patch_bounds_abi (patch_listing n form fs) patch_entry patch_cx
    (patch_table n form fs) = true.
Proof.
  intros Size Fields Fits.
  apply (pair_checked _ _ _ _ _ _ _ _ _ _ _ _ patch_ready
    (patch_pieces n form fs) (patch_entry_pc n form fs) (patch_failure_pc n form fs)
    (main_size n form fs)).
  - apply report_patch.
  - now apply patch_main_segment.
Qed.
