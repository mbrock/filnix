(** The original pointer and the result of the
    addition keep their register assignments and
    pointer classes as proof names accumulate. We
    relate the layout the compiler builds to the
    layout for two words with no extra proof names. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks Amd64PatchBody Amd64PatchCode
  Amd64MovesLive Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayAllocate Amd64OverlayCode Amd64PatchLive
  Amd64TwinWords Amd64TwinValid Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64TwinLive Amd64TwinWeights Amd64TwinAllocate Amd64Access Amd64Guarded
  EmitObject Amd64Machine Amd64Word Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand
  Amd64AllocatedChoice Amd64TwinLayout Amd64WriteChecks Amd64WriteFuse Amd64WritePlan
  Amd64WriteBlocks Amd64WriteNumbers Amd64WriteClasses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma proof_suffix st :
  proof_extension st ->
  let '(_,_,ns,_) := st in
  exists extra, rev' ns = rev' twin_rev ++ extra /\
    Forall (fun n => exists i, n = numbered i) extra.
Proof.
  intro More. induction More as [|tm cm ns next i Prev IH].
  - exists []. rewrite app_nil_r. now split.
  - destruct IH as (tail & Names & Proofs). exists (tail ++ [numbered i]).
    split.
    + unfold rev' in *. rewrite <- rev_alt in Names. rewrite <- !rev_alt.
      cbn [rev]. rewrite Names. now rewrite <- rev_alt, app_assoc.
    + apply Forall_app. split; [exact Proofs|]. constructor; [now exists i|constructor].
Qed.

Definition write_form steps := addresses None (map write steps).
Definition write_homes steps := chosen None (map write steps).

Lemma matching_assignment steps :
  build_name_reg_map (rev' twin_rev) O (write_homes steps) nm_empty =
  rc_reg (twin_built (write_form steps)).
Proof.
  unfold write_homes, write_form, chosen, twin_homes, addresses.
  destruct (combines None (map write steps)), (can_share (map write steps)),
    (priority (map write steps)); reflexivity.
Qed.

Lemma write_accepted x d y n m a b steps tm cm ns next :
  proof_extension (tm,cm,ns,next) ->
  accepted_map (write_function x d y n m a b steps) (write_plan x d y n m steps)
    tm cm (write_homes steps).
Proof.
  intro More. destruct (extension_facts _ More) as (_ & P0 & A2 & NoVar & _).
  unfold accepted_map, function_registers. rewrite writes_no_jump. rewrite write_selected, write_params,
    (write_numbered _ _ _ _ _ _ _ _ P0 A2), NoVar.
  unfold names_to_tids. cbn [patch_params map snd names_to_tids_acc].
  rewrite P0, (proof_allocation _ More), (same_validator _ More).
  split; [apply twin_allocate|apply twin_alloc_valid].
Qed.

(** ## Translating numbers back to names

    The final map gives locations to the pointer names.
    The extra proof names have no register, and none of
    them can change the class of a pointer. *)

Lemma no_proof_home k steps :
  (4 <= k)%nat -> zmap_find_nat k (write_homes steps) = None.
Proof.
  intro Later. unfold write_homes, chosen, twin_homes, zmap_find_nat.
  destruct (combines None (map write steps)), (priority (map write steps)).
  all: unfold assigned, home_pointer, zmap_add_nat;
       rewrite !ZF.add_neq_o, ZF.empty_o by lia; reflexivity.
Qed.

Lemma write_registers tm cm ns next steps :
  proof_extension (tm,cm,ns,next) ->
  build_name_reg_map (rev' ns) O (write_homes steps) nm_empty =
    rc_reg (twin_built (write_form steps)).
Proof.
  intro More. destruct (proof_suffix _ More) as (extra & Names & _).
  rewrite Names, <- matching_assignment.
  change (build_name_reg_map extra 4 (write_homes steps)
    (build_name_reg_map (rev' twin_rev) O (write_homes steps) nm_empty) =
    build_name_reg_map (rev' twin_rev) O (write_homes steps) nm_empty).
  generalize (build_name_reg_map (rev' twin_rev) O (write_homes steps) nm_empty) as acc.
  intro acc. clear Names.
  enough (forall k, (4 <= k)%nat ->
    build_name_reg_map extra k (write_homes steps) acc = acc) as Keep by (apply Keep; lia).
  induction extra as [|n extra IH]; intros k Later; [reflexivity|].
  cbn [build_name_reg_map]. rewrite no_proof_home by exact Later. apply IH. lia.
Qed.

Definition pointer_classes (cls : nmap class) :=
  nm_find (TAtom "p") cls = Some P /\ nm_find (TAtom "a") cls = Some P.

Lemma keep_classes extra k cm acc :
  Forall (fun n => exists i, n = numbered i) extra ->
  pointer_classes acc -> pointer_classes (build_name_class_map extra k cm acc).
Proof.
  intro More. revert k acc.
  induction More as [|n extra [i ->] Rest IH]; intros k acc Classes; [exact Classes|].
  cbn [build_name_class_map]. apply IH. destruct (zmap_find_nat _ _); [|exact Classes].
  unfold pointer_classes. rewrite !nm_find_add. exact Classes.
Qed.

Lemma write_classes tm cm ns next :
  proof_extension (tm,cm,ns,next) ->
  pointer_classes (build_name_class_map (rev' ns) O cm nm_empty).
Proof.
  intro More. destruct (extension_facts _ More) as (_ & _ & _ & _ & _ & P0 & A2 & _).
  destruct (proof_suffix _ More) as (extra & Names & Proofs). rewrite Names.
  change (rev' twin_rev) with ([TAtom "p"; TAtom "chk0"; TAtom "a"; TAtom "chk1"]).
  cbn [app build_name_class_map]. apply keep_classes; [exact Proofs|].
  unfold zmap_find_nat. cbn [Z.of_nat Pos.of_succ_nat PosDef.Pos.succ].
  rewrite P0, A2. destruct (ZMap.find 1 cm), (ZMap.find 3 cm); now split.
Qed.

Definition using_classes rc cls :=
  mkRCtx (rc_cx rc) (rc_reg rc) cls (rc_saves rc) (rc_framed rc) (rc_sy rc).

Theorem write_built tm cm ns next x d y n m a b steps :
  proof_extension (tm,cm,ns,next) ->
  build_rctx (entry_plan (write_function x d y n m a b steps) (write_plan x d y n m steps))
    (rev' ns) cm (write_homes steps) =
  using_classes (twin_built (write_form steps)) (build_name_class_map (rev' ns) O cm nm_empty).
Proof.
  intro More. unfold build_rctx, entry_plan, share_param_lowers.
  rewrite write_shared, (write_registers tm cm ns next steps More).
  unfold write_homes, write_form, chosen, twin_homes, addresses.
  destruct (combines None (map write steps)), (can_share (map write steps)),
    (priority (map write steps)); reflexivity.
Qed.

Definition write_rc sy framed form cls := using_classes (twin_rc sy framed form) cls.

Lemma before_call_scan sy x d y n m a b steps :
  let form := write_form steps in
  let body := write_eblocks x d y n m steps in
  exists cls, pointer_classes cls /\
    let framed := lines_reach_safepoint
      (reblocks_lines_acc (write_rc sy true form cls) body []) in
    allocated_context sy (write_function x d y n m a b steps) (write_plan x d y n m steps) =
      Some (write_rc sy framed form cls).
Proof.
  intros form body.
  pose proof (write_numbers x d y n m a b steps) as Numbers.
  cbn zeta in Numbers. unfold allocated_context.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] next].
  pose proof (write_accepted x d y n m a b steps tm cm ns next Numbers) as [Allocated Valid].
  exists (build_name_class_map (rev' ns) O cm nm_empty).
  split; [exact (write_classes _ _ _ _ Numbers)|].
  rewrite Allocated, (write_built _ _ _ _ _ _ _ _ _ _ _ _ Numbers), write_selected.
  reflexivity.
Qed.
