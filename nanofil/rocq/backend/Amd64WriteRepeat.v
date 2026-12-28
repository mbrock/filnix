(** A later store may have a fresh check or rely on
    either of the first two checks. A fresh check has
    to reload both the chosen address and its lower.
    We keep both original permissions across the store
    so the next instruction can still choose either. *)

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
  Amd64WriteChecks Amd64WriteLayout Amd64WriteBody Amd64WriteKinds.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition write_setup_rows form d n :=
  if (d =? 0)%Z
  then local_rows (twin_bounds form) (first_pass form n) (zero_setup form)
  else setup_rows form d n.

Lemma next_address form d n code table pc :
  (-2147483648 <= d <= 2147483647)%Z ->
  segment (twin_bounds form) code patch_cx table pc (first_pass form n)
    (second_address form d) (write_setup_rows form d n) (Some (before_second form d n)).
Proof.
  intro Range. unfold second_address,write_setup_rows.
  destruct (d =? 0)%Z eqn:Zero; [|now apply setup_segment].
  apply Z.eqb_eq in Zero. subst d. apply reaches_segment.
  unfold reaches. destruct form as [| |[]].
  all: lazy -[weaker]; apply knowledge_order.
  all: split; [split|apply incl_refl].
  all: try reflexivity.
  all: intros r o Here; destruct r; exact Here.
Qed.

Definition fresh_rows form d n m to :=
  local_rows (twin_bounds form) (both_ranges form d n m None) (fresh_setup form to).

Lemma reload_pair form d n m to code table pc :
  retained form to ->
  segment (twin_bounds form) code patch_cx table pc (both_ranges form d n m None)
    (fresh_setup form to) (fresh_rows form d n m to) (Some (at_destination form d n m to)).
Proof.
  intro Kept. apply reaches_segment. unfold reaches.
  destruct form as [| |[]],to; try discriminate Kept.
  all: lazy -[weaker]; apply knowledge_order.
  all: split; [split|apply incl_refl].
  all: try reflexivity.
  all: intros r o Here; destruct r; exact Here.
Qed.


(** ## Closing a repeated store

    A fresh check adds one more span. We can drop just
    that span after the store. A reused check needs no
    additional facts and has no failure edge. *)

Lemma drop_grant k c : weaker (grant k c) k = true.
Proof.
  apply extends_weaker. split; [reflexivity|]. intros x Seen. now right.
Qed.

Lemma ready_to_report form d n m to :
  weaker (at_destination form d n m to) (on_failure form) = true.
Proof. now destruct form as [| |[]]. Qed.

Definition rechecked_rows form d n m to x :=
  guarded_store_rows (at_destination form d n m to) RCX (Origin RDX (delta d to))
    patch_cx None 8 1 LongField x.

Lemma check_again form d n m to x code table pc :
  checked_edge weaker table (on_failure form) (label_pc code (patch_failure 8)) = true ->
  segment (twin_bounds form) code patch_cx table pc (at_destination form d n m to)
    (checked_write None 8 x) (rechecked_rows form d n m to x) (Some (both_ranges form d n m None)).
Proof.
  intro Handler.
  eapply segment_weaken.
  - apply (guarded_store (twin_bounds form) code patch_cx table pc
      (at_destination form d n m to) RCX RDX (delta d to) None 8 1 LongField x).
    + split; [lia|now left].
    + reflexivity.
    + now destruct form.
    + now destruct form as [| |[]].
    + now destruct form as [| |[]].
    + now destruct form as [| |[]].
    + reflexivity.
    + exact (stronger_edge _ _ _ _ (ready_to_report form d n m to) Handler).
  - eapply weaken_again; [apply drop_grant|apply forget_rax].
Qed.


Definition repeated_rows form d n m action :=
  let w := write action in
  if fresh action
  then fresh_rows form d n m (fst w) ++ rechecked_rows form d n m (fst w) (snd w)
  else selected_rows form d n m w.

Lemma repeat_sequence form d n m steps code table pc :
  (8 <= n)%Z -> (8 <= m)%Z ->
  Forall (retained_store form) (map write steps) ->
  (has_fresh steps = true ->
    checked_edge weaker table (on_failure form) (label_pc code (patch_failure 8)) = true) ->
  let k := both_ranges form d n m None in
  segment (twin_bounds form) code patch_cx table pc k (flat_map (repeated_lines form) steps)
    (flat_map (repeated_rows form d n m) steps) (Some k).
Proof.
  intros First Second. revert pc.
  induction steps as [|[again w] steps IH]; intros pc Kept Report k.
  - apply segment_nil.
  - apply Forall_cons_iff in Kept as [Here Later]. cbn [flat_map].
    eapply segment_join with (mid := k).
    + unfold repeated_lines, repeated_rows. cbn [fresh write]. destruct again.
      * change (access_check patch_cx (patch_kind 8) ++ store_lines (choose_store (snd w)))
          with (checked_write None 8 (snd w)).
        eapply segment_join; [exact (reload_pair _ _ _ _ _ _ _ _ Here)|].
        apply check_again, Report. reflexivity.
      * exact (selected_store _ _ _ _ _ _ _ _ First Second Here).
    + apply IH; [exact Later|]. intro More. apply Report.
      unfold has_fresh in *. cbn [existsb]. now rewrite More,orb_true_r.
Qed.

Lemma writes_then_return form d n m steps code table pc :
  (8 <= n)%Z -> (8 <= m)%Z ->
  Forall (retained_store form) (map write steps) ->
  (has_fresh steps = true ->
    checked_edge weaker table (on_failure form) (label_pc code (patch_failure 8)) = true) ->
  segment (twin_bounds form) code patch_cx table pc (both_ranges form d n m None)
    (flat_map (repeated_lines form) steps ++ patch_exit)
    (flat_map (repeated_rows form d n m) steps ++ twin_return_rows form) None.
Proof.
  intros First Second Kept Report. eapply segment_join; [|apply twin_leave].
  eapply segment_weaken; [|apply both_done].
  now apply repeat_sequence.
Qed.
