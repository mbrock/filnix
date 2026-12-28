(** We prove the address calculation that precedes a
    checked or reused access. A checked access needs both
    words of the incoming pointer. A reused access needs
    only the address. It can start in a register or in
    the [[frame]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof
  Amd64EmitHomes Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64EmitLiteral Amd64EmitWordStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Scratch registers

    The generated code puts the effective address in
    RAX. It uses RCX for the lower bound and RDX for
    intermediate results. The certificate keeps each
    register only as long as it needs that word. *)

Definition at_address rc p cs off :=
  track_register (word_state rc p true cs) RAX (Some (Origin RDX off)).

Definition at_check rc p cs :=
  track_register (at_address rc p cs 0) RCX (Some lower_origin_in).

Lemma same_update k m r v :
  weaker k m = true -> weaker (track_register k r v) (track_register m r v) = true.
Proof.
  rewrite !knowledge_order. intros [[Regs Slots] Claims].
  split; [split|exact Claims]; [|exact Slots].
  intros q o Have. destruct (gpr_eqb q r) eqn:Eq.
  - apply gpr_eqb_eq in Eq. subst q. now rewrite track_own in *.
  - assert (Different : q <> r) by (intro Same; subst q; now rewrite gpr_eqb_refl in Eq).
    rewrite track_other by exact Different. apply Regs. now rewrite track_other in Have.
Qed.

Lemma address_base_known rc p cs off :
  base_known (at_address rc p cs off).
Proof.
  unfold base_known, at_address. rewrite track_other by discriminate. apply in_frame.
Qed.

Lemma address_rax rc p cs off :
  known_reg (words (at_address rc p cs off)) RAX = Some (Origin RDX off).
Proof. apply track_own. Qed.

Lemma address_rdx rc p cs off :
  known_reg (words (at_address rc p cs off)) RDX = None.
Proof.
  unfold at_address. rewrite track_other by discriminate.
  apply scratch_register; [reflexivity|right; right; now left].
Qed.

Lemma release_address rc p cs off :
  weaker (at_address rc p cs off) (word_state rc p true cs) = true.
Proof.
  apply drop_register. apply scratch_register; [reflexivity|now left].
Qed.

Lemma release_lower rc p cs :
  weaker (at_check rc p cs) (at_address rc p cs 0) = true.
Proof.
  apply drop_register. unfold at_address. rewrite track_other by discriminate.
  apply scratch_register; [reflexivity|right; now left].
Qed.

(** ## Loading a pointer

    A register home gives a move. A spill gives a load
    from an aligned word at the assigned offset. Either
    route establishes the same origin for RAX. *)

Lemma load_address a rc n f p code table pc cs :
  placed_words a rc n f p ->
  segment a code (rc_cx rc) table pc (word_state rc p true cs)
    (rload rc (Tmp p) L "a") [Some (word_state rc p true cs)]
    (Some (at_address rc p cs 0)).
Proof.
  intros [Active Layout]. pose proof (active_ready _ _ _ Active) as Ready.
  set (k := word_state rc p true cs).
  cbn [rload class_half]. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
  - pose proof (full_move a code (rc_cx rc) table pc k (hreg64 h) "rax" _ RAX
      (home_spelling h) eq_refl) as Step.
    unfold k in Step. rewrite (address_register _ _ _ _ Place) in Step. exact Step.
  - destruct (address_spilled _ _ _ Layout Place) as [Slot [Bound _]].
    unfold with_slot. rewrite Slot.
    pose proof (stack_read a code (rc_cx rc) table pc k _ "rax" RAX (in_frame _ _ _ _)
      (active_range _ _ _ _ Active Bound) eq_refl) as Step.
    unfold k in Step. rewrite (spilled_origin _ _ _ _ _ _ Layout Ready Place) in Step.
    exact Step.
Qed.


Definition flight_rows rc p cs :=
  [Some (word_state rc p true cs); Some (at_address rc p cs 0)].

Lemma load_pair a rc n f p code table pc cs :
  placed_words a rc n f p ->
  segment a code (rc_cx rc) table pc (word_state rc p true cs)
    (rflight_load rc (Tmp p)) (flight_rows rc p cs) (Some (at_check rc p cs)).
Proof.
  intro Placed.
  pose proof (load_address _ _ _ _ _ code table pc cs Placed) as First.
  destruct Placed as [Active Layout]. pose proof (active_ready _ _ _ Active) as Ready.
  unfold rflight_load, flight_rows.
  eapply (segment_join _ _ _ _ _ _ _ [Some (word_state rc p true cs)] _ _ [Some (at_address rc p cs 0)]); [exact First|].
  cbn [rlower_load lower_load]. unfold slot_load, with_slot. rewrite (lower_at _ _ _ Layout).
  pose proof (stack_read a code (rc_cx rc) table
    (pc + List.length (rload rc (Tmp p) L "a"))%nat (at_address rc p cs 0) _ "rcx" RCX
    (address_base_known _ _ _ _) (active_range _ _ _ _ Active (proj1 (lower_valid _ _ _ Layout)))
    eq_refl) as Step.
  assert (OriginAt : known_slot (words (at_address rc p cs 0))
    (stack_position (lower_offset rc p)) = Some lower_origin_in).
  { exact (lower_origin _ _ _ _ true cs Layout Ready). }
  now rewrite OriginAt in Step.
Qed.

(** ## Reusing an earlier check

    The register case emits an LEA instruction. A
    spilled pointer takes a load and, for a nonzero
    offset, an addition. Fusion checked that either
    instruction can encode the same displacement. *)

Definition reused_address rc p off :=
  match nm_find p (rc_reg rc) with
  | Some h => [address_line h off]
  | None =>
      rload rc (Tmp p) L "a" ++
      (if off =? 0 then [] else [ins "add" "q" [imm off; reg "rax"]])
  end.

Definition reused_rows rc p cs off :=
  let first := [Some (word_state rc p true cs)] in
  match nm_find p (rc_reg rc) with
  | Some _ => first
  | None => first ++ (if off =? 0 then [] else [Some (at_address rc p cs 0)])
  end.

Lemma address_add a code cx table pc rc p cs off :
  fits_signed S32 off = true ->
  segment a code cx table pc (at_address rc p cs 0)
    [ins "add" "q" [imm off;reg "rax"]] [Some (at_address rc p cs 0)]
    (Some (at_address rc p cs off)).
Proof.
  intro Fits. set (k := at_address rc p cs 0).
  set (op := Ordinary (IBinary BAdd S64 (SImm off) RAX)).
  assert (Decode : audit_decode (ins "add" "q" [imm off; reg "rax"]) = Some op).
  { unfold op. lazy -[fits_signed]. now rewrite Fits. }
  eapply segment_weaken with (post := track_register k RAX (Some (Origin RDX off))).
  - apply segment_next.
    eapply (explain_instruction _ _ _ _ k k _ op); [exact Decode|apply learned_extends|].
    change (Some (track_register k RAX (offset_origin (known_reg (words k) RAX) off)) =
      Some (track_register k RAX (Some (Origin RDX off)))).
    unfold k. now rewrite address_rax.
  - apply same_update. apply release_address.
Qed.

Lemma address_lea a code cx table pc rc p cs off h :
  fits_signed S32 off = true -> nm_find p (rc_reg rc) = Some h ->
  segment a code cx table pc (word_state rc p true cs)
    [address_line h off] [Some (word_state rc p true cs)] (Some (at_address rc p cs off)).
Proof.
  intros Fits Home. apply segment_next.
  pose proof (middle_explained a code cx pc (word_state rc p true cs)
    (word_state rc p true cs) h off Fits (extends_weaker _ _ (learned_extends _ _ _ _ _))) as Step.
  assert (Offset : word_middle (word_state rc p true cs) h off = at_address rc p cs off).
  { unfold word_middle, address_op, at_address.
    change (track_register (word_state rc p true cs) RAX
      (offset_origin (known_reg (words (word_state rc p true cs)) (home_register h)) off) =
      track_register (word_state rc p true cs) RAX (Some (Origin RDX off))).
    now rewrite (address_register _ _ _ _ Home). }
  now rewrite Offset in Step.
Qed.

Theorem reload_address a rc n f p code table pc cs off :
  placed_words a rc n f p -> -2147483648 <= off <= 2147483647 ->
  segment a code (rc_cx rc) table pc (word_state rc p true cs)
    (reused_address rc p off) (reused_rows rc p cs off) (Some (at_address rc p cs off)).
Proof.
  intros Placed Width.
  assert (Fits : fits_signed S32 off = true).
  { apply fits_signed_iff. change (-2147483648 <= off < 2147483648). lia. }
  unfold reused_address, reused_rows. destruct (nm_find p (rc_reg rc)) as [h|] eqn:Place.
  - now apply address_lea.
  - eapply segment_join; [exact (load_address _ _ _ _ _ _ _ _ _ Placed)|].
    destruct (off =? 0) eqn:Zero; [apply Z.eqb_eq in Zero; subst off; apply segment_nil|].
    now apply address_add.
Qed.


(** ## The new permission

    A failure edge needs only the common frame facts.
    A successful check leaves the address in RAX and
    supplies the checked interval to the continuation.
    This interval becomes part of the row even when
    the IR requests only a check. For a [[half_check|half check]],
    the earlier interval justifies the omitted comparison. *)

Definition word_claims cs n r al := add_span RCX RDX n r al cs.

Definition test_rows rc p cs side size r al :=
  flight_rows rc p cs ++ guard_rows (at_check rc p cs) RCX (rc_cx rc) side size r al.

Definition handler_edge code table rc kind :=
  checked_edge weaker table (frame_state rc)
    (label_pc code (check_fail_label (rc_cx rc) kind)) = true.

Theorem check_address a rc n f p code table pc cs side size r al :
  placed_words a rc n f p -> supplied a RCX = true ->
  supported_check size al -> prior_bound RCX RDX side size cs ->
  handler_edge code table rc (mkKind size (rights_write r) al) ->
  arrival_segment a code (rc_cx rc) table pc (word_state rc p true cs)
    (rflight_load rc (Tmp p) ++ guard_lines (rc_cx rc) side size r al)
    (test_rows rc p cs side size r al)
    (Some (at_address rc p (word_claims cs size r al) 0)).
Proof.
  intros Placed Root Check Prior Handler.
  pose proof (placed_homes _ _ _ _ _ Placed) as Layout.
  assert (ToHandler : weaker (at_check rc p cs) (frame_state rc) = true).
  { eapply weaken_again; [apply release_lower|].
    eapply weaken_again; [apply release_address|]. exact (keeps_frame _ _ _ _ _ Layout). }
  unfold test_rows. eapply arrival_join.
  - apply ordinary_segment. exact (load_pair _ _ _ _ _ _ _ _ _ Placed).
  - eapply arrival_weaken.
    + eapply (arrival_guard _ _ _ _ _ _ RCX (Origin RDX 0) side size r al);
        [exact Check|exact Root|apply track_own| | | |].
      * unfold at_check. rewrite track_other by discriminate. apply address_rax.
      * unfold at_check. rewrite track_other by discriminate. apply address_rdx.
      * destruct side as [bd|]; [|reflexivity].
        destruct Prior as (old & rights & alignment & Here & Known).
        eapply (prior_justifies _ _ _ _ 0 _ old rights alignment);
          [exact Here|exact Known].
      * exact (stronger_edge _ _ _ _ ToHandler Handler).
    + exact (release_lower _ _ (word_claims cs size r al)).
Qed.
