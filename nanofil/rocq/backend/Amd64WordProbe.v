(** We connect a range test to the homes chosen by
    register allocation. The test can read the object
    header and return a Boolean. It leaves the set of
    access permissions unchanged. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64EmitIntegerLoad Amd64LoopGuard Amd64EmitArrival
  Amd64EmitSequence Amd64EmitFrame Amd64EmitHomes Amd64EmitHeader Amd64EmitFailure Amd64ByteFamily Emit Amd64EmitOperand
  Amd64EmitSpan Amd64AuditGuard Amd64EmitSetup Amd64EmitJump Amd64EmitRoute Amd64EmitInline Text
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64WordAddress Amd64EmitSpanTest.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma temporary_instructions rc x r :
  Forall instruction_only (rload rc (Tmp x) L r).
Proof.
  cbn [rload class_half]. unfold with_slot.
  destruct (nm_find x (rc_reg rc)); [|destruct (slot (rc_cx rc) (KTmp x))]; repeat constructor.
Qed.

Lemma pair_instructions rc p :
  Forall instruction_only (rflight_load rc (Tmp p)).
Proof.
  unfold rflight_load. apply Forall_app. split; [apply temporary_instructions|].
  cbn [rlower_load lower_load]. unfold slot_load, with_slot.
  destruct (slot (rc_cx rc) (KLower (KTmp p))); repeat constructor.
Qed.

Lemma scalar_destination a rc n f p d keep cs :
  placed_words a rc n f p -> scalar f d -> (keep = true -> apart rc p d) ->
  free_target rc d (word_state rc p keep cs).
Proof.
  intros [Active Layout] Scalar Separate.
  pose proof (scalar_home _ _ _ Layout d Scalar) as Home.
  unfold free_target, usable_home in *. destruct (nm_find d (rc_reg rc)) as [h|] eqn:Place.
  - apply written_scalar; [exact Home|]. intro Live. exact (Separate Live _ Place).
  - destruct Home as (slot_d & At & Valid). exists slot_d.
    split; [exact At|]. split; [exact (proj1 Valid)|].
    exact (scalar_clear _ _ _ _ _ _ _ _ Layout (active_ready _ _ _ Active) Scalar At Valid).
Qed.

(** ## The lower bound during the test

    We retain the capability in RCX while the test reads
    the header. The audit can forget the origin of RAX
    before either comparison. *)

Definition probe_state rc p cs :=
  track_register (word_state rc p true cs) RCX (Some lower_origin_in).

Lemma pair_for_probe a rc n f p code table cs :
  placed_words a rc n f p ->
  sequence_ok a code (rc_cx rc) table (word_state rc p true cs)
    (rflight_load rc (Tmp p)) (flight_rows rc p cs) (Some (probe_state rc p cs)).
Proof.
  intro Placed. constructor.
  - apply pair_instructions.
  - apply self_edge.
  - intro pc. apply ordinary_segment. eapply segment_weaken.
    + exact (load_pair _ _ _ _ _ _ _ _ _ Placed).
    + apply same_update, release_address.
Qed.

Lemma probe_registers a rc p cs :
  supplied a RCX = true -> probe_ready a (probe_state rc p cs) RCX.
Proof.
  intro Root. constructor; [exact Root|apply track_own| | |].
  all: unfold probe_state; rewrite track_other by discriminate;
    apply scratch_register; [reflexivity|cbn [caller_saved In]; tauto].
Qed.

Definition probe_site rc p b i keep cs d lo hi :=
  span_parts rc b i lo hi (Tmp p) d (flight_rows rc p cs)
    (probe_state rc p cs) RCX (word_state rc p keep cs).

Theorem probe_checked a rc n f p code table b i cs keep d lo hi :
  placed_words a rc n f p -> supplied a RCX = true -> scalar f d ->
  (keep = true -> apart rc p d) ->
  inline_ok a code (rc_cx rc) table b (word_state rc p true cs)
    (probe_site rc p b i keep cs d lo hi) (word_state rc p keep cs).
Proof.
  intros Placed Root Scalar Apart.
  eapply certified_span_test; [exact (placed_activation _ _ _ _ _ Placed)| | | | | |].
  - exact (pair_for_probe _ _ _ _ _ _ _ _ Placed).
  - exact (probe_registers _ _ _ _ Root).
  - eapply weaken_again with (b := word_state rc p true cs).
    + apply drop_register. apply scratch_register; [reflexivity|right; now left].
    + apply (smaller_state f); [exact (placed_homes _ _ _ _ _ Placed)|reflexivity|apply incl_refl].
  - apply scratch_register; [reflexivity|now left].
  - apply in_frame.
  - exact (scalar_destination _ _ _ _ _ _ _ _ Placed Scalar Apart).
Qed.
