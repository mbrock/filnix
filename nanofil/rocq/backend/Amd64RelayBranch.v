(** We prove that the relay's native branches
    agree with the IR access decisions. On the
    second branch the proof recovers the first
    check's permission from the certificate.
    This supplies the missing comparison for
    the [[half_check|half check]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64CopyStart Amd64CountedNative Amd64FipStoreExit Amd64Overlay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayStart Amd64BufferImage
  Amd64EmitSpan Amd64BufferGuard Amd64PatchBody Amd64PatchCode Amd64Access Amd64NativeHeap
  Amd64TwinValid Amd64RelayPermission Amd64RelayCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma relay_guard_quiet cx side need :
  Forall quiet_line (guard_lines cx side 8 need 1).
Proof.
  destruct side as [[]|], need; repeat constructor; intro v; reflexivity.
Qed.

Lemma relay_prior_read inline d w u :
  holds_all relay_bounds w (relay_pending inline d) u ->
  relay_check_read w = Some ok.
Proof.
  intros (_ & _ & _ & Claims).
  destruct (Forall_inv Claims) as (_ & _ & _ & _ & Pass).
  cbn [relay_read_span word_of] in Pass.
  rewrite Z.add_0_r, wrap_small in Pass by apply get_reg_range.
  exact Pass.
Qed.

Lemma relay_addr inline d w u :
  holds_all relay_bounds w (relay_pending inline d) u ->
  get_reg S64 RAX u = raw_address (buffer_base w) d.
Proof.
  intros (_ & Holds & _).
  exact (holds_reg _ _ _ Holds RAX (Origin RDX d) eq_refl).
Qed.

Lemma relay_read_decides inline w u pass :
  well_placed relay_bounds w -> holds_all relay_bounds w (relay_ready inline) u ->
  access_decision (relay_check_read w) = Some pass ->
  decides (relay_read inline) u (relay_failure inline read_kind) pass.
Proof.
  intros Layout Known Decision.
  pose proof (known_input _ _ _ _ RAX RDX Known eq_refl) as Addr.
  pose proof (known_input _ _ _ _ RCX RCX Known eq_refl) as Lower.
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout (proj1 Known))
    (entry_roots _ _ Layout RCX (or_introl eq_refl)) eq_refl eq_refl Lower) as Root.
  destruct (guard_decides (relay_cx inline) u _ _ _ _ None 8 Read 1 relay_support
    Root Addr Lower I) as (p & Answer & Guard).
  change (access_decision (relay_check_read w) = Some p) in Answer.
  rewrite Answer in Decision. now injection Decision as <-.
Qed.

Lemma relay_write_decides inline d side w u pass :
  well_placed relay_bounds w -> holds_all relay_bounds w (relay_pending inline d) u ->
  justified_second d side -> access_decision (relay_check_write w d) = Some pass ->
  decides (relay_guard inline side) u (relay_failure inline (patch_kind 8)) pass.
Proof.
  intros Layout Known Justified Decision.
  pose proof (relay_addr _ _ _ _ Known) as Addr.
  pose proof (known_input _ _ _ _ RCX RCX Known eq_refl) as Lower.
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout (proj1 Known))
    (entry_roots _ _ Layout RCX (or_introl eq_refl)) eq_refl eq_refl Lower) as Root.
  pose proof (relay_prior_read _ _ _ _ Known) as Load.
  pose proof (relay_prior_for (objects w) (buffer_argument w) d side
    (get_reg_range S64 RDX (initial w)) (addresses_fit _ _ Layout)
    (empty_after_free _ _ Layout) Load Justified) as Prior.
  destruct (guard_decides (relay_cx inline) u _ _ _ _ side 8 Write 1 relay_support
    Root Addr Lower Prior) as (p & Answer & Guard).
  change (access_decision (relay_check_write w d) = Some p) in Answer.
  rewrite Answer in Decision. now injection Decision as <-.
Qed.


(** ## Following the selected branches

    The successful branch reaches the payload
    instruction with its address in RAX. The
    other branch reaches the matching reporter
    with that same address and the lower bound. *)

Definition after_read inline side ws (pass : bool) :=
  if pass then 37%nat else (relay_turn_pc inline side ws + 32)%nat.

Definition after_send inline side ws (pass : bool) :=
  if pass then send_pc inline side else (relay_turn_pc inline side ws + 38)%nat.

Definition test_arguments w addr u :=
  get_reg S64 RAX u = addr /\ get_reg S64 RCX u = root_word w RCX.

Lemma relay_read_branch inline d side ws w rt hs tick v pass :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 26 v ->
  access_decision (relay_check_read w) = Some pass ->
  exists k t, walk rt hs (relay_listing inline d side ws) tick 26 v []
      k (after_read inline side ws pass) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    test_arguments w (buffer_base w) t.
Proof.
  intros Checked Seen Decision.
  destruct (relay_reload_read _ _ _ _ _ _ _ _ _ Checked Seen) as (u & Load & Bytes & Count & Known).
  pose proof (relay_read_decides _ _ _ _ (relay_objects _ _ _ _ _ _ Checked) Known Decision) as Test.
  destruct (walk_guard rt hs (relay_listing inline d side ws) (tick+2) 28 u
    (relay_cx inline) None 8 Read 1 (relay_failure inline read_kind) pass
    (relay_turn_pc inline side ws + 32)
    (placed_instructions _ _ _ (proj1 (relay_guard_positions inline d side ws)))
    (relay_guard_quiet _ _ _) Test (proj1 (relay_handler_at inline d side ws)))
    as (k & t & (Data & Map & Reg) & Branch).
  change (List.length (guard_lines (relay_cx inline) None 8 Read 1)) with
    (List.length (relay_read inline)) in Branch.
  rewrite (proj1 (proj2 (relay_sizes inline d))) in Branch.
  exists k,t. split; [exact (walk_before Load Branch)|]. split.
  - intros x Cell. rewrite Data. now apply Bytes.
  - unfold test_arguments, get_reg. rewrite !Reg by discriminate.
    exact (conj Count (conj (known_input _ _ _ _ RAX RDX Known eq_refl)
      (known_input _ _ _ _ RCX RCX Known eq_refl))).
Qed.

Definition relay_bases (inline : bool) d w u :=
  get_reg S64 RBX u = buffer_base w /\
  (inline = false -> get_reg S64 R11 u = raw_address (buffer_base w) d).

Theorem relay_write_branch inline d side ws w rt hs tick v pass :
  checked_relay inline d side ws w rt -> relay_seen inline d side ws w rt hs tick 38 v ->
  access_decision (relay_check_write w d) = Some pass ->
  exists k t, walk rt hs (relay_listing inline d side ws) tick 38 v []
      k (after_send inline side ws pass) t /\
    keeps_payload w v t /\ get_reg S64 R12 t = get_reg S64 R12 v /\
    get_reg S64 R10 t = get_reg S64 R10 v /\ relay_bases inline d w t /\
    test_arguments w (raw_address (buffer_base w) d) t.
Proof.
  intros Checked Seen Decision.
  destruct (relay_reload_write _ _ _ _ _ _ _ _ _ Checked Seen)
    as (j & u & Shift & Bytes & Count & Value & Known).
  pose proof (relay_write_decides _ _ _ _ _ _ (relay_objects _ _ _ _ _ _ Checked)
    Known (checked_prior _ _ _ _ _ _ Checked) Decision) as Test.
  destruct (relay_guard_positions inline d side ws) as (_ & _ & Placed & _).
  destruct (walk_guard rt hs (relay_listing inline d side ws) j (write_guard_pc inline) u
    (relay_cx inline) side 8 Write 1 (relay_failure inline (patch_kind 8)) pass
    (relay_turn_pc inline side ws + 38) (placed_instructions _ _ _ Placed)
    (relay_guard_quiet _ _ _) Test (proj2 (relay_handler_at inline d side ws)))
    as (k & t & (Data & Map & Reg) & Branch).
  exists k,t. split; [exact (walk_before Shift Branch)|]. split.
  - intros x Cell. rewrite Data. now apply Bytes.
  - unfold relay_bases, test_arguments, get_reg. rewrite !Reg by discriminate.
    split; [exact Count|]. split; [exact Value|]. split.
    + split; [exact (known_input _ _ _ _ RBX RDX Known eq_refl)|].
      intros ->. exact (holds_reg _ _ _ (proj1 (proj2 Known)) R11 (Origin RDX d) eq_refl).
    + exact (conj (relay_addr _ _ _ _ Known) (known_input _ _ _ _ RCX RCX Known eq_refl)).
Qed.
