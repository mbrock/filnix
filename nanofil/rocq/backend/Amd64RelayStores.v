(** We prove that every later store has a
    permission. The destination guard covers a
    store to the sum directly. For a store back
    to the source we combine the bounds from
    the read with the evidence that the same
    object admits a write. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitPair Amd64EmitLinks Amd64EmitGraph Amd64EmitJump
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry
  Amd64EmitLiteral Amd64PatchStore Amd64EmitWords Amd64EmitWordStep Amd64EmitWordRun
  Amd64WordMoves Amd64MovesFuse Amd64MovesPlan Amd64MovesBlocks Amd64MovesCode
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64EmitBranch Amd64CopyBackedge Amd64Overlay Amd64TwinWords
  Amd64Relay Amd64RelayFuse Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry
  Amd64AuditWriteAccess Amd64EmitHalf Amd64EmitGuardWord Amd64TwinValid Amd64TwinBody Amd64RelayEvidence
  Amd64RelayBlocks Amd64RelayGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Lemma with_writer start width alignment claims c :
  In c claims -> covers start width Write alignment (as_write c) = true ->
  has_writer claims (claim_root c) ->
  spans_allow start width Write alignment claims = true.
Proof.
  intros Member Range Writer. unfold spans_allow.
  destruct (existsb _ _); [reflexivity|]. apply joined_write_spec.
  split; [reflexivity|]. exists c. auto.
Qed.

Lemma relay_covers d to :
  covers_word (relay_authorized false d) (relay_home to) 0 Write.
Proof.
  destruct to.
  - exists (Origin RDX 0). split; [reflexivity|].
    apply with_writer with (c := relay_read_span); [right; now left|reflexivity|].
    exists (Origin RDX d),8%Z,1%Z. now left.
  - exists (Origin RDX d). split.
    + change (Some (Origin RDX (d+0)) = Some (Origin RDX d)). now rewrite Z.add_0_r.
    + apply direct_span, existsb_exists. exists (relay_write_span d).
      split; [now left|]. cbn [relay_write_span covers]. now rewrite !Z.leb_refl, !Z.mod_1_r.
Qed.

Lemma extra_supported sy d i ws :
  Forall (supported_word (relay_rc sy false) (relay_authorized false d)) (extra_sites i ws).
Proof.
  revert i. induction ws as [|to ws IH]; intro i; [constructor|].
  constructor; [|apply IH].
  set (p := match to with Base => TAtom "p" | Derived => TAtom "a" end).
  assert (P : nm_find p (rc_reg (relay_rc sy false)) = Some (relay_home to))
    by (destruct to; vm_compute; reflexivity).
  assert (Y : nm_find (TAtom "y") (rc_reg (relay_rc sy false)) = Some HR10)
    by (vm_compute; reflexivity).
  pose proof (SupportedWord _ _ i Write p 0 (TAtom "y") _ _ P Y eq_refl
    (relay_covers d to) ltac:(split;[reflexivity|discriminate])) as Step.
  destruct to; exact Step.
Qed.

Definition extra_rows d ws :=
  let k := relay_authorized false d in
  flat_map (fun to => step_rows k k (relay_home to) 0) ws.

Lemma explain_extras sy d i ws :
  let k := relay_authorized false d in
  explain_steps (relay_rc sy false) k k (extra_sites i ws) = Some (extra_rows d ws).
Proof.
  unfold extra_rows. revert i. induction ws as [|[] ws IH]; intro i; [reflexivity| |].
  all: cbn [extra_sites flat_map explain_steps]; rewrite IH; reflexivity.
Qed.


Lemma extra_segment d ws inline code table pc :
  (inline = true -> ws = []) ->
  segment relay_bounds code (relay_cx inline) table pc (relay_authorized inline d)
    (flat_map relay_lines ws) (extra_rows d ws) (Some (relay_start inline)).
Proof.
  intro Folded. eapply segment_weaken with (post := relay_authorized inline d).
  - destruct inline; [rewrite (Folded eq_refl); apply segment_nil|].
    set (k := relay_authorized false d).
    assert (Ready : supplies_step relay_bounds code (relay_cx false) pc k k (extra_sites 3 ws)).
    { unfold supplies_step. destruct (extra_sites _ _); [apply self_edge|].
      apply extends_weaker, learned_extends. }
    destruct (segments_from_steps _ _ _ table _ _ _ _ (TAtom "loop") _
      Ready (extra_supported copy_empty d 3 ws)) as (rows & Printed & Check).
    unfold k in Printed. rewrite explain_extras in Printed. injection Printed as <-.
    now rewrite emit_extras in Check.
  - destruct inline; reflexivity.
Qed.

(** ## One trip around the loop

    We compose the two guards, all the remaining
    stores and the branch. The resulting segment
    starts and ends with the same header facts.
    Both reporters and both arms of the poll have
    explicit targets. *)

Definition relay_trip_lines inline d side ws :=
  (relay_first inline ++ relay_second inline d side) ++
  flat_map relay_lines ws ++ relay_turn inline.

Definition relay_trip_rows inline d side ws :=
  (relay_first_rows inline ++ relay_second_rows inline d side) ++
  extra_rows d ws ++ relay_turn_rows inline.

Theorem certified_trip d ws code table pc :
  valid (relay_module d ws) = Some true -> relay_shape d ws ->
  let inline := relay_inline d ws in
  let side := relay_side d in
  let k := relay_start inline in
  checked_edge weaker table k (label_pc code (relay_failure inline read_kind)) = true ->
  checked_edge weaker table k (label_pc code (relay_failure inline (patch_kind 8))) = true ->
  checked_edge weaker table k (label_pc code copy_exit_target) = true ->
  checked_edge weaker table k (label_pc code copy_poll_target) = true ->
  segment relay_bounds code (relay_cx inline) table pc k (relay_trip_lines inline d side ws)
    (relay_trip_rows inline d side ws) (Some k).
Proof.
  intros Valid Shape inline side k ReadFail WriteFail Exit Poll.
  eapply segment_join; [exact (both_guards _ _ _ _ _ Valid Shape ReadFail WriteFail)|].
  eapply segment_join; [apply extra_segment|exact (turn_relay _ _ _ _ Exit Poll)].
  intro Folded. exact (proj2 (proj2 Shape Folded)).
Qed.

Example read_alone :
  spans_allow (Origin RDX 0) 8 Write 1 [relay_read_span] = false /\
  spans_allow (Origin RDX 0) 8 Write 1 [relay_write_span 8;relay_read_span] = true /\
  spans_allow (Origin RDX 4) 8 Write 1 [relay_write_span 8;relay_read_span] = false.
Proof. repeat split. Qed.
