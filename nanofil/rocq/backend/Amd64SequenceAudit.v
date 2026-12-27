(** We ask each sequence proof to account for every attempted
    memory access. The regular procedure checker already
    states this property for a single instruction. We use
    its statement unchanged, including the case where a
    permitted access faults on an unmapped byte. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditTransfer Amd64Poll Amd64AuditCheck Amd64AuditRun Amd64AuditTable
  Amd64SequencePath Amd64SequenceTable Amd64SequenceControl Amd64SequenceLine.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking one instruction

    Before the instruction, we need permission for every
    byte it touches. After a successful step we can use
    the updated facts. A label needs only the memory
    invariant that already holds on arrival. *)

Definition safe_at a w rt (hs : nat -> nat -> havoc) code : assertion :=
  fun n pc v => intact a w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
      safe_attempt rt (hs n pc) a w (Ins name suffix args) v.

Lemma permitted_at a w rt hs code pc n v name suffix args op k stack :
  well_placed a w -> poll_contract a w rt ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  holds_all a w k v -> permitted a w v op stack ->
  safe_at a w rt hs code n pc v /\
  forall dst t, audit_step rt (hs n pc) op v = Some (Continue dst,t) ->
    holds_all a w (propagate op stack k) t.
Proof.
  intros Layout Contract At Decode Known Permit. split.
  - split; [exact (proj1 Known)|].
    intros name' suffix' args' At'. rewrite At in At'. injection At' as <- <- <-.
    exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract Known Decode Permit).
  - intros dst t Step.
    exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Contract Known Permit Step).
Qed.

Lemma explains_permitted a w rt hs entry code pc pre name suffix args op stack :
  well_placed a w -> poll_contract a w rt ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  permission a pre op = Some stack ->
  explains rt hs entry code (initial w) (holds_all a w) (safe_at a w rt hs code) pc pre
    (line_summary code pc (propagate op stack pre) (successors op)).
Proof.
  intros Layout Contract At Decode Test.
  eapply explains_instruction; [exact At|exact Decode|].
  intros n v _ Known.
  exact (permitted_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Contract At Decode Known
    (permission_sound _ _ _ _ _ _ Layout Known Test)).
Qed.

Definition audit_summaries a w rt hs entry code :=
  summaries_sound rt hs entry code (initial w)
    (holds_all a w) (safe_at a w rt hs code).

Lemma ordinary_summaries a w rt hs entry code cx :
  well_placed a w -> poll_contract a w rt ->
  audit_summaries a w rt hs entry code (single code (audit_transfer a code cx)).
Proof.
  intros Layout Contract. apply single_sound.
  - intros pc name pre n v At _ Known. split; [exact (proj1 Known)|].
    intros op suffix args At'. congruence.
  - intros pc name suffix args pre op post n v At Decode Test Seen Known.
    destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Test)
      as (stack & k & All & Permit & ->).
    exact (permitted_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Contract At Decode All Permit).
Qed.

(** ## Safety at every arrival

    A table can contain both single instructions and
    recognized sequences. The proof at an interior line
    uses the sequence's own invariant even though there
    is no table entry there. *)

Theorem sequence_safe a code entry check table :
  check_sequences code entry starts weaker check table = true ->
  (forall w rt hs, well_placed a w -> poll_contract a w rt ->
    audit_summaries a w rt hs entry code check) ->
  procedure_safe a code entry.
Proof.
  intros Checked Sound w rt hs Layout Contract n pc v Seen.
  exact (proj2 (sequence_induction rt hs entry code (initial w) (holds_all a w)
    starts weaker check table (safe_at a w rt hs code) Checked (starts_sound a w)
    (weaker_sound a w) (Sound _ _ _ Layout Contract) n pc v Seen)).
Qed.
