(** We run the ordinary control flow analysis with one
    extra source of range claims. Each reused access can
    draw on the ranges that its [[proof]] selects in the
    final IR. Incoming paths must still justify every fact
    they bring to the address calculation. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditClaims
  Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditDecodeProof
  Amd64AuditABI Amd64AuditABIRun Amd64Location Amd64CursorRules
  Amd64CursorSuggest Amd64CursorClaims.
Import ListNotations.
Local Open Scope list_scope.

(** ## Steps and edges

    The extension changes only the claims available before
    an instruction. The original transfer handles the
    operand, the effects of the step and the calling
    convention, including a leave or a return. *)

Definition cursor_transfer f pl rc rules a code cx :=
  with_saves (fun pc k =>
    audit_transfer a code cx pc (supplement f pl rc rules pc k)).

Lemma cursor_edges f pl rc rules a code entry cx w rt hs :
  Forall rule_ok rules ->
  well_placed a w -> poll_contract a w rt ->
  transfer_preserves rt hs entry code (initial w)
    (cursor_transfer f pl rc rules a code cx) (holds_all a w).
Proof.
  intros Rules Layout Contract. apply with_saves_preserves; [exact Layout|].
  intros n pc v pre l op post dst t Visit Line Decode Known Step Effect.
  pose proof (supplement_sound a w v f pl rc rules pc pre Layout Known Rules) as More.
  exact (edge_safe a w rt hs entry code cx Layout Contract
    n pc v _ l op post dst t Visit Line Decode More Step Effect).
Qed.

Definition cursor_check f pl rc rules a code entry cx :=
  check_control code entry starts weaker (cursor_transfer f pl rc rules a code cx).

Theorem cursor_check_sound f pl rc rules a code entry cx table :
  Forall rule_ok rules ->
  cursor_check f pl rc rules a code entry cx table = true ->
  location_table a code entry table /\ procedure_abi a code entry.
Proof.
  intros Rules Checked. split.
  - eapply control_location_table; [exact Checked|].
    intros w rt hs. now apply cursor_edges.
  - intros w rt hs Layout Contract n pc v Seen.
    pose proof (cursor_edges f pl rc rules a code entry cx w rt hs Rules Layout Contract)
      as Edges.
    destruct (control_sound rt hs entry code (initial w) starts weaker
      (cursor_transfer f pl rc rules a code cx) table (holds_all a w) Checked
      (starts_sound a w) (weaker_sound a w) Edges n pc v Seen)
      as (pre & Slot & Known & Line).
    split; [exact (proj1 Known)|]. intros name suffix args At.
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
      as (op & post & Decode & Accepted & _).
    destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
    split.
    + pose proof (supplement_sound a w v f pl rc rules pc pre Layout Known Rules) as More.
      destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen More Step)
        as (stack & k & All & Permit & _).
      exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
    + intros target t. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
      exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved).
Qed.

(** ## Inferring and checking the table

    The proposer can make any number of passes. The check
    covers every edge independently of the proposal budget,
    so a finite budget does not limit the number of visits. *)

Definition cursor_rows rounds sy md f pl rc a code entry cx :=
  let rules := cursor_rules sy md f pl rc in
  infer_table rounds code entry starts weaker (cursor_transfer f pl rc rules a code cx) common.

Definition cursor_abi rounds sy md f pl rc a code entry cx :=
  let rules := cursor_rules sy md f pl rc in
  let change := cursor_transfer f pl rc rules a code cx in
  check_control code entry starts weaker change
    (infer_table rounds code entry starts weaker change common).

Theorem cursor_abi_sound rounds sy md f pl rc a code entry cx :
  cursor_abi rounds sy md f pl rc a code entry cx = true ->
  location_table a code entry (cursor_rows rounds sy md f pl rc a code entry cx) /\
  procedure_abi a code entry.
Proof.
  exact (cursor_check_sound f pl rc _ a code entry cx
    (cursor_rows rounds sy md f pl rc a code entry cx) (cursor_rules_ok sy md f pl rc)).
Qed.
