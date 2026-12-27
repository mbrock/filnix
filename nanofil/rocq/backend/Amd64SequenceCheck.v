(** We ask the checker to recognize an address calculation
    and a byte load at a specified position in a procedure.
    The rest of the procedure uses the ordinary rules.
    Acceptance requires the proposed table to contain the
    sequence head and leave its interior empty. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditClaims
  Amd64AuditCheck Amd64AuditRun Amd64SequencePath Amd64SequenceTable
  Amd64SequenceControl Amd64SequenceLine Amd64SequenceAudit
  Amd64SequenceInfer Amd64SequenceByte.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Proposing and checking a partition

    The proposer may run for any number of rounds. It
    follows the exits of the pair as one step, without
    running the ordinary transfer function at the load. *)

Definition byte_checker a code cx pc d mark :=
  require_at pc (summarize_byte code pc d mark) (single code (audit_transfer a code cx)).

Definition byte_table rounds a code entry cx pc d mark :=
  sequence_table rounds code entry starts weaker common (byte_checker a code cx pc d mark).

Definition audit_byte_sequence rounds a code entry cx pc d mark :=
  let table := byte_table rounds a code entry cx pc d mark in
  match nth_error table pc with
  | Some (Some _) =>
      check_sequences code entry starts weaker (byte_checker a code cx pc d mark) table
  | _ => false
  end.

Lemma byte_sequence_checked rounds a code entry cx pc d mark :
  audit_byte_sequence rounds a code entry cx pc d mark = true ->
  let table := byte_table rounds a code entry cx pc d mark in
  check_sequences code entry starts weaker (byte_checker a code cx pc d mark) table = true /\
  exists pre span, nth_error table pc = Some (Some pre) /\
    summarize_byte code pc d mark pre = Some span /\
    check_span weaker table pc span = true.
Proof.
  unfold audit_byte_sequence. cbv zeta.
  destruct (nth_error _ _) as [[pre|]|] eqn:Here; try discriminate.
  intro Checked. split; [exact Checked|].
  destruct (head_checked _ _ _ _ _ _ _ _ Checked Here) as (span & At & Ok).
  unfold byte_checker, require_at in At. rewrite Nat.eqb_refl in At.
  exists pre,span. now split.
Qed.

(** ## The safety guarantee

    The validity of the table is independent of the
    caller's values. We instantiate the local proofs for
    each caller and each choice of undefined flags. *)

Lemma byte_checker_sound a w rt hs entry code cx pc d mark :
  well_placed a w -> poll_contract a w rt ->
  audit_summaries a w rt hs entry code (byte_checker a code cx pc d mark).
Proof.
  intros Layout Contract. apply require_at_sound.
  - intros pre span Test.
    exact (summarize_byte_sound _ _ _ _ _ _ _ _ _ _ _ Layout Contract Test).
  - exact (ordinary_summaries _ _ _ _ _ _ _ Layout Contract).
Qed.

Theorem audit_byte_sequence_safe rounds a code entry cx pc d mark :
  audit_byte_sequence rounds a code entry cx pc d mark = true ->
  procedure_safe a code entry.
Proof.
  intro Accepted.
  destruct (byte_sequence_checked _ _ _ _ _ _ _ _ Accepted) as [Checked _].
  eapply sequence_safe; [exact Checked|]. intros w rt hs.
  apply byte_checker_sound.
Qed.

(** Even when the load follows a label, every arrival
    at that instruction has an actual path from the
    address calculation with the required permission. *)
Theorem audit_byte_prefix rounds a code entry cx pc d mark w rt hs n i v :
  audit_byte_sequence rounds a code entry cx pc d mark = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) n i v ->
  interior pc (List.length (byte_body d mark)) i ->
  exists pre tick u,
    byte_covered pre d = true /\
    arrives rt hs entry code (initial w) tick pc u /\ holds_all a w pre u /\
    prefix rt hs code pc (List.length (byte_body d mark)) tick u n i v.
Proof.
  intros Accepted Layout Contract Seen Within.
  destruct (byte_sequence_checked _ _ _ _ _ _ _ _ Accepted)
    as [Checked (pre & span & Here & Summary & Ok)].
  pose proof (proj1 (sequence_induction _ _ _ _ _ _ _ _ _ _ _ Checked
    (starts_sound a w) (weaker_sound a w)
    (byte_checker_sound _ _ _ _ _ _ _ _ _ _ Layout Contract) n i v Seen)) as Visit.
  assert (Selected : byte_checker a code cx pc d mark pc pre = Some span).
  { unfold byte_checker, require_at. now rewrite Nat.eqb_refl. }
  unfold summarize_byte in Summary. cbv zeta in Summary.
  destruct (_ && _) eqn:Test; [|discriminate]. injection Summary as <-.
  destruct (covered_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Visit Here Selected Ok Within)
    as (tick & u & Path).
  exists pre,tick,u. split; [exact (proj2 (proj1 (andb_true_iff _ _) Test))|exact Path].
Qed.
