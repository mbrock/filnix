(** We compare the contents of every object before and
    after a certified store and load. A byte outside the
    selected word cannot change. This is true on any visit,
    even if a later instruction faults.

    We use the physical ranges of the operands. A write to
    a stack slot or a field of the thread record cannot
    overlap a byte of any object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location Amd64Readback
  Amd64ReadbackCheck Amd64ReadbackStep Amd64ReadbackRun Amd64AuditRun
  Amd64AuditABIRun Amd64AuditLast Amd64ProcedureLoop Amd64AuditArea.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition outside_word q w x := x < rb_base q w \/ rb_base q w + 8 <= x.

Definition preserves_other_bytes q w v :=
  forall x, payload_cell w x -> outside_word q w x ->
    bytes v x = bytes (initial w) x.

Lemma readback_effect a code entry q value w rt hs tick pc v
    name suffix args act t :
  procedure_abi a code entry -> area_safe a code entry ->
  readback_spec a code entry q value ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
  forall x, payload_cell w x -> outside_word q w x -> bytes t x = bytes v x.
Proof.
  intros Safe Areas Spec Layout Poll Seen At Step x Cell Outside.
  destruct (Spec w rt hs Layout Poll tick pc v name suffix args Seen At)
    as (pre & op & post & Decode & _ & _ & Attempt & _).
  destruct (proj2 (Safe w rt hs Layout Poll tick pc v Seen) name suffix args At)
    as [[other [stack [Got [_ [_ Effects]]]]] _].
  rewrite Decode in Got. injection Got as <-.
  pose proof (proj1 (Effects _ _ Step)) as Effect.
  unfold readback_attempt in Attempt. unfold instruction_effect in Effect.
  destruct (touches op) as [|addr n need| | |] eqn:Touch; try contradiction.
  - now rewrite (proj2 Effect).
  - destruct Effect as [_ [_ Memory]]. destruct need.
    + now rewrite Memory.
    + apply Memory. pose proof (Areas _ _ _ Layout Poll _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch)
        as Area.
      destruct (Z_lt_ge_dec x (effective_address addr v)) as [Lo|Lo]; [now left|].
      destruct (Z_lt_ge_dec x (effective_address addr v + n)) as [Hi|Hi]; [|right; lia].
      assert (Overlap : effective_address addr v <= x < effective_address addr v + n) by lia.
      destruct (payload_area _ _ _ _ _ _ _ _ Layout Area Cell Overlap) as [Payload _].
      destruct (Attempt Payload) as [_ [-> ->]]. exact Outside.
Qed.

Theorem readback_memory a code entry q value w rt hs tick pc v :
  procedure_abi a code entry -> area_safe a code entry ->
  readback_spec a code entry q value ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  preserves_other_bytes q w v.
Proof.
  intros Safe Areas Spec Layout Poll Seen.
  induction Seen as [pc Label|tick pc u name Seen IH At|
    tick pc u name suffix args dst t next Seen IH At Step Next].
  - intros x _ _. reflexivity.
  - exact IH.
  - intros x Cell Outside. rewrite <- (IH x Cell Outside).
    exact (readback_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Safe Areas Spec Layout Poll Seen At Step x Cell Outside).
Qed.

(** ## The final contents

    On a normal return, every byte in the selected word
    has the value written by the store. Every other object
    byte retains its initial value. The initial bytes in the
    word can be arbitrary. *)

Theorem readback_exit_memory a code entry q value w rt hs fuel why t trace :
  procedure_abi a code entry -> area_safe a code entry ->
  readback_spec a code entry q value ->
  well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  preserves_other_bytes q w t.
Proof.
  intros Safe Areas Spec Layout Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  intros x Cell Outside.
  rewrite (readback_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Safe Areas Spec Layout Poll Seen At Step x Cell Outside).
  exact (readback_memory _ _ _ _ _ _ _ _ _ _ _ Safe Areas Spec Layout Poll Seen x Cell Outside).
Qed.

Definition stored_image q w value t :=
  forall x, payload_cell w x ->
    bytes t x = write_at S64 (bytes (initial w)) (rb_base q w) value x.

Lemma readback_image a q w value t :
  word_written a q w value t -> preserves_other_bytes q w t -> stored_image q w value t.
Proof.
  intros [_ _ Word] Other x Cell.
  destruct (Z_lt_ge_dec x (rb_base q w)) as [Lo|Lo].
  - rewrite (Other _ Cell (or_introl Lo)). symmetry. apply write_bytes_outside. now left.
  - destruct (Z_lt_ge_dec x (rb_base q w + 8)) as [Hi|Hi].
    + set (i := x - rb_base q w).
      assert (Range : 0 <= i < 8) by (unfold i; lia).
      replace x with (rb_base q w + i) by (unfold i; lia).
      rewrite (Word _ Range). symmetry. apply write_bytes_inside. exact Range.
    + assert (After : rb_base q w + 8 <= x) by lia.
      rewrite (Other _ Cell (or_intror After)). symmetry. apply write_bytes_outside. now right.
Qed.

Theorem certified_readback a code entry cx q value table phases w rt hs fuel target t trace :
  check_readback a code entry cx q value table phases = true ->
  well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (Returned target,t,trace) ->
  readback_result a q w value t /\ stored_image q w value t.
Proof.
  intros Checked Layout Poll Run.
  destruct (readback_sound _ _ _ _ _ _ _ _ Checked) as [Safe Spec].
  pose proof (readback_returns _ _ _ _ _ _ _ _ _ _ _ _ Spec Layout Poll Run) as Result.
  unfold check_readback in Checked.
  apply andb_true_iff in Checked as [Header _]. apply andb_true_iff in Header as [Table _].
  pose proof (abi_table_areas _ _ _ _ _ Table) as Areas.
  split; [exact Result|]. apply (readback_image a); [exact (proj1 Result)|].
  exact (readback_exit_memory _ _ _ _ _ _ _ _ _ _ _ _ Safe Areas Spec Layout Poll Run).
Qed.
