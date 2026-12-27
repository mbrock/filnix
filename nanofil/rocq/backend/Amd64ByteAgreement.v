(** Suppose the source stores a word and asks for its
    fourth byte. Reading the last byte would be safe, but
    it would implement a different program. We compare
    the exact accesses, the result and the stored bytes
    with the IR execution.

    We first accept any implementation with a checked
    certificate. We then specialize the proof to ordinary
    compiler output and discharge the certificate premise. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64Readback Amd64ReadbackRun Amd64ReadbackTrace Amd64ReadbackMemory
  Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource Amd64ReadbackByte
  Amd64ByteIR Amd64ByteIRResult Amd64ByteIRCaller Amd64ByteIRSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition byte_base w := get_reg S64 RDX (initial w).
Definition byte_after n w := byte_written n (objects w) (byte_argument w).

Definition byte_events d w :=
  [Access (byte_base w) 8 Write; Access (byte_base w + d) 1 Read].

Record byte_agreement n d code w target t trace : Prop := {
  byte_restored : restored byte_bounds w target t;
  byte_status : get_reg S8 RAX t = 0;
  byte_answer : get_reg S32 RDX t = byte_value n d;
  byte_ir_run :
    byte_source_run (byte_source n d) (objects w) (byte_argument w) (byte_after n w)
      (Ret (WInt (get_reg S32 RDX t)));
  byte_contents : forall i, 0 <= i < 8 ->
    bytes t (byte_base w + i) = m_bytes (byte_after n w) (byte_base w + i);
  byte_unchanged : forall x, payload_cell w x ->
    x < byte_base w \/ byte_base w + 8 <= x ->
    bytes t x = bytes (initial w) x;
  byte_traffic : payload_trace code (initial w) trace = byte_events d w
}.

(** ## Comparing the object memories

    The incoming bytes of the word never have to agree.
    The store overwrites them all. For every other byte,
    the two executions preserve any agreement on entry. *)

Theorem byte_memory_agrees n d code w target t trace :
  byte_agreement n d code w target t trace ->
  forall x, payload_cell w x ->
    (x < byte_base w \/ byte_base w + 8 <= x ->
      bytes (initial w) x = m_bytes (objects w) x) ->
    bytes t x = m_bytes (byte_after n w) x.
Proof.
  intros Agree x Cell Input.
  destruct (Z_lt_ge_dec x (byte_base w)) as [Lo|Lo].
  - assert (Outside : x < byte_base w \/ byte_base w + 8 <= x) by lia.
    rewrite (byte_unchanged _ _ _ _ _ _ _ Agree _ Cell Outside), (Input Outside).
    symmetry. exact (byte_written_outside n (objects w) (byte_argument w) x Outside).
  - destruct (Z_lt_ge_dec x (byte_base w + 8)) as [Hi|Hi].
    + set (i := x - byte_base w).
      assert (Range : 0 <= i < 8) by (unfold i; lia).
      replace x with (byte_base w + i) by (unfold i; lia).
      exact (byte_contents _ _ _ _ _ _ _ Agree i Range).
    + assert (Outside : x < byte_base w \/ byte_base w + 8 <= x) by lia.
      rewrite (byte_unchanged _ _ _ _ _ _ _ Agree _ Cell Outside), (Input Outside).
      symmetry. exact (byte_written_outside n (objects w) (byte_argument w) x Outside).
Qed.

(** ## The same calling convention with a larger frame

    The result depends on the argument registers. It
    does not depend on the stack space reserved by the
    allocator or the line that carries the literal. *)

Lemma frame_fits_byte depth w :
  72 <= depth -> well_placed (CallBounds depth [RCX]) w -> well_placed byte_bounds w.
Proof.
  intros Fits [Depth Top Thread Apart Frame Fields Separate Small Headers Roots].
  cbn [stack_depth] in Depth, Apart, Frame.
  constructor; try assumption.
  - change (stack_depth byte_bounds) with 72. lia.
  - change (stack_depth byte_bounds) with 72. lia.
  - intros b r Here. specialize (Frame _ _ Here). change (stack_depth byte_bounds) with 72. lia.
Qed.

Lemma same_byte_return depth w target t :
  restored (CallBounds depth [RCX]) w target t -> restored byte_bounds w target t.
Proof.
  intros [[Headers Back Protected] Address Stack Regs].
  constructor; try assumption. constructor; assumption.
Qed.

Lemma checked_store_grant depth literal d w value t :
  word_written (CallBounds depth [RCX]) (Readback RDX d literal) w value t ->
  caller_check w = Some ok.
Proof.
  intros [_ (root & reg & Member & _ & _ & _ & Grant) _].
  change (In root [RCX]) in Member. destruct Member as [<-|[]]. exact Grant.
Qed.

Lemma byte_store_grant n d w t :
  word_written byte_bounds (byte_query d) w (wrap S64 n) t ->
  caller_check w = Some ok.
Proof. exact (checked_store_grant 72 27 d w (wrap S64 n) t). Qed.

(** ## Translation validation and compiler correctness

    The validation theorem accepts any code that passes
    the two checks for this caller and the requested byte.
    In particular, the register used for the load is free
    to vary. The second theorem supplies the certificates
    for the compiler's own choice. *)

Theorem validated_return_at depth literal n d code cx table phases w rt hs fuel target t trace :
  72 <= depth ->
  check_readback (CallBounds depth [RCX]) code byte_entry cx (Readback RDX d literal) (wrap S64 n)
    table phases = true ->
  well_placed (CallBounds depth [RCX]) w -> poll_contract (CallBounds depth [RCX]) w rt ->
  run_loop fuel rt hs byte_entry code (initial w) = Some (Returned target,t,trace) ->
  byte_agreement n d code w target t trace.
Proof.
  intros Size Checked Layout Poll Run.
  pose proof (proj1 (readback_sound _ _ _ _ _ _ _ _ Checked)) as Safe.
  pose proof (readback_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Run) as Events.
  destruct (certified_readback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Run)
    as [[Word [Answer Status]] Image].
  assert (Range : 0 <= d < 8).
  { unfold check_readback in Checked.
    rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in Checked. exact (proj2 (proj1 Checked)). }
  change (get_reg S32 RDX t = byte_value n d) in Answer.
  constructor.
  - apply (same_byte_return depth). exact (abi_returns _ _ _ _ _ _ _ _ _ _ Safe Layout Poll Run).
  - exact Status.
  - exact Answer.
  - rewrite Answer. apply (proj2 (byte_source_run_iff _ _ _ _ _ _ Range)).
    exact (caller_success n d w Range (frame_fits_byte _ _ Size Layout)
      (checked_store_grant _ _ _ _ _ _ Word)).
  - intros i Index. refine (eq_trans (word_bytes _ _ _ _ _ Word i Index) _).
    symmetry. exact (byte_written_inside n (objects w) (byte_argument w) i Index).
  - intros x Cell Outside. rewrite (Image _ Cell).
    apply write_bytes_outside. exact Outside.
  - exact Events.
Qed.

Theorem validated_byte_return n d code cx table phases w rt hs fuel target t trace :
  check_readback byte_bounds code byte_entry cx (byte_query d) (wrap S64 n)
    table phases = true ->
  well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  run_loop fuel rt hs byte_entry code (initial w) = Some (Returned target,t,trace) ->
  byte_agreement n d code w target t trace.
Proof.
  exact (validated_return_at 72 27 n d code cx table phases w rt hs fuel target t trace ltac:(lia)).
Qed.

Theorem compiled_byte_return n d w rt hs fuel target t trace :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  run_loop fuel rt hs byte_entry (byte_code n d) (initial w) = Some (Returned target,t,trace) ->
  byte_agreement n d (byte_code n d) w target t trace.
Proof.
  intro Range.
  exact (validated_byte_return _ _ _ _ _ _ _ _ _ _ _ _ _ (byte_result_checked n d Range)).
Qed.
