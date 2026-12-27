(** A caller may give the procedure no writable objects.
    Some input [[capability|capabilities]] can be null or
    read-only. Others can name objects whose bounds have
    collapsed after deallocation.

    In that case the procedure checker rules out even
    reaching a payload write. The procedure can still
    update its own frame and the thread's frame link. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditDecode
  Amd64AuditEffect Amd64AuditAccess Amd64AuditPermit Amd64AuditCheck
  Amd64AuditRun Amd64AuditBytes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Empty write permissions

    An ordinary object grant permits a write only when its
    region has space for the operand. We test every incoming
    grant, since different arguments can refer to the same
    object. *)

Definition no_writable_roots a w :=
  forall root obj, In root (root_registers a) ->
    authority w root = Obj (root_word w root) ->
    object_region (root_word w root) (m_regions (objects w)) = Some obj ->
    r_end obj <= root_word w root.

Lemma no_writable_payload a w p n al :
  well_placed a w -> no_writable_roots a w -> 0 < n ->
  ~ admitted_payload a w p n Write al.
Proof.
  intros Layout Closed Positive (root & obj & Member & Region & Begin & End & Pass).
  pose proof (payload_grant _ _ _ _ _ _ Layout Member Pass) as Own.
  specialize (Closed _ _ Member Own Region). lia.
Qed.

Lemma no_writable_outside a w x :
  well_placed a w -> no_writable_roots a w ->
  (x < sp w - stack_depth a \/ sp w <= x) ->
  (x < thread w + 16 \/ thread w + 24 <= x) ->
  outside_writes a w x.
Proof.
  intros Layout Closed Stack Link. apply (caller_byte_outside _ _ _ Layout).
  split; [exact Stack|]. split; [exact Link|].
  intros root obj Member Own Region. specialize (Closed _ _ Member Own Region). lia.
Qed.

(** ## An attempted write

    The destination might be unmapped. We use only the
    permission established before the instruction runs, so
    a fault cannot hide an attempted write. *)

Theorem no_payload_write a code entry w rt hs n pc v name suffix args op addr width :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  no_writable_roots a w ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width Write -> area_of addr = Payload ->
  ~ arrives rt hs entry code (initial w) n pc v.
Proof.
  intros Safe Layout Contract Closed At Decode Touch PayloadArea Seen.
  destruct (Safe _ _ _ Layout Contract _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (decoded & stack & Actual & _ & Permission & _).
  rewrite Decode in Actual. injection Actual as <-.
  destruct (Permission _ _ _ Touch) as (_ & Positive & _ & _ & Grants & _).
  exact (no_writable_payload _ _ _ _ _ Layout Closed Positive (Grants PayloadArea)).
Qed.
