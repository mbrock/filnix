(** What happens to a byte the caller wants to keep? If
    no permitted write reaches it and the poll helper
    preserves it, the byte stays equal to its entry value.

    We prove this at every instruction and after every
    successful step. The result also applies to a procedure
    that faults, loops or stops at a failure handler. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Labels Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopAttempt
  Amd64Poll Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditCheck Amd64AuditRun Amd64AuditLast.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's byte

    The caller can exclude a byte from the frame, the
    thread link and the objects that the procedure can write.
    We also accept any direct proof that all permitted
    writes miss the byte. *)

Definition outside_writes a w x :=
  forall p n, allowed a w p n Write -> x < p \/ p + n <= x.

Definition outside_poll w rt x :=
  forall v t, get_reg S64 RDI v = thread w ->
    call_helper rt poll_helper v = Some t -> bytes t x = bytes v x.

Definition caller_byte a w x :=
  (x < sp w - stack_depth a \/ sp w <= x) /\
  (x < thread w + 16 \/ thread w + 24 <= x) /\
  forall root obj, In root (root_registers a) ->
    authority w root = Obj (root_word w root) ->
    object_region (root_word w root) (m_regions (objects w)) = Some obj ->
    x < root_word w root \/ r_end obj <= x.

Lemma caller_byte_outside a w x :
  well_placed a w -> caller_byte a w x -> outside_writes a w x.
Proof.
  intros Layout (Stack & Thread & Payload) p n Permit.
  destruct Permit as [Lo Hi Limit|Lo Hi Limit|root reg Never|root reg al Root Found Lo Hi Pass].
  - specialize (Limit eq_refl). lia.
  - specialize (Limit eq_refl). lia.
  - discriminate.
  - specialize (Payload _ _ Root (payload_grant _ _ _ _ _ _ Layout Root Pass) Found). lia.
Qed.

(** The helper receives the caller's thread pointer. For
    any other instruction the memory effect identifies a
    single operand or leaves memory unchanged. *)

Theorem step_preserves_byte rt h a w l v act t x :
  safe_attempt rt h a w l v -> outside_writes a w x -> outside_poll w rt x ->
  procedure_step rt h l v = Some (act,t) -> bytes t x = bytes v x.
Proof.
  intros (op & stack & Decode & [Convention Permit] & _ & After) Outside Poll Step.
  pose proof (proj1 (After _ _ Step)) as Effect.
  unfold instruction_effect in Effect.
  destruct (touches op) as [|addr n need|name| |] eqn:Mode.
  - now rewrite (proj2 Effect).
  - destruct Effect as (_ & _ & Bytes). destruct need.
    + now rewrite Bytes.
    + apply Bytes, Outside. exact (proj1 Permit).
  - apply helper_touch in Mode. subst op.
    destruct Convention as [-> ThreadReg].
    rewrite (Amd64AuditDecodeProof.audit_decode_sound rt h _ _ v Decode) in Step.
    cbn [audit_step] in Step.
    destruct (call_helper rt poll_helper v) as [u|] eqn:Call; [|discriminate].
    injection Step as _ <-. exact (Poll _ _ ThreadReg Call).
  - contradiction.
  - contradiction.
Qed.

(** ## Every visit to a line

    Each arrival has a finite chain of predecessor steps.
    Induction along that chain does not require the whole
    procedure to terminate. *)

Theorem arrival_byte a code entry w rt hs x :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  outside_writes a w x -> outside_poll w rt x ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    bytes v x = bytes (initial w) x.
Proof.
  intros Safe Layout Contract Outside Poll n pc v Seen.
  induction Seen as [pc Entry|n pc v name Before IH At|
                     n pc v name suffix args dst t next Before IH At Step Next].
  - reflexivity.
  - exact IH.
  - destruct (Safe _ _ _ Layout Contract _ _ _ Before) as [_ Every].
    rewrite (step_preserves_byte _ _ _ _ _ _ _ _ _ (Every _ _ _ At) Outside Poll Step).
    exact IH.
Qed.

Theorem visit_preserves_byte a code entry w rt hs x :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  outside_writes a w x -> outside_poll w rt x ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    bytes v x = bytes (initial w) x /\
    forall name suffix args act t, nth_error code pc = Some (Ins name suffix args) ->
      procedure_step rt (hs n pc) (Ins name suffix args) v = Some (act,t) ->
      bytes t x = bytes (initial w) x.
Proof.
  intros Safe Layout Contract Outside Poll n pc v Seen.
  pose proof (arrival_byte _ _ _ _ _ _ _ Safe Layout Contract Outside Poll _ _ _ Seen) as Before.
  split; [exact Before|]. intros name suffix args act t At Step.
  destruct (Safe _ _ _ Layout Contract _ _ _ Seen) as [_ Every].
  exact (eq_trans (step_preserves_byte _ _ _ _ _ _ _ _ _
    (Every _ _ _ At) Outside Poll Step) Before).
Qed.

Corollary loop_preserves_byte a code entry w rt hs fuel why t trace x :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  outside_writes a w x -> outside_poll w rt x ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  bytes t x = bytes (initial w) x.
Proof.
  intros Safe Layout Contract Outside Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  destruct (visit_preserves_byte _ _ _ _ _ _ _ Safe Layout Contract Outside Poll _ _ _ Seen)
    as [_ After].
  exact (After _ _ _ _ _ At Step).
Qed.

Corollary procedure_preserves_byte a code entry w rt hs why t trace x :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  outside_writes a w x -> outside_poll w rt x -> unique_labels code = true ->
  run_procedure rt hs entry code (initial w) = Some (why,t,trace) ->
  bytes t x = bytes (initial w) x.
Proof.
  intros Safe Layout Contract Outside Poll Unique Run.
  exact (loop_preserves_byte _ _ _ _ _ _ _ _ _ _ _ Safe Layout Contract Outside Poll
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.

(** ## Observing the whole trace

    The observer can stop after any finite number of
    instructions. Every state it records agrees with the
    caller on each byte outside the two write sets. *)

Theorem trace_preserves_byte a code entry w rt hs trace x :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  outside_writes a w x -> outside_poll w rt x ->
  loop_trace rt hs entry code (initial w) trace ->
  Forall (fun event => bytes (snd event) x = bytes (initial w) x) trace.
Proof.
  intros Safe Layout Contract Outside Poll (start & Entry & Path).
  pose proof (visit_preserves_byte a code entry w rt hs x Safe Layout Contract Outside Poll) as Every.
  enough (All : forall n pc u tr, observes rt hs code n pc u tr ->
    arrives rt hs entry code (initial w) n pc u ->
    Forall (fun event => bytes (snd event) x = bytes (initial w) x) tr).
  { exact (All _ _ _ _ Path (ArriveEntry _ _ _ _ _ _ Entry)). }
  clear Path Entry. intros n first u events Visit.
  induction Visit as [|tick pc s name tr At Path IH|
    tick pc s op suffix args act v At Step|
    tick pc s op suffix args dst v next tr At Step Next Path IH]; intro Seen.
  - constructor.
  - apply IH. eapply ArriveLabel; eassumption.
  - constructor; [|constructor]. exact (proj2 (Every _ _ _ Seen) _ _ _ _ _ At Step).
  - constructor.
    + exact (proj2 (Every _ _ _ Seen) _ _ _ _ _ At Step).
    + apply IH. eapply ArriveNext; eassumption.
Qed.

Corollary loop_preserves_word a code entry w rt hs fuel why t trace z p :
  procedure_safe a code entry -> well_placed a w -> poll_contract a w rt ->
  (forall i, 0 <= i < Z.of_nat (size_bytes z) ->
    outside_writes a w (p+i) /\ outside_poll w rt (p+i)) ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  read_at z (bytes t) p = read_at z (bytes (initial w)) p.
Proof.
  intros Safe Layout Contract Outside Run. apply read_at_agree.
  intros i Bound. destruct (Outside _ Bound) as [Miss Poll].
  exact (loop_preserves_byte _ _ _ _ _ _ _ _ _ _ _ Safe Layout Contract Miss Poll Run).
Qed.
