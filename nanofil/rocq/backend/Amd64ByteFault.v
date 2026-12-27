(** A [[capability]] can authorize the whole word even
    when a page is missing. In this case the IR store
    succeeds. The native store is attempted, faults, and
    leaves all objects unchanged. No byte load follows.

    We first prove a general fact about trace prefixes.
    When a certified prefix contains no payload events, the
    machine has kept every initial object byte. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64Readback Amd64ReadbackRun Amd64ReadbackTrace Amd64ReadbackMemory
  Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource Amd64ReadbackByte
  Amd64ByteIR Amd64ByteIRResult Amd64ByteIRCaller Amd64ByteIRSource
  Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditAccess
  Amd64ReadbackCheck Amd64ReadbackStep Amd64LocationPermission Amd64ByteAgreement
  Amd64ByteAttempt Amd64AuditLast Amd64Observation Amd64LocationDecision
  Amd64ByteDenial Amd64LoopTrace Amd64ProcedureFlow Amd64LocationByte
  Amd64LocationEntry Amd64AuditBlocked Amd64CursorProgress Amd64CursorByteProgress
  Amd64CursorByteFault Amd64CursorBlocked.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma silent_update a code entry q value w rt hs tick pc v
    name suffix args act t :
  procedure_abi a code entry -> area_safe a code entry ->
  readback_spec a code entry q value ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
  observe_payload code pc v = [] -> same_payload w v -> same_payload w t.
Proof.
  intros Safe Areas Spec Layout Poll Seen At Step Empty Before x Cell.
  destruct (Spec w rt hs Layout Poll tick pc v name suffix args Seen At)
    as (pre & op & post & Decode & _ & _ & Attempt & _).
  destruct (proj2 (Safe w rt hs Layout Poll tick pc v Seen) name suffix args At)
    as [[other [stack [Got [_ [_ Effects]]]]] _].
  rewrite Decode in Got. injection Got as <-.
  pose proof (proj1 (Effects _ _ Step)) as Effect.
  unfold readback_attempt in Attempt. unfold instruction_effect in Effect.
  unfold observe_payload in Empty. rewrite At, Decode in Empty. unfold payload_events in Empty.
  rewrite <- (Before x Cell).
  destruct (touches op) as [|addr n need| | |] eqn:Touch; try contradiction.
  - now rewrite (proj2 Effect).
  - destruct Effect as [_ [_ Memory]]. destruct need.
    + now rewrite Memory.
    + apply Memory.
      pose proof (Areas _ _ _ Layout Poll _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Area.
      assert (~ (effective_address addr v <= x < effective_address addr v + n)).
      { intro Hit.
        destruct (payload_area _ _ _ _ _ _ _ _ Layout Area Cell Hit) as [Payload _].
        unfold is_payload in Empty. rewrite Payload in Empty. discriminate. }
      lia.
Qed.

Lemma silent_prefix a code entry q value w rt hs tick pc v tr :
  procedure_abi a code entry -> area_safe a code entry ->
  readback_spec a code entry q value ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  observes rt hs code tick pc v tr ->
  payload_trace code v tr = [] -> same_payload w v -> same_payload w (state_after v tr).
Proof.
  intros Safe Areas Spec Layout Poll Seen Trace. revert Seen.
  induction Trace as [tick pc v|tick pc v name tr At Trace IH|
    tick pc v name suffix args act t At Step|
    tick pc v name suffix args dst t next tr At Step Next Trace IH];
    intros Seen Empty Same.
  - exact Same.
  - exact (IH (ArriveLabel _ _ _ _ _ _ _ _ _ Seen At) Empty Same).
  - unfold payload_trace in Empty. cbn [projected] in Empty.
    rewrite Nat2Z.id, app_nil_r in Empty.
    exact (silent_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Safe Areas Spec Layout Poll Seen At Step Empty Same).
  - unfold payload_trace in Empty. cbn [projected] in Empty. rewrite Nat2Z.id in Empty.
    apply app_eq_nil in Empty as [NoneHere Rest].
    exact (IH (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen At Step Next) Rest
      (silent_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Safe Areas Spec Layout Poll Seen At Step NoneHere Same)).
Qed.

(** ## The last state and the missing page

    The runner identifies the blocked instruction. We
    recover its actual address and show that the full
    prefix before it contains no successful object access.
    Every finite observation is a prefix of this trace. *)

Definition faulting_store code w rt hs pc :=
  exists fuel tick v tr,
    first_blocked fuel rt hs byte_entry code (initial w) = Some (tick,pc) /\
    arrives rt hs byte_entry code (initial w) tick pc v /\
    observe_payload code pc v = [Access (byte_base w) 8 Write] /\
    state_after (initial w) tr = v /\
    same_payload w v /\ payload_trace code (initial w) tr = [] /\
    (forall part, loop_trace rt hs byte_entry code (initial w) part <->
      exists tail, tr = part ++ tail) /\
    forall budget, run_loop budget rt hs byte_entry code (initial w) = None.

Lemma projected_store n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_code n d) (initial w) tick (byte_store_pc (choose_store n)) v ->
  observe_payload (byte_code n d) (byte_store_pc (choose_store n)) v =
    [Access (byte_base w) 8 Write] /\
  exists tr, prefix_at rt hs byte_entry (byte_code n d) (initial w)
               tick (byte_store_pc (choose_store n)) v tr /\
    payload_trace (byte_code n d) (initial w) tr = [].
Proof.
  intros Range Layout Poll Seen.
  destruct (progress_line _ _ _ (byte_store_progress _ _ (store_fits n) Range))
    as (name & suffix & args & op & Here & Decode & _ & Touch).
  destruct (byte_store_inputs n d w rt hs tick v Range Layout Poll Seen) as [Address _].
  unfold word_destination in Touch.
  split.
  - unfold observe_payload, byte_code. rewrite Here, Decode. unfold payload_events.
    rewrite Touch, base_operand, Address. reflexivity.
  - exact (readback_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (byte_result_checked n d Range) Layout Poll Seen Here Decode Touch eq_refl).
Qed.

Theorem byte_mapping_fault n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  accessible S64 (byte_base w) (initial w) = false ->
  faulting_store (byte_code n d) w rt hs (byte_store_pc (choose_store n)).
Proof.
  intros Range Layout Poll Ready Pass Map.
  destruct (byte_first_fault n d w rt hs Range Layout Poll Ready Pass Map) as (fuel & tick & Fault).
  destruct (first_blocked_sound _ _ _ _ _ _ _ _ Fault)
    as [(v & name & suffix & args & Seen & _ & _) Stop].
  destruct (projected_store n d w rt hs tick v Range Layout Poll Seen)
    as [Attempt [tr [[Len [State More]] Empty]]].
  pose proof (More [] (ObserveNothing _ _ _ _ _ _)) as Prefix. rewrite app_nil_r in Prefix.
  destruct (first_blocked_trace _ _ _ _ _ _ _ _ Fault) as (full & _ & Count & All).
  destruct (proj1 (All tr) Prefix) as (tail & Eq). subst full.
  rewrite length_app, Len in Count.
  assert (List.length tail = 0)%nat by lia.
  apply length_zero_iff_nil in H as ->. rewrite app_nil_r in All.
  exists fuel,tick,v,tr. split; [exact Fault|]. split; [exact Seen|].
  split; [exact Attempt|]. split; [exact State|]. split; [|exact (conj Empty (conj All Stop))].
  destruct Prefix as (pc & Entry & Trace). rewrite <- State.
  apply (silent_prefix byte_bounds (byte_code n d) byte_entry (byte_query d) (wrap S64 n)
    w rt hs 0 pc (initial w) tr).
  - exact (byte_abi n d Range).
  - exact (abi_table_areas _ _ _ _ _ (byte_checked _ d (store_fits n) Range)).
  - exact (byte_readback n d Range).
  - exact Layout.
  - exact Poll.
  - exact (ArriveEntry _ _ _ _ _ _ Entry).
  - exact Trace.
  - exact Empty.
  - intros x _. reflexivity.
Qed.
