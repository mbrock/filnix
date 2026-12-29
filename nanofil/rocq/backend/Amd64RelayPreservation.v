(** We compare a return or trap in the fully
    checked IR with an execution of the
    allocated instructions. The caller maps
    the objects and stack, and the runtime
    resolves the report labels. When the poll
    helper leaves the payload alone, the final
    bytes agree on every object, including
    objects that the loop does not touch. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Procedure
  Amd64AuditWorld Amd64AuditAccess Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64EmitAttempts Amd64BufferModule
  Amd64WordMoves Amd64BufferCaller Amd64BufferImage Amd64MoveRegisters Amd64MovesFault
  Amd64CopyCode Amd64CursorLoopVisits Amd64CopyCaller Amd64CopyStart Amd64CopyTrips
  Amd64Relay Amd64RelayFinal Amd64RelayFuse Amd64RelayLayout Amd64RelayCode
  Amd64RelayCertificate Amd64RelayPermission Amd64RelayIR Amd64RelayCaller
  Amd64RelayPositions Amd64RelayData Amd64RelayTrips Amd64RelayFault Amd64RelayDenied.
From Backend Require Import Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64EmitTrial Amd64AuditInterface
  Amd64ByteIRSteps Amd64CopyIRCount Amd64CountedIR Amd64RelayValid Amd64RelayPre
  Amd64RelayCompiler Amd64RelayLowering Amd64RelayBaseline Amd64RelayReference.
From Backend Require Import Amd64Flow Amd64Memory Amd64AuditArea Amd64LocationReporter
  Amd64CopyDenied Amd64RelayEndToEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Record relay_caller w rt : Prop := {
  relay_layout_ok : well_placed relay_bounds w;
  relay_has_stack : frame_ready 104 w;
  relay_has_data : forall x, payload_cell w x -> mapped (initial w) x = true;
  relay_has_origin : copy_linked rt;
  relay_has_reports : forall need, exists descriptor,
    symbol_address rt (relay_descriptor need) = Some descriptor;
  relay_poll_ok : poll_contract relay_bounds w rt;
  relay_may_continue : (1 < copy_trips w)%nat -> relay_resumes w rt;
  relay_uninterrupted : copy_alone w rt
}.

Lemma caller_source w rt :
  relay_caller w rt -> relay_check_read w = Some ok -> source_mapped w = true.
Proof.
  intros Caller Load. apply all_mapped_spec. intros i Range.
  unfold move_address. cbn [relay_fetch displacement]. rewrite Z.add_0_r.
  apply (relay_has_data _ _ Caller).
  exact (relay_read_cells w (relay_layout_ok _ _ Caller) Load i Range).
Qed.

Lemma caller_target w rt d :
  -2147483648 <= d <= 2147483647 ->
  relay_caller w rt -> relay_check_read w = Some ok ->
  relay_check_write w d = Some ok -> target_mapped w d = true.
Proof.
  intros Fits Caller Load Store. pose proof (relay_layout_ok _ _ Caller) as Layout.
  pose proof (relay_granted w d Layout Load Store) as Grant.
  destruct (root_payload _ _ RCX (raw_address (buffer_base w) d) 8 Write 1 Layout
    (or_introl eq_refl) Store) as (root & reg & Member & Found & Bounds & Last & _).
  rewrite (relay_shift_ok w d Fits Grant) in Bounds,Last.
  apply all_mapped_spec. intros i Range. change (0 <= i < 8) in Range.
  apply (relay_has_data _ _ Caller). pose proof (root_address _ _ _ Layout Member). exists (root_id w root),reg.
  split; [exact Found|]. unfold move_address. cbn [relay_send displacement]. lia.
Qed.


(** ## The observable result

    A normal return restores the caller's
    registers and reports zero. The failure
    path instead passes the address, capability
    and check descriptor to the reporter. Both
    cases account for every payload attempt. *)

Definition observed_call code w rt hs memory why events (finish : machine -> Prop) :=
  exists t tr,
    completes rt hs copy_entry code (initial w) why t tr /\
    payload_image w memory t /\ finish t /\
    payload_trace code (initial w) tr = events /\
    ordered_attempts rt hs copy_entry code (initial w) events.

Definition denied_address w d need :=
  match need with
  | Read => buffer_base w
  | Write => raw_address (buffer_base w) d
  end.

Definition before_denial w need :=
  match need with
  | Read => []
  | Write => [move_event w relay_fetch]
  end.

Definition matches_relay d ws code w rt hs memory result :=
  match result with
  | RetVoid =>
      exists target, observed_call code w rt hs memory (Returned target)
        (copy_events w (relay_moves d ws) (copy_trips w))
        (fun t => restored relay_bounds w target t /\ get_reg S64 RAX t = 0)
  | Trap why =>
      exists need descriptor, relay_input_path d w (Some (need,why)) /\
        symbol_address rt (relay_descriptor need) = Some descriptor /\
        observed_call code w rt hs memory AccessFailure (before_denial w need)
          (reported_pointer (denied_address w d need) (root_word w RCX) descriptor)
  | _ => False
  end.

Lemma denial_matches d ws code w rt hs need why :
  relay_caller w rt -> relay_input_path d w (Some (need,why)) ->
  relay_denied code w rt hs d need ->
  matches_relay d ws code w rt hs (objects w) (Trap why).
Proof.
  intros Caller Path Denied.
  destruct (relay_has_reports _ _ Caller need) as [descriptor Link].
  destruct (Denied descriptor Link) as (t & tr & Run & Report & Same & Trace & Attempts).
  exists need,descriptor. split; [exact Path|]. split; [exact Link|].
  exists t,tr. split; [exact Run|]. split.
  - exact (image_initial w t (proj1 (relay_uninterrupted _ _ Caller)) Same).
  - exact (conj Report (conj Trace Attempts)).
Qed.


Lemma behavior_matches d ws code w rt hs path :
  -2147483648 <= d <= 2147483647 ->
  relay_caller w rt -> relay_input_path d w path ->
  relay_behavior d ws code w rt hs path ->
  matches_relay d ws code w rt hs (relay_after d ws w path) (relay_answer path).
Proof.
  intros Fits Caller Path Behavior.
  unfold relay_input_path in Path. destruct Path as [why Denied|why Load Denied|Load Store].
  - exact (denial_matches _ _ _ _ _ _ Read _ Caller (RelayReadTrap _ _ _ _ Denied) Behavior).
  - unfold relay_behavior in Behavior. rewrite (caller_source w rt Caller Load) in Behavior.
    exact (denial_matches _ _ _ _ _ _ Write _ Caller
      (RelayWriteTrap _ _ _ _ Load Denied) Behavior).
  - unfold relay_behavior in Behavior.
    rewrite (caller_source w rt Caller Load), (caller_target w rt d Fits Caller Load Store)
      in Behavior.
    destruct (proj2 Behavior (relay_may_continue _ _ Caller)) as
      (target & t & tr & Run & Restore & Status & Image & Trace & Attempts).
    exists target,t,tr. split; [exact Run|]. split; [exact (Image (relay_uninterrupted _ _ Caller))|].
    exact (conj (conj Restore Status) (conj Trace Attempts)).
Qed.


Definition preserves_relay src d ws code :=
  forall w rt hs, relay_caller w rt ->
  exists memory result,
    (forall fuel, trips_left (copy_input w) + 2 <= fuel ->
      forall m r, interprets_loop CMReference src w fuel m r <->
        m = memory /\ r = result) /\
    matches_relay d ws code w rt hs memory result.

Lemma simulation_preserves mode src d ws code :
  -2147483648 <= d <= 2147483647 ->
  relay_simulation mode src d (map (relay_at d) ws) code ->
  preserves_relay src d ws code.
Proof.
  intros Fits Sim w rt hs Caller.
  destruct (Sim w (relay_layout_ok _ _ Caller)) as (_ & path & Path & Observe & Behavior).
  specialize (Behavior rt hs (relay_poll_ok _ _ Caller) (relay_has_stack _ _ Caller)
    (relay_has_origin _ _ Caller)).
  exists (relay_after d (map (relay_at d) ws) w path), (relay_answer path).
  split; [exact Observe|].
  pose proof (behavior_matches d _ code w rt hs path Fits Caller Path Behavior) as Match.
  unfold matches_relay in Match. now rewrite same_relay_moves in Match.
Qed.

Theorem ordinary_relay_preserves mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  let src := relay_source d ws in
  exists ps code,
    compile_allocated_checks mode src = Pieces ps /\
    force_pieces ps = Some (single_output code) /\
    check_compilation certify_relay mode src = Some true /\
    preserves_relay src d ws code.
Proof.
  intros Mode Fits src.
  destruct (ordinary_relay_corresponds mode d ws Mode Fits)
    as (_ & _ & _ & _ & _ & Compile & Check & _ & Output & Simulation).
  exists (module_code_allocated (relay_final d ws)),
    (relay_code (relay_inline d (map (relay_at d) ws)) d (map (relay_at d) ws)).
  exact (conj Compile (conj (proj1 Output)
    (conj Check (simulation_preserves _ _ _ _ _ Fits Simulation)))).
Qed.
