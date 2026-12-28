(** We start at the unchecked loop and follow
    it through check insertion, optimization,
    register allocation and AMD64 emission.
    The compiler supplies a certificate that the
    native checker accepts. We also compare the
    interpreter before and after optimization
    and describe the native operations on the
    same input.

    The check inserter gives us the reference
    semantics. The theorem makes no claim about
    a C program that might have produced the
    unchecked loop. *)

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition interprets_loop mode src w fuel memory result :=
  match final_module mode src with
  | Some ([IFunc f] as md) =>
      let ge := mkGenv md [] InterpRuntime.free in
      exists fr, call_frame f [WPtr (buffer_argument w); WInt (copy_input w)] = Some fr /\
        returns_from ge (mkConfig fr [] (objects w) fuel) memory result
  | _ => False
  end.

Definition relay_equivalent mode src w :=
  forall fuel, 0 <= fuel -> forall memory result,
    interprets_loop CMReference src w fuel memory result <->
    interprets_loop mode src w fuel memory result.

Lemma relay_reference d ws :
  final_module CMReference (relay_source d ws) = Some (relay_inserted d ws) /\
  valid (relay_inserted d ws) = Some true.
Proof.
  destruct (relay_pipeline CMReference d ws) as (Final & Valid & _).
  exact (conj Final Valid).
Qed.

Theorem optimization_preserves_relay mode d ws w :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  well_placed relay_bounds w -> relay_equivalent mode (relay_source d ws) w.
Proof.
  intros Mode Fits Layout fuel Fuel memory result.
  destruct (final_relay mode d ws Mode Fits) as (Final & Valid & _).
  unfold interprets_loop. rewrite (proj1 (relay_reference d ws)), Final.
  destruct (relay_decision d w Layout) as [path Path].
  exact (checks_preserve_relay d ws (objects w) (buffer_argument w) (copy_input w) path Fits
    Valid (copy_input_range w) (get_reg_range S64 RDX (initial w)) (addresses_fit _ _ Layout)
    (empty_after_free _ _ Layout) Path fuel Fuel memory result).
Qed.


(** ## The compiler result

    The safety statement covers attempted
    accesses even when the machine cannot
    finish a load or store. The execution
    statement additionally names the sequence
    of attempts and the outcome of each check. *)

Definition relay_simulation mode src d targets code :=
  forall w, well_placed relay_bounds w ->
    relay_equivalent mode src w /\
    exists path, relay_input_path d w path /\
      (forall fuel, trips_left (copy_input w) + 2 <= fuel ->
       forall memory result, interprets_loop CMReference src w fuel memory result <->
          memory = relay_after d targets w path /\ result = relay_answer path) /\
      (forall rt hs, poll_contract relay_bounds w rt -> frame_ready 104 w ->
        copy_linked rt -> relay_behavior d targets code w rt hs path).

Theorem ordinary_relay_corresponds mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  let src := relay_source d ws in
  let md := relay_final d ws in
  let targets := map (relay_at d) ws in
  let inline := relay_inline d targets in
  let code := relay_code inline d targets in
  valid_unchecked_module src /\
  final_module CMReference src = Some (relay_inserted d ws) /\
  valid (relay_inserted d ws) = Some true /\
  final_module mode src = Some md /\
  valid md = Some true /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md) /\
  check_compilation certify_relay mode src = Some true /\
  safe_runs md (single_output code) /\
  certified_output certify_relay md (relay_program d targets) (relay_interface inline) code /\
  relay_simulation mode src d targets code.
Proof.
  intros Mode Fits src md targets inline code.
  destruct (relay_reference d ws) as [Reference Baseline].
  destruct (final_relay mode d ws Mode Fits) as (Final & Valid & Compile).
  pose proof (relay_output d ws Fits Valid) as Out.
  split; [apply relay_valid|]. split; [exact Reference|]. split; [exact Baseline|].
  split; [exact Final|]. split; [exact Valid|]. split; [exact Compile|].
  split; [exact (ordinary_relay_checked _ _ _ Mode Fits)|].
  split; [exact (validated_guards _ _ Valid (proj1 Out))|]. split; [exact Out|].
  intros w Layout.
  pose proof (optimization_preserves_relay mode d ws w Mode Fits Layout) as Same.
  split; [exact Same|].
  destruct (relay_decision d w Layout) as [path Path].
  exists path. split; [exact Path|]. split.
  - intros fuel Enough memory result.
    pose proof (decrement_trips _ (copy_input_range w)) as [Pos _].
    unfold src. rewrite (Same fuel ltac:(lia)). unfold interprets_loop. rewrite Final.
    exact (relay_observed d targets w path Fits Valid Layout Path fuel Enough memory result).
  - intros rt hs Poll Ready Linked.
    exact (relay_execution d targets w rt hs path
      (Amd64RelayPrepared.prepare_relay _ _ _ _ Valid (result_shape d ws Fits) Layout Ready Poll)
      Linked Path).
Qed.
