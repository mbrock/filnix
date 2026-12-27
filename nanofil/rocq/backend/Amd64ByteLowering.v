(** We prove a compiler theorem for a family of functions.
    The input is an uninstrumented IR function that stores
    an arbitrary integer through its pointer argument and
    reads one byte back in the next block. The ordinary
    compiler removes the second check.

    We start the native machine at the emitted entry label.
    Safety covers every attempted instruction. To prove
    progress we also give the machine a usable stack and
    thread record. The result distinguishes a successful
    return, a rejected pointer and a missing page. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics Validate.
From Backend Require Import Asm Plan Layout Regs Checks Compile Amd64Word
  Amd64Machine Amd64Step Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64Compiled Amd64AuditWorld Amd64AuditCheck
  Amd64AuditSafety Amd64ReadbackTrace Amd64ByteFamily Amd64ByteCertificate
  Amd64ByteSource Amd64ByteIR Amd64ByteIRCaller Amd64ByteIRSource
  Amd64ByteAgreement Amd64ByteAttempt Amd64ByteDenial Amd64ByteFault
  Amd64LocationByte Amd64LocationPermission Amd64LocationDecision Amd64LocationEntry
  Amd64LocationReporter Amd64CursorByteProgress Amd64CursorByteFault.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The observable outcomes

    Fuel bounds the number of visited assembly lines.
    Once the runner finishes, every larger budget gives
    exactly the same outcome, state and trace. *)

Definition finishes rt hs code w why t trace :=
  exists bound, forall fuel, (bound <= fuel)%nat ->
    run_loop fuel rt hs byte_entry code (initial w) = Some (why,t,trace).

Lemma enough_fuel rt hs code w why t trace bound :
  run_loop bound rt hs byte_entry code (initial w) = Some (why,t,trace) ->
  finishes rt hs code w why t trace.
Proof.
  intro Run. exists bound. intros fuel More. unfold run_loop in *.
  destruct (unique_labels code); [|discriminate].
  destruct (label_pc code byte_entry); [|discriminate].
  exact (run_at_more _ _ _ _ _ _ _ _ _ _ _ More Run).
Qed.

Definition granted_run n d code w rt hs :=
  if accessible S64 (byte_base w) (initial w) then
    exists target t trace,
      finishes rt hs code w (Returned target) t trace /\
      byte_agreement n d code w target t trace
  else faulting_store code w rt hs (byte_store_pc (choose_store n)).

Definition rejected_run n code w rt hs :=
  no_object_attempt code w rt hs /\
  (exists tick v, arrives rt hs byte_entry code (initial w) tick
     (byte_failure_pc (choose_store n)) v) /\
  forall origin descriptor,
    symbol_address rt byte_origin = Some origin ->
    symbol_address rt byte_descriptor = Some descriptor ->
    exists t trace,
      finishes rt hs code w AccessFailure t trace /\
      byte_report_arguments w descriptor t /\
      same_payload w t /\ payload_trace code (initial w) trace = [].

Definition byte_behavior n d code w rt hs m' result :=
  match result with
  | Ret (WInt x) =>
      x = byte_value n d /\ m' = byte_after n w /\ granted_run n d code w rt hs
  | Trap _ => m' = objects w /\ rejected_run n code w rt hs
  | _ => False
  end.

(** ## From IR execution to machine behavior

    The IR decides whether the first write is permitted.
    We use the native guard proof to follow that decision
    in the actual file. A successful authorization leaves
    a separate question about whether the pages are present. *)

Theorem byte_execution n d w rt hs m' result :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w ->
  byte_source_run (byte_source n d) (objects w) (byte_argument w) m' result ->
  byte_behavior n d (byte_code n d) w rt hs m' result.
Proof.
  intros Range Layout Poll Ready IR.
  apply (byte_source_result _ _ _ _ _ Range Layout) in IR. unfold caller_result in IR.
  destruct (caller_decision _ Layout) as [Pass|[why Denied]].
  - rewrite Pass in IR. destruct IR as [-> ->]. cbn [byte_behavior].
    split; [reflexivity|]. split; [reflexivity|]. unfold granted_run.
    destruct (accessible S64 (byte_base w) (initial w)) eqn:Map.
    + destruct (byte_native_returns n d w rt hs Range Layout Poll Ready Pass Map)
        as (fuel & target & t & trace & Run & _).
      exists target,t,trace.
      split; [eapply enough_fuel; exact Run|].
      exact (compiled_byte_return n d _ _ _ _ _ _ _ Range Layout Poll Run).
    + exact (byte_mapping_fault n d _ _ _ Range Layout Poll Ready Pass Map).
  - rewrite Denied in IR. destruct IR as [-> ->]. split; [reflexivity|].
    split; [exact (denied_byte_attempts n d w rt hs why Range Layout Poll Denied)|].
    split; [exact (byte_failure_reached n d w rt hs why Range Layout Poll Ready Denied)|].
    intros origin descriptor Origin Descriptor.
    destruct (byte_access_failure n d w rt hs why origin descriptor
      Range Layout Poll Ready Denied Origin Descriptor) as (fuel & t & before & Run & Report & _).
    eexists t,_. split; [eapply enough_fuel; exact Run|].
    split; [exact Report|]. exact (denied_exit n d _ _ _ _ _ _ _ _ Range Layout Poll Denied Run).
Qed.

(** ## The compiler theorem

    The IR result is unique for each caller. Safety and
    the order of attempted accesses apply even when the
    stack or thread record is unavailable. With an initialized
    entry frame we also get the behavior described above.
    The failure reporter needs its two symbols resolved. *)

Definition byte_correspondence n d code :=
  forall w rt hs, well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
    exact_attempts d code w rt hs /\
    exists m' result,
      byte_source_run (byte_source n d) (objects w) (byte_argument w) m' result /\
      (forall m'' other,
        byte_source_run (byte_source n d) (objects w) (byte_argument w) m'' other ->
        m'' = m' /\ other = result) /\
      (byte_ready w -> byte_behavior n d code w rt hs m' result).

Theorem byte_lowering n d :
  0 <= d < 8 ->
  exists ps code spec,
    compile_allocated_checks CMCombined (byte_source n d) = Pieces ps /\
    force_pieces ps = Some [[code]; []; [EmitModule.end_lines]] /\
    final_module CMCombined (byte_source n d) = Some (byte_ir n d) /\
    valid (byte_ir n d) = Some true /\
    byte_interface n d = Some spec /\
    safe_entry (byte_sy n d) (byte_function n d) spec code /\
    byte_correspondence n d code.
Proof.
  intro Range.
  destruct (byte_source_safe n d Range) as (ps & spec & Build & Emit & Final & Valid & Entry & Safe).
  exists ps,(byte_code n d),spec.
  split; [exact Build|]. split; [exact Emit|].
  split; [exact Final|]. split; [exact Valid|]. split; [exact Entry|]. split; [exact Safe|].
  intros w rt hs Layout Poll.
  split; [exact (compiled_byte_attempts _ _ _ _ _ Range Layout Poll)|].
  destruct (caller_terminates n d w Range Layout) as (m' & result & Run & _ & Unique).
  pose proof (proj2 (byte_source_run_iff _ _ _ _ _ _ Range) Run) as Source.
  exists m',result. split; [exact Source|]. split.
  - intros m'' other. rewrite (byte_source_run_iff _ _ _ _ _ _ Range). apply Unique.
  - intro Ready. exact (byte_execution _ _ _ _ _ _ _ Range Layout Poll Ready Source).
Qed.

(** A normal return is possible exactly when the IR
    returns that value and the stored word is mapped.
    The code can still report a bad pointer without
    mapping the memory it would have accessed. *)

Corollary byte_returns_iff n d w rt hs x :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w ->
  ((exists fuel target t trace,
      run_loop fuel rt hs byte_entry (byte_code n d) (initial w) =
        Some (Returned target,t,trace) /\ get_reg S32 RDX t = x) <->
    (exists m', byte_source_run (byte_source n d) (objects w) (byte_argument w) m'
      (Ret (WInt x))) /\ accessible S64 (byte_base w) (initial w) = true).
Proof.
  intros Range Layout Poll Ready. split.
  - intros (fuel & target & t & trace & Run & <-).
    pose proof (compiled_byte_return n d _ _ _ _ _ _ _ Range Layout Poll Run) as Match.
    pose proof (byte_ir_run _ _ _ _ _ _ _ Match) as IR.
    split; [eexists; exact IR|].
    apply (byte_source_result _ _ _ _ _ Range Layout) in IR. unfold caller_result in IR.
    destruct (caller_decision _ Layout) as [Pass|[why Denied]].
    + apply (proj1 (byte_native_returns_iff n d w rt hs Range Layout Poll Ready Pass)).
      now exists fuel,target,t,trace.
    + rewrite Denied in IR. destruct IR as [_ Bad]. discriminate.
  - intros [[m' IR] Map].
    destruct (byte_execution n d w rt hs _ _ Range Layout Poll Ready IR) as [-> [_ Granted]].
    unfold granted_run in Granted. rewrite Map in Granted.
    destruct Granted as (target & t & trace & [bound Done] & Match).
    exists bound,target,t,trace. split; [exact (Done _ (Nat.le_refl _))|].
    exact (byte_answer _ _ _ _ _ _ _ Match).
Qed.
