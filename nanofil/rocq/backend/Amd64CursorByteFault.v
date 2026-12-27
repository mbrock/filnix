(** The native checker proves that a store has permission.
    A machine can still fault if the caller has left any
    byte of the store unmapped. We show where execution
    stops and rule out a completed run for any amount of
    fuel.

    The result applies to every byte position and to
    both encodings of the word store. A valid [[capability]]
    does not supply the missing mapping. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditBlocked
  Amd64AuditCheck Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationByte Amd64LocationPermission
  Amd64LocationEntry Amd64CursorProgress Amd64CursorByteProgress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Detecting the first fault

    An arrival records successful steps before the
    current instruction. The detector follows those
    steps and reaches the very same machine. *)

Lemma arrival_blocked rt hs entry code s tick pc v :
  unique_labels code = true -> arrives rt hs entry code s tick pc v ->
  forall fuel n last, blocked_at fuel rt hs code tick pc v = Some (n,last) ->
  exists budget, first_blocked budget rt hs entry code s = Some (n,last).
Proof.
  intros Unique Seen. induction Seen as [pc Entry|n pc u name Prev IH LabelAt
    |n pc u op suffix args dst v next Prev IH Line Step Next]; intros fuel count last Blocked.
  - exists fuel. unfold first_blocked. now rewrite Unique, Entry.
  - apply (IH (S fuel)). cbn [blocked_at]. now rewrite LabelAt.
  - apply (IH (S fuel)). cbn [blocked_at]. now rewrite Line, Step, Next.
Qed.

Lemma progress_blocked a w rt hs entry code tick pc v addr n need :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  unique_labels code = true -> arrives rt hs entry code (initial w) tick pc v ->
  progress_at code pc = Some (Operand addr n need) ->
  all_mapped (Z.to_nat n) (mapped (initial w)) (effective_address addr v) = false ->
  exists fuel, first_blocked fuel rt hs entry code (initial w) = Some (tick,pc).
Proof.
  intros ABI Layout Poll Unique Seen At Map.
  destruct (progress_line _ _ _ At) as (name & suffix & args & op & Line & Dec & _ & Foot).
  destruct (ABI _ _ _ Layout Poll _ _ _ Seen) as [Safe Here].
  destruct (Here _ _ _ Line) as [(op' & stack & Dec' & _ & Effect & _) _].
  rewrite Dec in Dec'. injection Dec' as <-.
  destruct (Effect _ _ _ Foot) as (_ & _ & _ & _ & _ & Fault).
  rewrite <- (proj1 (keep_headers _ _ _ _ Safe)) in Map.
  apply (arrival_blocked _ _ _ _ _ _ _ _ Unique Seen 1).
  cbn [blocked_at]. now rewrite Line, (Fault Map).
Qed.

(** ## A missing byte of the word

    The successful guard brings us to the store whether
    or not the word is mapped. The checker recovers the
    address and the unchanged map from the caller. A
    single missing byte makes the whole store fault. *)

Theorem byte_first_fault n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = false ->
  exists fuel tick, first_blocked fuel rt hs byte_entry (byte_template (choose_store n) d)
    (initial w) = Some (tick,byte_store_pc (choose_store n)).
Proof.
  intros Range Layout Poll Ready Pass Map.
  destruct (byte_store_reached n _ _ _ hs Range Layout Poll Ready Pass) as (tick & v & Seen).
  destruct (byte_store_inputs _ _ _ _ _ _ _ Range Layout Poll Seen) as (Address & _).
  pose proof (proj1 (byte_suffix_progress (choose_store n) d Range)) as Unique.
  pose proof (byte_store_progress _ _ (store_fits n) Range) as Store.
  assert (Missing : all_mapped (Z.to_nat 8) (mapped (initial w))
    (effective_address (mkAddress RAX 0) v) = false).
  { rewrite base_operand, Address. exact Map. }
  destruct (progress_blocked _ _ _ _ _ _ _ _ _ _ _ _ (byte_abi n d Range)
    Layout Poll Unique Seen Store Missing) as [fuel Fault].
  now exists fuel,tick.
Qed.

Theorem byte_native_unmapped n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = false ->
  (exists tick, blocked_instruction rt hs byte_entry (byte_template (choose_store n) d)
    (initial w) tick (byte_store_pc (choose_store n))) /\
  forall fuel,
    run_loop fuel rt hs byte_entry (byte_template (choose_store n) d) (initial w) = None.
Proof.
  intros Range Layout Poll Ready Pass Map.
  destruct (byte_first_fault n _ _ _ hs Range Layout Poll Ready Pass Map)
    as (fuel & tick & Fault).
  destruct (first_blocked_sound _ _ _ _ _ _ _ _ Fault) as [Blocked NoneLeft].
  split; [now exists tick|exact NoneLeft].
Qed.

(** Provided the guard accepts the store, the native
    machine returns exactly when the caller maps
    every byte of that word. *)
Corollary byte_native_returns_iff n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  ((exists fuel target t trace,
     run_loop fuel rt hs byte_entry (byte_template (choose_store n) d) (initial w) =
       Some (Returned target,t,trace)) <->
   accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true).
Proof.
  intros Range Layout Poll Ready Pass. split.
  - intros (fuel & target & t & trace & Run).
    destruct (accessible S64 _ _) eqn:Map; [reflexivity|].
    rewrite (proj2 (byte_native_unmapped n _ _ _ hs Range Layout Poll Ready Pass Map)) in Run.
    discriminate.
  - intro Map.
    destruct (byte_native_returns n _ _ _ hs Range Layout Poll Ready Pass Map)
      as (fuel & target & t & trace & Run & _).
    now exists fuel,target,t,trace.
Qed.
