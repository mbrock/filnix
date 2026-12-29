(** We run a loop that copies ABCDEFGH one
    byte to the right and then restores the
    first eight bytes. The last H remains at
    the end. Changing the first store to write
    the loop count leaves a zero in its place.
    Both programs use the same addresses. *)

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
From Backend Require Import Amd64AuditABIRun Amd64AuditBlocked Amd64AuditExamples
  Amd64AuditDecode Amd64AuditSafety Amd64ProcedureLoop Amd64Overlay Amd64PatchCode
  Amd64EmitReuse Amd64RelayBody Amd64RelayStores Amd64RelayTests Amd64RelayPreservation
  Amd64BufferExample Amd64NativeLoopHeapExamples Amd64Poll Amd64AuditCount Amd64EmitResume
  Amd64CountedNative Amd64CopySample Amd64CopyExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_names name :=
  if String.eqb name (relay_descriptor Read) then Some 12416
  else if String.eqb name (relay_descriptor Write) then Some 12480
  else letter_names name.

Definition relay_runtime :=
  mkLinkage relay_names (fun name v => if String.eqb name poll_helper then Some v else None) no_stops.

Lemma letters_caller count p slow :
  relay_caller (letters count p slow 0) relay_runtime.
Proof.
  constructor.
  - apply letter_stack. lia.
  - apply letter_stack_mapped. lia.
  - intros x (b & r & Found & Bounds).
    destruct (example_region _ _ Found) as [-> ->]. change (8192 <= x < 8208) in Bounds.
    change (letter_mapped 0 x = true). unfold letter_mapped, sample_range.
    rewrite (proj2 (Z.leb_le _ _) (proj1 Bounds)), (proj2 (Z.ltb_lt _ _) (proj2 Bounds)).
    cbn [andb]. now rewrite (proj2 (Z.eqb_neq x 0) ltac:(lia)).
  - now exists 12288.
  - intros []; [now exists 12416|now exists 12480].
  - apply identity_contract. intros v t Call. now injection Call.
  - intros _. exists 12352. split; [reflexivity|]. intros v _ _ _. eexists. reflexivity.
  - split; [apply letter_image|].
    intros _ v t _ Call. injection Call as <-. now intros x Cell.
Qed.


Definition letters_code := relay_code false 1 [Base].
Definition letters_edit := at_line letters_code 48 (data_line Write HR12).
Definition letters_module := relay_module 1 [Base].

Definition letters_run code count p slow hole :=
  run_loop 192 relay_runtime sample_flags copy_entry code (initial (letters count p slow hole)).

Definition letters_result code count p slow hole :=
  match letters_run code count p slow hole with
  | Some (why,t,tr) =>
      Some (why,first_nine (bytes t),payload_trace code (initial (letters count p slow hole)) tr)
  | None => None
  end.

Definition letters_events := [Access 8192 8 Read; Access 8193 8 Write; Access 8192 8 Write].
Definition letters_two_hs := [65;66;67;68;69;70;71;72;72].
Definition letters_zero := [65;66;67;68;69;70;71;72;0].

Example letters_one :
  letters_result letters_code 1 8192 false 0 = Some (Returned 16384,letters_two_hs,letters_events).
Proof. vm_compute. reflexivity. Qed.

Example letters_again :
  letters_result letters_code 2 8192 true 0 =
    Some (Returned 16384,letters_two_hs,letters_events ++ letters_events).
Proof. vm_compute. reflexivity. Qed.

Example letters_read_denied :
  letters_result letters_code 1 8201 false 0 = Some (AccessFailure,first_nine (letter_bytes false),[]).
Proof. vm_compute. reflexivity. Qed.

Example letters_write_denied :
  letters_result letters_code 1 8200 false 0 =
    Some (AccessFailure,first_nine (letter_bytes false),[Access 8200 8 Read]).
Proof. vm_compute. reflexivity. Qed.

Example letters_edited :
  letters_result letters_edit 1 8192 false 0 = Some (Returned 16384,letters_zero,letters_events).
Proof. vm_compute. reflexivity. Qed.


Example letters_faults :
  let fault := fun hole =>
    first_blocked 128 relay_runtime sample_flags copy_entry letters_code
      (initial (letters 1 8192 false hole)) in
  fault 8192 = Some (30%nat,37%nat) /\ fault 8200 = Some (41%nat,48%nat).
Proof. vm_compute. now split. Qed.

(** ## The value matters

    We keep both store addresses, their order
    and the returned status. The original table
    still proves safety, but the new value of
    the ninth byte contradicts preservation. *)

Lemma letters_safe :
  safe_entry (module_symbols letters_module) (relay_program 1 [Base])
    (relay_interface false) letters_edit.
Proof.
  apply entry_permissions.
  - exact (relay_contract _ 1 [Base] (result_shape 1 [Base] ltac:(lia))).
  - apply (abi_table_sound _ _ _ (context (relay_interface false))
      (relay_table false 1 (Some Upper) (extra_rows 1 [Base]))).
    vm_compute. reflexivity.
Qed.


Definition letters_world := letters 1 8192 false 0.
Definition letters_final := relay_after 1 [Base] letters_world None.

Lemma ninth_byte : m_bytes letters_final 8200 = 72.
Proof. vm_compute. reflexivity. Qed.

Lemma letters_observe :
  interprets_loop CMReference (relay_source 1 [Base]) letters_world 3 letters_final RetVoid.
Proof.
  pose proof (relay_layout_ok _ _ (letters_caller 1 8192 false)) as Layout.
  pose proof (optimization_preserves_relay CMCombined 1 [Base] letters_world I ltac:(lia)
    Layout) as Same.
  rewrite (Same 3 ltac:(lia)).
  destruct (final_relay CMCombined 1 [Base] I ltac:(lia)) as (Final & Valid & _).
  unfold interprets_loop. rewrite Final.
  assert (Path : relay_input_path 1 letters_world None).
  { apply RelayGranted; vm_compute; reflexivity. }
  apply (proj2 (relay_observed 1 [Base] letters_world None ltac:(lia) Valid Layout Path 3
    (Z.le_refl _) letters_final RetVoid)).
  now split.
Qed.


Lemma letters_returned code target t tr :
  completes relay_runtime sample_flags copy_entry code (initial letters_world) (Returned target) t tr ->
  payload_image letters_world letters_final t ->
  letters_result code 1 8192 false 0 <> Some (Returned 16384,letters_zero,letters_events).
Proof.
  intros (_ & Only & _) Image. unfold letters_result.
  destruct (letters_run code 1 8192 false 0) as [[[why u] xs]|] eqn:Run; [|discriminate].
  destruct (Only 192%nat why u xs Run) as (_ & -> & _).
  assert (Cell : payload_cell letters_world 8200).
  { exists (global_id 8192),(mkRegion (global_id 8192) 8208 Heap Live). split; [reflexivity|]. cbn [r_end addr global_id]. lia. }
  pose proof (proj1 (Image 8200 Cell)) as Last. rewrite ninth_byte in Last.
  intro Result. injection Result. intros. congruence.
Qed.

Theorem safe_wrong_value :
  safe_entry (module_symbols letters_module) (relay_program 1 [Base])
    (relay_interface false) letters_edit /\
  ~ preserves_relay (relay_source 1 [Base]) 1 [Base] letters_edit.
Proof.
  split; [exact letters_safe|]. intro Match.
  destruct (Match letters_world relay_runtime sample_flags (letters_caller 1 8192 false))
    as (memory & result & Observe & Behavior).
  destruct (proj1 (Observe 3 (Z.le_refl _) letters_final RetVoid) letters_observe) as [<- <-].
  destruct Behavior as (target & t & tr & Run & Image & _).
  exact (letters_returned _ _ _ _ Run Image letters_edited).
Qed.
