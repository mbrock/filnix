(** The function reads eight letters at the start of
    the buffer and writes them one byte to the right.
    Running the loop twice turns ABCDEFGH. into
    AAABCDEFG. If the poll helper writes X at the
    start between the trips, the result is XXABCDEFG. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Procedure
  Amd64AuditWorld Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64EmitAttempts Amd64BufferModule
  Amd64WordMoves Amd64BufferCaller Amd64MoveRegisters Amd64MovesFault
  Amd64CopyLoop Amd64CopyEvidence Amd64CopyCode Amd64CopyCertificate
  Amd64CursorLoopVisits Amd64CopyCaller Amd64CopyPositions Amd64CopyStart
  Amd64CopyDenied Amd64CopyFault Amd64CopyPoll Amd64CopyTrips.
From Backend Require Import Abi Regs Layout Amd64ProcedureLoop Amd64AuditBlocked
  Amd64AuditExamples Amd64AuditABIRun Amd64AuditSafety Amd64AuditInterface
  Amd64CopyGraph Amd64BufferExample Amd64CopyLowering Amd64CopySample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition shift_body := moves 0 1 [].
Definition shift_code := copy_listing 9 shift_body.
Definition shift_module := loop_module 9 0 1 [].

Definition first_nine (data : Z -> Z) :=
  map (fun i => data (8192 + Z.of_nat i)) (seq 0 9).

Definition shift_run code edit p slow hole :=
  run_loop 128 (letter_runtime edit) sample_flags copy_entry code (initial (letters 2 p slow hole)).

Definition shift_result code edit p slow hole :=
  match shift_run code edit p slow hole with
  | Some (why,t,tr) =>
      Some (why,first_nine (bytes t),payload_trace code (initial (letters 2 p slow hole)) tr)
  | None => None
  end.

Definition shift_once := [65;65;66;67;68;69;70;71;72].
Definition shift_twice := [65;65;65;66;67;68;69;70;71].
Definition shift_changed := [88;88;65;66;67;68;69;70;71].
Definition shift_pair := [Access 8192 8 Read; Access 8193 8 Write].

Lemma shift_valid : valid shift_module = Some true.
Proof. vm_compute. reflexivity. Qed.

Example shift_emitted :
  certified_output certify_copy_loop shift_module (copy_loop 9 0 1 [])
    copy_interface shift_code /\ copy_corresponds 9 0 1 [] shift_code.
Proof. apply copy_lowering; [exact shift_valid|lia]. Qed.

Example shift_ir :
  first_nine (m_bytes (copy_after (letters 2 8192 true 0) shift_body)) = shift_twice.
Proof. vm_compute. reflexivity. Qed.

Example shift_fast :
  shift_result shift_code false 8192 false 0 =
  Some (Returned 16384,shift_twice,shift_pair ++ shift_pair).
Proof. vm_compute. reflexivity. Qed.

Example shift_slow :
  shift_result shift_code false 8192 true 0 =
  Some (Returned 16384,shift_twice,shift_pair ++ shift_pair).
Proof. vm_compute. reflexivity. Qed.

Example shift_slow_changed :
  shift_result shift_code true 8192 true 0 =
  Some (Returned 16384,shift_changed,shift_pair ++ shift_pair).
Proof. vm_compute. reflexivity. Qed.

Example shift_denied :
  shift_result shift_code false 8200 true 0 =
  Some (AccessFailure,first_nine (letter_bytes true),[]).
Proof. vm_compute. reflexivity. Qed.

Example shift_hole :
  shift_run shift_code false 8192 false 8200 = None /\
  first_blocked 128 (letter_runtime false) sample_flags copy_entry shift_code
    (initial (letters 2 8192 false 8200)) = Some (33%nat,40%nat).
Proof. vm_compute. now split. Qed.

(** ## A safe early exit

    We change one immediate in the listing. The
    altered loop subtracts two, so the call ends
    after one trip. Its original safety certificate
    still checks. The missing second trip contradicts
    the behavior theorem. *)

Definition shift_edit := at_line shift_code 41 (ins "lea" "q" [mem (-2) "r12";reg "r10"]).

Example shift_early :
  shift_result shift_edit false 8192 false 0 =
  Some (Returned 16384,shift_once,shift_pair).
Proof. vm_compute. reflexivity. Qed.

Example shift_edit_safe :
  safe_entry (module_symbols shift_module) (copy_loop 9 0 1 []) copy_interface shift_edit.
Proof.
  apply entry_permissions.
  - apply copy_contract; [exact shift_valid|lia].
  - apply (abi_table_sound _ _ _ (context copy_interface)
      (copy_table 9 (copy_cells 9 shift_body))).
    vm_compute. reflexivity.
Qed.

Lemma finished_copy ms code w rt hs memory fuel why t tr :
  copy_effect ms code w rt hs memory ->
  copy_resumes w rt ->
  run_loop fuel rt hs copy_entry code (initial w) = Some (why,t,tr) ->
  payload_trace code (initial w) tr = copy_events w ms (copy_trips w).
Proof.
  intros [[Mapped Returns]|(prefix & m & Missing & v & trace & (tick & Fault) & _)] Resume Run.
  - destruct (Returns (fun _ => Resume)) as (target & u & xs & Full & _ & _ & _ & Expected & _).
    destruct Full as (_ & Unique & _).
    destruct (Unique _ _ _ _ Run) as (_ & <- & <-). exact Expected.
  - destruct Fault as (_ & _ & Blocked & _). rewrite (Blocked fuel) in Run. discriminate.
Qed.

Lemma shift_order code memory why data events :
  copy_effect shift_body code (letters 2 8192 false 0) (letter_runtime false) sample_flags memory ->
  shift_result code false 8192 false 0 = Some (why,data,events) ->
  events = shift_pair ++ shift_pair.
Proof.
  intro Effect. unfold shift_result.
  destruct (shift_run code false 8192 false 0) as [[[exit t] tr]|] eqn:Run; [|discriminate].
  intro Result. injection Result as _ _ <-. unfold shift_run in Run.
  exact (finished_copy _ _ _ _ _ _ _ _ _ _ Effect (letters_resume _ _) Run).
Qed.

Theorem safe_early_exit :
  safe_entry (module_symbols shift_module) (copy_loop 9 0 1 []) copy_interface shift_edit /\
  ~ copy_corresponds 9 0 1 [] shift_edit.
Proof.
  split; [exact shift_edit_safe|]. intro Match.
  set (w := letters 2 8192 false 0).
  pose proof (letter_layout 2 8192 false 0) as Layout.
  destruct (Match _ _ sample_flags Layout (letters_poll _ _ _ _ false))
    as (memory & result & Runs & Behavior).
  set (fuel := trips_left (copy_input w) + 2).
  pose proof (proj2 (Runs fuel (Z.le_refl _) memory result) (conj eq_refl eq_refl)) as Run.
  apply (copy_observed 9 0 1 [] w fuel _ _ shift_valid Layout (Z.le_refl _)) in Run.
  change (memory = copy_after w shift_body /\ result = RetVoid) in Run.
  destruct Run as [-> ->]. specialize (Behavior (letter_ready 2 8192 false 0) (letters_linked false)).
  pose proof (shift_order _ _ _ _ _ (proj2 (proj2 Behavior)) shift_early) as Missing.
  discriminate.
Qed.
