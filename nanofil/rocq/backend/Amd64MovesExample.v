(** We run a copy that overlaps its source. We then read
    across the boundary of the copy and write the result
    back. The final bytes depend on which operation each
    instruction performed and on their order. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Procedure
  Amd64AuditWorld Amd64AuditABI Amd64AuditCheck Amd64ReadbackTrace
  Amd64LocationEntry Amd64LocationReporter Amd64ByteDenial Amd64EmitAttempts
  Amd64PatchCode Amd64WordMoves Amd64MovesCode Amd64MovesCertificate
  Amd64MovesIR Amd64BufferCaller Amd64BufferReport Amd64BufferImage
  Amd64MoveWalk Amd64MovesRun Amd64MovesFault Amd64BufferModule.
From Backend Require Import Abi Regs Amd64ProcedureLoop Amd64AuditBlocked
  Amd64AuditExamples Amd64AuditABIRun Amd64AuditSafety Amd64AuditInterface
  Amd64EmitReuse Amd64BufferExample Amd64MovesLowering.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition slide_moves := moves 0 1 slide.
Definition slide_code := move_listing 16 slide_moves.
Definition slide_result := [7;9;10;11;12;13;14;15;10;11;12;13;14;15;7;9].

Definition sample_snapshot (data : Z -> Z) :=
  map (fun i => data (8192 + Z.of_nat i)) (seq 0 16).

Definition sample_run code p hole :=
  run_loop 64 sample_linkage sample_flags patch_entry code (initial (sample_world p hole)).

Definition sample_observation code p hole :=
  match sample_run code p hole with
  | Some (why,t,tr) =>
      Some (why,sample_snapshot (bytes t),payload_trace code (initial (sample_world p hole)) tr)
  | None => None
  end.

(** The three loads define y three times, so the validator rejects this
    input. We can still audit the listing that direct emission produces. *)
Lemma slide_bounds : move_bounds 16 0 1 slide.
Proof. apply move_bounds_of_fit, move_tests. reflexivity. Qed.

Example slide_emitted :
  certified_output certify_moves (move_module 16 0 1 slide)
    (move_function 16 0 1 slide) patch_interface slide_code /\
  moves_correspond 16 0 1 slide slide_code.
Proof.
  split.
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
    + apply entry_permissions; [vm_compute; reflexivity|].
      apply (abi_table_sound _ _ _ (context patch_interface) (move_table 16 slide_moves)).
      vm_compute. reflexivity.
    + exists (move_table 16 slide_moves). vm_compute. split; reflexivity.
  - intros w rt hs Layout Poll.
    destruct (moves_terminate _ _ _ _ _ slide_bounds Layout) as (memory & result & Run & Unique).
    exists memory,result. split; [exact Run|]. split; [exact Unique|].
    intro Ready. exact (moves_execution _ _ _ _ _ _ _ _ _ slide_bounds ltac:(lia) Layout Poll Ready Run).
Qed.

Example slide_ir :
  sample_snapshot (m_bytes (move_after (sample_world 8192 0) slide_moves)) = slide_result.
Proof. vm_compute. reflexivity. Qed.

Definition slide_events :=
  [Access 8192 8 Read; Access 8193 8 Write; Access 8200 8 Read;
   Access 8192 8 Write; Access 8194 8 Read; Access 8200 8 Write].

Example slide_return :
  sample_observation slide_code 8192 0 =
  Some (Returned 16384,slide_result,slide_events).
Proof. vm_compute. reflexivity. Qed.

Example slide_denial :
  sample_observation slide_code 8193 0 =
  Some (AccessFailure,sample_snapshot sample_bytes,[]).
Proof. vm_compute. reflexivity. Qed.

Example slide_hole :
  sample_run slide_code 8192 8204 = None /\
  first_blocked 64 sample_linkage sample_flags patch_entry slide_code
    (initial (sample_world 8192 8204)) = Some (26%nat,32%nat).
Proof. vm_compute. now split. Qed.


(** ## Changing a read into a write

    The caller granted write permission over the whole
    buffer. The original certificate still establishes
    safety for the edited assembly. We use this caller to
    disprove correspondence with the original IR. *)

Definition slide_edit := at_line slide_code 28 (data_line Write HR11).
Definition slide_wrong := [0;9;10;11;12;13;14;15;10;11;12;13;14;15;0;9].

Example edit_return :
  sample_observation slide_edit 8192 0 =
  Some (Returned 16384,slide_wrong,Access 8192 8 Write :: tl slide_events).
Proof. vm_compute. reflexivity. Qed.

Example edit_safe :
  safe_entry (module_symbols (move_module 16 0 1 slide))
    (move_function 16 0 1 slide) patch_interface slide_edit.
Proof.
  apply entry_permissions.
  - vm_compute. reflexivity.
  - apply (abi_table_sound _ _ _ (context patch_interface) (move_table 16 slide_moves)).
    vm_compute. reflexivity.
Qed.

Lemma completed_moves n ms code w rt hs memory fuel why t tr :
  move_effect n ms code w rt hs memory ->
  run_loop fuel rt hs patch_entry code (initial w) = Some (why,t,tr) ->
  payload_trace code (initial w) tr = map (move_event w) ms.
Proof.
  intros [[Mapped (target & u & xs & Full & _ & _ & Image & Expected & _)]
         |(prefix & m & Missing & v & trace & (tick & Fault) & _)] Run.
  - destruct Full as (_ & Unique & _).
    destruct (Unique _ _ _ _ Run) as (_ & <- & <-). exact Expected.
  - destruct Fault as (_ & _ & Blocked & _).
    rewrite (Blocked fuel) in Run. discriminate.
Qed.

Lemma observed_moves n ms code p hole memory why data events :
  move_effect n ms code (sample_world p hole) sample_linkage sample_flags memory ->
  sample_observation code p hole = Some (why,data,events) ->
  events = map (move_event (sample_world p hole)) ms.
Proof.
  intro Effect. unfold sample_observation.
  destruct (sample_run code p hole) as [[[exit t] tr]|] eqn:Run; [|discriminate].
  intro Result. injection Result as _ _ <-. unfold sample_run in Run.
  exact (completed_moves _ _ _ _ _ _ _ _ _ _ _ Effect Run).
Qed.

Lemma edit_mismatch :
  ~ move_effect 16 slide_moves slide_edit (sample_world 8192 0)
      sample_linkage sample_flags (move_after (sample_world 8192 0) slide_moves).
Proof.
  intro Effect.
  pose proof (observed_moves _ _ _ _ _ _ _ _ _ Effect edit_return) as Expected.
  discriminate.
Qed.

Theorem safe_without_correspondence :
  safe_entry (module_symbols (move_module 16 0 1 slide))
    (move_function 16 0 1 slide) patch_interface slide_edit /\
  ~ moves_correspond 16 0 1 slide slide_edit.
Proof.
  split; [exact edit_safe|]. intro Correspond.
  destruct (Correspond _ _ sample_flags (sample_layout 8192 0) (sample_poll 8192 0))
    as (memory & result & Run & _ & Match).
  apply (moves_observed _ _ _ _ _ _ _ slide_bounds (sample_layout 8192 0)) in Run.
  change (memory = move_after (sample_world 8192 0) slide_moves /\ result = RetVoid) in Run.
  destruct Run as [-> ->]. specialize (Match (sample_ready 8192 0)).
  exact (edit_mismatch (proj2 (proj2 Match) (sample_image 8192 0))).
Qed.
