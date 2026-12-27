(** We run the original, reallocated and changed
    instructions on the same input. A caller passes
    the last word of a sixteen-byte object. The
    fourth byte of the word we store is 18.

    An added load can leave that result unchanged.
    We compare the addresses in the trace as well
    as the returned byte. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64ProcedureExamples Amd64AuditWorld
  Amd64AuditCheck Amd64AuditCount Amd64ByteFamily Amd64ByteSource
  Amd64ReadbackTrace Amd64ReadbackExamples Amd64ReadbackAlternate Amd64ByteAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input

    The caller stores its return address at 4104.
    The frame and the thread record stay below the
    object header. The lower word in RCX names the
    start of the object at 8192. *)

Definition last_word_caller := count_world (read_back_machine 8200 2048).

Local Lemma smaller_frame w :
  well_placed count_bounds w -> well_placed byte_bounds w.
Proof.
  intros [Depth Top Thread Apart Frame Fields Separate Small Headers Roots].
  change (stack_depth count_bounds) with 88 in *.
  constructor; try assumption.
  - change (stack_depth byte_bounds) with 72. lia.
  - change (stack_depth byte_bounds) with 72. lia.
  - intros b r Here. specialize (Frame _ _ Here). change (stack_depth byte_bounds) with 72. lia.
Qed.

Lemma last_word_placed : well_placed byte_bounds last_word_caller.
Proof. apply smaller_frame, count_layout; reflexivity. Qed.

Definition execute_byte code :=
  run_loop 64 no_helpers (fun _ _ _ => false) byte_entry code (initial last_word_caller).

Definition observe_byte code :=
  match execute_byte code with
  | Some (Returned target,t,trace) =>
      Some (target,get_reg S32 RDX t,read_at S64 (bytes t) 8200,
            payload_trace code (initial last_word_caller) trace)
  | _ => None
  end.

Definition alternate_example := reallocated_code (choose_store example_word) 3.

Example observed_pair :
  let expected := Some (16384,18,example_word,[Access 8200 8 Write;Access 8203 1 Read]) in
  observe_byte example_code = expected /\ observe_byte alternate_example = expected.
Proof. vm_compute. now split. Qed.


(** ## Two ways to get a different history

    Offset seven selects a zero byte at the very
    end of the object. Repeating the original load
    returns 18 again, but the trace contains both
    reads. *)

Example observed_last_byte :
  observe_byte (actual_byte 7) =
    Some (16384,0,example_word,[Access 8200 8 Write;Access 8207 1 Read]).
Proof. vm_compute. reflexivity. Qed.

Example observed_extra_load :
  observe_byte discarded_byte =
    Some (16384,18,example_word,[Access 8200 8 Write;Access 8203 1 Read;Access 8203 1 Read]).
Proof. vm_compute. reflexivity. Qed.

(** The address one byte before the stored word
    happens to be mapped in this run. The same
    displacement would leave an object that began
    at the supplied address. *)
Example observed_before_word :
  observe_byte (actual_byte (-1)) =
    Some (16384,0,example_word,[Access 8200 8 Write;Access 8199 1 Read]).
Proof. vm_compute. reflexivity. Qed.

Example observed_past_end :
  execute_byte (actual_byte 8) = None.
Proof. vm_compute. reflexivity. Qed.

(** ## A returning instance of the agreement theorem

    We recover the two runs from their observations.
    Each one supplies an actual machine and trace to
    the theorem relating the result to the IR. *)

Lemma observation_run code target result word events :
  observe_byte code = Some (target,result,word,events) ->
  exists t trace, execute_byte code = Some (Returned target,t,trace).
Proof.
  unfold observe_byte. destruct (execute_byte code) as [[[why t] trace]|]; [|discriminate].
  destruct why; try discriminate. intro Eq. injection Eq as -> _ _ _. now exists t,trace.
Qed.

Definition witnessed code :=
  exists t tr, execute_byte code = Some (Returned 16384,t,tr) /\
    byte_agreement example_word 3 code last_word_caller 16384 t tr.

Lemma observed_run code :
  observe_byte code = Some (16384,18,example_word,[Access 8200 8 Write;Access 8203 1 Read]) ->
  (forall t trace, execute_byte code = Some (Returned 16384,t,trace) ->
    byte_agreement example_word 3 code last_word_caller 16384 t trace) ->
  witnessed code.
Proof.
  intros Observation Agreement.
  destruct (observation_run _ _ _ _ _ Observation) as (t & tr & Run).
  exists t,tr. exact (conj Run (Agreement _ _ Run)).
Qed.

Example observed_agreement :
  witnessed example_code /\ witnessed alternate_example.
Proof.
  assert (Range : 0 <= 3 < 8) by lia.
  assert (Poll : poll_contract byte_bounds last_word_caller no_helpers).
  { intros s u Base Call. discriminate. }
  split.
  - apply (observed_run _ (proj1 observed_pair)).
    unfold execute_byte, example_code. intros t tr.
    exact (compiled_byte_return example_word 3 last_word_caller no_helpers
      (fun _ _ _ => false) 64 16384 t tr Range last_word_placed Poll).
  - apply (observed_run _ (proj2 observed_pair)).
    unfold execute_byte, alternate_example. intros t tr.
    exact (alternate_return example_word 3 last_word_caller no_helpers
      (fun _ _ _ => false) 64 16384 t tr Range last_word_placed Poll).
Qed.
