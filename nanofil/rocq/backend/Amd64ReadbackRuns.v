(** We run the original, reallocated and changed
    instructions on the same input. A caller passes
    the last word of a sixteen-byte object. The
    fourth byte of the word we store is 18.

    An added load can leave that result unchanged.
    We compare the addresses in the trace as well
    as the returned byte. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64ProcedureExamples Amd64AuditWorld
  Amd64Step Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt Amd64AuditDecode Amd64AuditAccess
  Amd64AuditPermit Amd64AuditEffect Amd64AuditCheck Amd64AuditRun Amd64AuditBlocked
  Amd64AuditExamples Amd64AuditCount Amd64ByteFamily Amd64ByteSource
  Amd64ReadbackTrace Amd64ReadbackExamples Amd64ReadbackAlternate Amd64ByteAgreement.
Import ListNotations.
Local Open Scope string_scope.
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

(** ## When a stray load succeeds

    We change one instruction to fetch a byte nine
    places before the pointer. The load lands in the
    header just before the start of the object. The
    machine can read it and return the right answer. *)

Definition discarded_header :=
  at_line example_code 29 (ins "movzb" "l" [mem (-9) "r10";reg "r11d"]).

Example observed_header :
  observe_byte discarded_header =
    Some (16384,18,example_word,[Access 8200 8 Write;Access 8191 1 Read;Access 8203 1 Read]) /\
  byte_verdict discarded_header example_word 3 = (false,false).
Proof. vm_compute. now split. Qed.

Definition header_history :=
  observe_at 64 no_helpers (fun _ _ _ => false) discarded_header
    0 5 (initial last_word_caller).

Definition before_discard := at_event (initial last_word_caller) header_history 22.

Lemma header_reached :
  arrives no_helpers (fun _ _ _ => false) byte_entry discarded_header
    (initial last_word_caller) 22 29 before_discard.
Proof.
  assert (Path : loop_trace no_helpers (fun _ _ _ => false) byte_entry discarded_header
    (initial last_word_caller) header_history).
  { exists 5%nat. split; [vm_compute; reflexivity|apply observe_at_path]. }
  assert (Event : option_map fst (nth_error header_history 22) = Some 29).
  { vm_compute. reflexivity. }
  destruct (nth_error header_history 22) as [[i u]|] eqn:Here; [|discriminate].
  injection Event as ->. exact (visit_arrives _ _ _ _ _ _ 22 29 u Path Here).
Qed.

Theorem header_is_unsafe :
  ~ procedure_safe byte_bounds discarded_header byte_entry.
Proof.
  intro Safe.
  assert (Poll : poll_contract byte_bounds last_word_caller no_helpers).
  { intros s u Base Call. discriminate. }
  destruct (Safe _ _ _ last_word_placed Poll _ _ _ header_reached) as [_ Attempts].
  destruct (Attempts "movzb" (Some "l") [mem (-9) "r10";reg "r11d"] eq_refl)
    as (op & stack & Decode & _ & Permission & _).
  change (Some (Ordinary (ILoadExt false S8 S32 (mkAddress R10 (-9)) R11)) = Some op) in Decode.
  injection Decode as <-.
  specialize (Permission (mkAddress R10 (-9)) 1 Read eq_refl).
  destruct Permission as (_ & _ & _ & _ & PayloadOk & _).
  destruct (PayloadOk eq_refl) as (r & obj & [<-|[]] & _ & Lower & _).
  change (8192 <= 8191) in Lower. lia.
Qed.

Example outside_blocked :
  first_blocked 64 no_helpers (fun _ _ _ => false) byte_entry (actual_byte 8)
    (initial last_word_caller) = Some (24%nat,31%nat).
Proof. vm_compute. reflexivity. Qed.

(** No increase in the execution budget can help a
    load at offset eight. The machine reaches the
    load itself and cannot take that step. *)

Theorem outside_stuck :
  let rt := no_helpers in
  let hs := fun (_ _ : nat) (_ : flag) => false in
  let s := initial last_word_caller in
  blocked_instruction rt hs byte_entry (actual_byte 8) s 24 31 /\
  forall fuel, run_loop fuel rt hs byte_entry (actual_byte 8) s = None.
Proof. exact (first_blocked_sound _ _ _ _ _ _ _ _ outside_blocked). Qed.
