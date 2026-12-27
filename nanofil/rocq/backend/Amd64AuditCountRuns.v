(** The counting loop gives us an execution in which all
    the hypotheses of the native safety proof hold. The
    final IR and the machine agree on every payload write
    for every initial counter and every choice of flags.

    We also run a count that calls the poll helper twice.
    In a third run a pointer targets the return address.
    The check stops that run at the access reporter. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics Runtime Run Chain.
From Backend Require Import Asm Checks Compile Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopAttempt
  Amd64ProcedureExamples Amd64ProcedureLoopExamples Amd64ProcedureLoopCount
  Amd64ProcedureLoopIR Amd64ProcedureLoopPoll Amd64NativeLoopHeapExamples
  Amd64Poll Amd64AuditWorld Amd64AuditCheck Amd64AuditRun Amd64AuditBytes
  Amd64AuditABI Amd64AuditABIRun Amd64AuditX87 Amd64AuditCount.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The guarantees for this run

    We record the result of the runner beside the evidence
    for the caller and helper. Each trace event preserves
    every byte outside the permitted writes. *)

Record count_execution s rt hs fuel why t trace : Prop := {
  execution_world : well_placed count_bounds (count_world s);
  execution_poll : poll_contract count_bounds (count_world s) rt;
  execution_room : (List.length (x87 s) + 1 <= 8)%nat;
  execution_fp_poll : x87_contract [poll_helper] rt;
  execution_result : run_loop fuel rt hs repeat_entry repeat_code s = Some (why,t,trace);
  execution_exit : abi_exit count_bounds (count_world s) why t;
  execution_x87 : x87 t = x87 s;
  execution_bytes : forall x, outside_writes count_bounds (count_world s) x ->
    Forall (fun event => bytes (snd event) x = bytes s x) trace
}.

Local Opaque repeat_code.

Lemma check_execution s rt hs fuel why t trace :
  well_placed count_bounds (count_world s) ->
  (List.length (x87 s) + 1 <= 8)%nat ->
  poll_identity rt ->
  run_loop fuel rt hs repeat_entry repeat_code s = Some (why,t,trace) ->
  count_execution s rt hs fuel why t trace.
Proof.
  intros Layout Space Identity Run.
  destruct audited_count as (_ & ABI & FP).
  pose proof (identity_contract count_bounds (count_world s) rt Identity) as Contract.
  constructor; [exact Layout|exact Contract|exact Space|exact (identity_x87 _ Identity)|exact Run| | |].
  - exact (abi_run_loop _ _ _ _ _ _ _ _ _ _ ABI Layout Contract Run).
  - exact (x87_run_loop _ _ _ _ _ _ _ _ _ _ _ FP Space (identity_x87 _ Identity) Run).
  - intros x Outside.
    exact (trace_preserves_byte _ _ _ _ _ _ _ _ (abi_safe _ _ _ ABI) Layout Contract Outside
      (identity_outside _ _ _ Identity) (finished_trace _ _ _ _ _ _ _ _ _ Run)).
Qed.

(** The concrete frame, thread link and heap object give
    three intervals. A byte outside them keeps its original
    value at every point of the trace. *)

Theorem count_untouched s rt hs fuel why t trace :
  count_execution s rt hs fuel why t trace ->
  get_reg S64 RSP s = 4104 -> get_reg S64 RDI s = 6144 -> get_reg S64 RCX s = 8192 ->
  forall x, (x < 4016 \/ 4104 <= x) -> (x < 6160 \/ 6168 <= x) ->
    (x < 8192 \/ 8208 <= x) ->
    Forall (fun event => bytes (snd event) x = bytes s x) trace.
Proof.
  intros Run Stack Thread Base x Frame Link Payload.
  apply (execution_bytes _ _ _ _ _ _ _ Run).
  apply (caller_byte_outside _ _ _ (execution_world _ _ _ _ _ _ _ Run)).
  unfold caller_byte, sp, thread, root_word. cbn [count_world initial count_bounds stack_depth].
  rewrite Stack,Thread. split; [exact Frame|]. split; [exact Link|].
  intros root obj [<-|[]] _ Region. rewrite Base in Region |- *.
  destruct (example_region _ _ Region) as [_ ->]. exact Payload.
Qed.

(** ## Every counter

    The earlier comparison identifies each IR store and the
    corresponding machine instruction. We apply the checker
    to that very execution, including the case where zero
    wraps around before the loop can finish. *)

Theorem audited_count_agreement hs n :
  repeat_ir n = inr (Finished (Ret (WInt 1))) /\
  exists visits last t trace,
    count_path (count_start n) (ir_steps (back_edges n)) visits last /\
    count_execution (repeat_machine n) count_linkage hs (19 + body_cost (back_edges n))
      (Returned 16384) t trace /\
    get_reg S64 RDX t = 1 /\
    read_at S64 (bytes t) 8192 = load_bytes (c_mem last) 8192 8 /\
    map ir_observation visits = map native_observation (writes_from (repeat_machine n) trace) /\
    (forall i, (i <= back_edges n)%nat -> matching_visit n visits trace i).
Proof.
  destruct (repeat_agreement hs n) as
    (IR & visits & last & t & trace & Path & _ & Run & _ & Result & _ & Word & _ & _ & Match & _ & Each).
  split; [exact IR|]. exists visits,last,t,trace.
  split; [exact Path|]. split.
  - apply check_execution; [apply count_placed| |exact clear_identity|exact Run].
    change (1 <= 8)%nat. lia.
  - exact (conj Result (conj Word (conj Match Each))).
Qed.

(** ## A returning poll

    A set request bit sends each back edge through the call
    on line 46. The three stores write three, two and one.
    We observe both calls and the actual return target. *)

Definition clear_flags : nat -> nat -> havoc := fun _ _ _ => false.

Local Definition poll_run :=
  run_loop 150 returning_poll clear_flags repeat_entry repeat_code (requested 3).

Definition count_poll_visits trace :=
  map fst (Amd64ProcedureLoopExamples.at_line 46 trace).

Example actual_poll_instruction :
  nth_error repeat_code 46 = Some (Ins "call" None [OPlt (LSym poll_helper)]).
Proof. vm_compute. reflexivity. Qed.

Example actual_poll_calls :
  match poll_run with
  | Some (why,t,trace) =>
      why = Returned 16384 /\
      count_poll_visits trace = [46;46] /\
      writes_from (requested 3) trace = [put_count 3;put_count 2;put_count 1] /\
      read_at S64 (bytes t) 8192 = 1
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Theorem audited_poll_calls :
  exists t trace,
    count_execution (requested 3) returning_poll clear_flags 150 (Returned 16384) t trace /\
    count_poll_visits trace = [46;46] /\
    writes_from (requested 3) trace = [put_count 3;put_count 2;put_count 1] /\
    read_at S64 (bytes t) 8192 = 1.
Proof.
  pose proof actual_poll_calls as Calls.
  destruct poll_run as [[[why t] trace]|] eqn:Run; [|contradiction].
  destruct Calls as [-> Observed]. exists t,trace. split; [|exact Observed].
  apply check_execution; [apply count_requested_placed| |exact returning_identity|exact Run].
  change (1 <= 8)%nat. lia.
Qed.

(** ## A pointer into the return address

    We replace only the address word with the address of
    the caller's return slot. The pointer still carries the
    lower bound of the heap object. The first check sends
    the original pair to the reporter before any store
    through the pointer. *)

Definition aimed_at_return := supply_address (repeat_machine 1) 4104.

Local Definition trap_run :=
  run_loop 100 count_linkage clear_flags repeat_entry repeat_code aimed_at_return.

Example actual_access_failure :
  match trap_run with
  | Some (why,t,trace) =>
      why = AccessFailure /\
      get_reg S64 RDI t = 4104 /\ get_reg S64 RSI t = 8192 /\
      writes_from aimed_at_return trace = [] /\
      read_at S64 (bytes t) 4104 = 16384 /\
      read_at S64 (bytes t) 8192 = 37
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Theorem audited_access_failure :
  exists t trace,
    count_execution aimed_at_return count_linkage clear_flags 100 AccessFailure t trace /\
    get_reg S64 RDI t = 4104 /\ get_reg S64 RSI t = 8192 /\
    writes_from aimed_at_return trace = [] /\
    read_at S64 (bytes t) 4104 = 16384 /\
    read_at S64 (bytes t) 8192 = 37.
Proof.
  pose proof actual_access_failure as Failure.
  destruct trap_run as [[[why t] trace]|] eqn:Run; [|contradiction].
  destruct Failure as [-> Observed]. exists t,trace. split; [|exact Observed].
  apply check_execution; [apply count_address_placed| |exact clear_identity|exact Run].
  change (1 <= 8)%nat. lia.
Qed.

(** The store would require an address between 8192 and
    8200. For every count and every flag schedule, the
    machine never reaches that instruction with the return
    address supplied as the pointer. *)

Theorem no_return_slot_attempt hs n k v :
  ~ arrives count_linkage hs repeat_entry repeat_code
    (supply_address (repeat_machine n) 4104) k 37 v.
Proof.
  intro Seen.
  pose proof (count_store_range _ _ _ _ _ (count_input_clear 4104 n) Seen) as Bounds.
  change (8192 <= 4104 <= 8200) in Bounds. lia.
Qed.
