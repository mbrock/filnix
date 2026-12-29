(** Each store in the loop has a corresponding check in
    the IR. We locate the store in the full native trace
    and recover the guard that ran on that same visit. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Run.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureAgreement Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor Amd64LoopGuard Amd64ProcedureLoopExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## From store number to instruction number

    The runner records every executed instruction, while the
    sequence of writes keeps just the memory operands through
    RAX. The number of earlier writes pinpoints the visit even
    when the same instruction appears many times. *)

Local Opaque repeat_code.

Definition payload_index pc :=
  match nth_error repeat_code pc with Some l => through_rax l | None => false end.

Lemma count_payload_pc pc :
  payload_index pc = true -> pc = 37%nat.
Proof.
  intro Used.
  assert (Listed : In pc (filter payload_index (seq 0 (List.length repeat_code)))).
  { apply (proj2 (filter_In payload_index pc _)). split; [apply (proj2 (in_seq _ _ _))|exact Used].
    unfold payload_index in Used.
    destruct (nth_error repeat_code pc) eqn:Here; [|discriminate].
    split; [lia|]. cbn [Nat.add]. apply nth_error_Some. now rewrite Here. }
  assert (Only : filter payload_index (seq 0 (List.length repeat_code)) = [37%nat])
    by (vm_compute; reflexivity).
  rewrite Only in Listed. destruct Listed as [->|[]]. reflexivity.
Qed.

Local Lemma count_store_line : nth_error repeat_code 37 = Some count_store.
Proof. vm_compute. reflexivity. Qed.

Local Lemma writes_cons s pc t rest :
  writes_from s ((pc,t)::rest) =
    if payload_index (Z.to_nat pc) then payload count_store s t :: writes_from t rest
    else writes_from t rest.
Proof.
  cbn [writes_from]. destruct (payload_index (Z.to_nat pc)) eqn:Used.
  - rewrite (count_payload_pc _ Used), count_store_line. reflexivity.
  - unfold payload_index in Used.
    destruct (nth_error repeat_code (Z.to_nat pc)); [now rewrite Used|reflexivity].
Qed.

Definition write_rank s trace tick := List.length (writes_from s (firstn tick trace)).

Lemma store_index s trace i event :
  nth_error (writes_from s trace) i = Some event ->
  exists tick out, nth_error trace tick = Some (37,out) /\
    write_rank s trace tick = i /\
    payload count_store (at_event s trace tick) out = event.
Proof.
  revert s i. induction trace as [|[pc t] rest IH]; intros s i; [destruct i; discriminate|].
  rewrite writes_cons. destruct (payload_index (Z.to_nat pc)) eqn:Used.
  - destruct i as [|i].
    + intro Now. injection Now as <-. apply count_payload_pc in Used.
      assert (Pc : pc = 37) by lia. subst pc. exists O,t. repeat split.
    + intro Tail. destruct (IH t i Tail) as (k & out & At & Rank & Operand).
      exists (S k),out. split; [exact At|]. split; [|exact Operand].
      unfold write_rank. cbn [firstn]. rewrite writes_cons, Used. exact (f_equal S Rank).
  - intro Tail. destruct (IH t i Tail) as (k & out & At & Rank & Operand).
    exists (S k),out. split; [exact At|]. split; [|exact Operand].
    unfold write_rank. cbn [firstn]. rewrite writes_cons, Used. exact Rank.
Qed.

Lemma store_at_rank s trace tick out :
  nth_error trace tick = Some (37,out) ->
  nth_error (writes_from s trace) (write_rank s trace tick) =
    Some (payload count_store (at_event s trace tick) out).
Proof.
  revert s tick. induction trace as [|[pc t] rest IH]; intros s [|tick]; try discriminate.
  - intro At. injection At as -> ->. rewrite writes_cons.
    change (payload_index (Z.to_nat 37)) with (payload_index 37).
    unfold payload_index. rewrite count_store_line. reflexivity.
  - intro At. rewrite writes_cons. unfold write_rank. cbn [firstn]. rewrite writes_cons.
    destruct (payload_index _); exact (IH t tick At).
Qed.

(** ## The guard on this visit

    The guard starts on line 26, after the address and the
    [[lower]] word have reached RAX and RCX. Only the name
    of the function enters the failure label. We check the
    whole instruction sequence against the compiler output. *)

Definition count_guard :=
  guard_lines (mkCtx "count_down" nm_empty nm_empty 64 64 nm_empty) None 8 Write 1.
Definition count_prefix := firstn 26 repeat_code.
Definition count_tail := skipn 37 repeat_code.

Lemma count_guard_position :
  repeat_code = count_prefix ++ count_guard ++ count_tail /\
  List.length count_prefix = 26%nat /\ List.length count_guard = 11%nat /\
  nth_error repeat_code 37 = Some count_store.
Proof. vm_compute. repeat split. Qed.

Definition guard_executed hs s tr tick :=
  let begin := guard_start tick count_guard in
  (tick = begin + 11)%nat /\
  (exists first, nth_error tr begin = Some (26,first)) /\
  run_flow count_linkage (flags_from hs begin 26) count_guard (at_event s tr begin) =
    Some (None,at_event s tr tick,[]).

Lemma before_count_store hs n t tr tick out :
  repeat_run hs n = Some (Returned 16384,t,tr) ->
  nth_error tr tick = Some (37,out) ->
  guard_executed hs (repeat_machine n) tr tick /\
  procedure_step count_linkage (hs tick 37%nat) count_store (at_event (repeat_machine n) tr tick) =
    Some (Continue None,out).
Proof.
  intros Run At. destruct count_guard_position as (Code & Prefix & Len & Line).
  unfold repeat_run in Run. apply finished_trace in Run.
  assert (Executed : exists action,
    procedure_step count_linkage (hs tick 37%nat) count_store (at_event (repeat_machine n) tr tick) =
      Some (action,out)).
  { exact (loop_event_step _ _ _ _ _ _ _ 37%nat _ _ _ _ Run At Line). }
  split.
  - rewrite Code in Run.
    assert (Seen : nth_error tr tick =
      Some (Z.of_nat (List.length count_prefix + List.length count_guard),out))
      by (rewrite Prefix, Len; exact At).
    destruct (visit_guard _ _ _ _ _ _ _ _ _ _ (guard_instructions _ _ _ _ _)
      (shared_guard _ _ _ _ _) Run Seen) as (Prior & First & Flow).
    rewrite Prefix in First, Flow. unfold guard_executed. split.
    + unfold guard_start. fold count_guard in Prior. lia.
    + exact (conj First Flow).
  - destruct Executed as (action & Step). pose proof Step as Original.
    unfold count_store in Step.
    set (u := at_event (repeat_machine n) tr tick) in *.
    lazy -[accessible effective_address set_bytes write_at get_reg bytes flags regs mapped u] in Step.
    destruct (accessible _ _ _) in Step; [|discriminate].
    injection Step as <- _. exact Original.
Qed.

(** The next flag choice after the guard belongs to the
    store. Composing the two traces gives one execution of
    the emitted guard and its operand all the way through
    the observed memory change. *)

Definition guard_and_store hs s tr tick out :=
  let begin := guard_start tick count_guard in
  run_flow count_linkage (flags_from hs begin 26)
    (count_guard ++ [count_store]) (at_event s tr begin) = Some (None,out,[]).

Lemma execute_store hs s tr tick out :
  guard_executed hs s tr tick ->
  procedure_step count_linkage (hs tick 37%nat) count_store (at_event s tr tick) =
    Some (Continue None,out) ->
  guard_and_store hs s tr tick out.
Proof.
  intros (Index & _ & Flow) Step. unfold guard_and_store.
  rewrite run_flow_app, Flow. cbn [forward]. rewrite record_empty.
  set (begin := guard_start tick count_guard) in *.
  assert (Flags : advance (flags_from hs begin 26) count_guard O = hs tick 37%nat).
  { change (hs (11+begin)%nat 37%nat = hs tick 37%nat). now rewrite Nat.add_comm, <- Index. }
  rewrite Flags.
  assert (Shared : shared_line count_store) by (intros rt h u; reflexivity).
  rewrite Shared in Step.
  destruct (flow_step _ _ _ _) as [[[dst u] [|c calls]]|]; try discriminate.
  injection Step as -> ->. reflexivity.
Qed.

Definition guarded_at hs n tr tick out v :=
    let start := repeat_machine n in
    let u := at_event start tr tick in
    guard_executed hs start tr tick /\
    guard_and_store hs start tr tick out /\
    procedure_step count_linkage (hs tick 37%nat) count_store u = Some (Continue None,out) /\
    authorized (c_mem (checking v)) (Obj (global_id 8192)) (Validate.XWidth Wl) Write u /\
    get_reg S64 RAX u = 8192 /\ get_reg S64 RBX u = stored v /\
    read_at S64 (bytes out) 8192 = load_bytes (c_mem (after_write v)) 8192 8.

Definition guarded_visit hs n tr i v :=
  exists tick out, nth_error tr tick = Some (37,out) /\
    write_rank (repeat_machine n) tr tick = i /\ guarded_at hs n tr tick out v.

Local Lemma checked_at hs n t tr tick out v :
  repeat_run hs n = Some (Returned 16384,t,tr) ->
  nth_error tr tick = Some (37,out) ->
  checked_visit v ->
  payload count_store (at_event (repeat_machine n) tr tick) out = put_count (stored v) ->
  guarded_at hs n tr tick out v.
Proof.
  intros Run Store (_ & _ & _ & _ & Permit & _ & _ & _ & _ & _ & _ & Loaded) Operand.
  destruct (before_count_store _ _ _ _ _ _ Run Store) as (Guard & Step).
  split; [exact Guard|]. split; [exact (execute_store _ _ _ _ _ Guard Step)|]. split; [exact Step|].
  unfold payload, put_count in Operand. injection Operand as Address Source Value.
  split.
  - unfold authorized. rewrite Address. exact Permit.
  - split; [exact Address|]. split; [exact Source|].
    rewrite Address in Value. now rewrite Loaded.
Qed.

Theorem matching_guard hs n t tr visits i :
  repeat_run hs n = Some (Returned 16384,t,tr) ->
  matching_visit n visits tr i ->
  exists v, nth_error visits i = Some v /\ reached_visit (count_start n) v /\
    guarded_visit hs n tr i v.
Proof.
  intros Run (v & Visit & Reach & Word & Seen & At).
  destruct (store_index _ _ _ _ At) as (tick & out & Store & Rank & Operand).
  exists v. split; [exact Visit|]. split; [exact Reach|].
  exists tick,out. split; [exact Store|]. split; [exact Rank|].
  apply (checked_at _ _ _ _ _ _ _ Run Store (proj1 Reach)). rewrite Word. exact Operand.
Qed.

(** ## All visits in the emitted piece

    The successful compiler result identifies the IR call
    frame and the native piece used by the two executions.
    The same pair of traces witnesses the agreement at
    every index, including those reached by a back edge. *)

Theorem guarded_count_down n :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_repeat = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [repeat_code] /\
    final_module CMCombined unchecked_repeat = Some repeat_module /\
    call_frame checked_repeat (repeat_args n) = Some (repeat_initial n) /\
    repeat_ir n = inr (Finished (Ret (WInt 1))) /\
    forall hs, exists visits last t trace,
      count_path (count_start n) (ir_steps (back_edges n)) visits last /\
      repeat_run hs n = Some (Returned 16384,t,trace) /\
      get_reg S64 RDX t = 1 /\ read_at S64 (bytes t) 8192 = load_bytes (c_mem last) 8192 8 /\
      map ir_observation visits = map native_observation (writes_from (repeat_machine n) trace) /\
      forall i, (i <= back_edges n)%nat ->
        exists v, nth_error visits i = Some v /\ reached_visit (count_start n) v /\
          guarded_visit hs n trace i v.
Proof.
  destruct (compiled_repeat_agreement n) as (ps & outputs & Build & All & First & Final &
    Frame & IR & Agreement).
  exists ps,outputs. split; [exact Build|]. split; [exact All|]. split; [exact First|].
  split; [exact Final|]. split; [exact Frame|]. split; [exact IR|]. intro hs.
  destruct (Agreement hs) as (visits & last & t & trace & Path & Run & D & Equal & Same & Each).
  exists visits,last,t,trace. split; [exact Path|]. split; [exact Run|]. split; [exact D|].
  split; [exact Equal|]. split; [exact Same|].
  intros i Bound. exact (matching_guard _ _ _ _ _ _ Run (Each i Bound)).
Qed.

(** The second visit has already crossed the poll edge.
    The guard starts at dynamic instruction 41 and the store
    executes at dynamic instruction 52. Both numbers count
    from zero and exclude labels. *)
Example second_visit hs :
  match repeat_run hs 3 with
  | Some (Returned _,_,tr) =>
      match nth_error tr 52 with
      | Some (37,out) =>
          List.length (writes_from (repeat_machine 3) (firstn 52 tr)) = 1%nat /\
          guard_start 52 count_guard = 41%nat /\
          read_at S64 (bytes out) 8192 = 2
      | _ => False
      end
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** We can also start with any native event that uses
    memory through RAX. Its rank selects the corresponding
    reached IR check. This direction accounts for every such
    event in the trace, including the final visit. *)

Local Lemma possible_rank n tr tick out :
  writes_from (repeat_machine n) tr = visit_stores (back_edges n) ->
  nth_error tr tick = Some (37,out) ->
  (write_rank (repeat_machine n) tr tick <= back_edges n)%nat.
Proof.
  intros Writes At.
  pose proof (store_at_rank (repeat_machine n) _ _ _ At) as Seen.
  rewrite Writes in Seen.
  assert (Len : forall k, List.length (visit_stores k) = S k).
  { induction k as [|k IH]; [reflexivity|]. cbn [visit_stores List.length]. now rewrite IH. }
  rewrite <- Nat.lt_succ_r, <- Len. apply nth_error_Some.
  intros Miss. discriminate (eq_trans (eq_sym Seen) Miss).
Qed.

Theorem count_event_guard hs n t tr :
  repeat_run hs n = Some (Returned 16384,t,tr) ->
  exists visits last,
    count_path (count_start n) (ir_steps (back_edges n)) visits last /\
    forall tick pc out l,
      nth_error tr tick = Some (pc,out) ->
      nth_error repeat_code (Z.to_nat pc) = Some l -> through_rax l = true ->
      let i := write_rank (repeat_machine n) tr tick in
      pc = 37 /\ l = count_store /\
      exists v, nth_error visits i = Some v /\ reached_visit (count_start n) v /\
        guarded_at hs n tr tick out v.
Proof.
  intro Run.
  destruct (repeat_agreement hs n) as
    (_ & visits & last & u & trace & Path & _ & Actual & _ & _ & _ & _ & _ & _ & _ & _ & Each).
  rewrite Run in Actual. injection Actual as _ <-.
  exists visits,last. split; [exact Path|].
  intros tick pc out l At Here Mark i.
  assert (Pc : Z.to_nat pc = 37%nat).
  { apply count_payload_pc. unfold payload_index. now rewrite Here. }
  rewrite Pc, count_store_line in Here. injection Here as <-.
  assert (Index : pc = 37) by lia. subst pc. split; [reflexivity|]. split; [reflexivity|].
  destruct (count_down_all hs n) as (u' & tr' & Run' & Writes & _).
  rewrite Run in Run'. injection Run' as _ <-.
  destruct (Each i (possible_rank _ _ _ _ Writes At)) as (v & Visit & Reach & Word & Seen & Store).
  exists v. split; [exact Visit|]. split; [exact Reach|].
  apply (checked_at _ _ _ _ _ _ _ Run At (proj1 Reach)).
  rewrite Word. unfold i in Store. rewrite (store_at_rank _ _ _ _ At) in Store.
  injection Store as A B C. unfold payload, put_count. now rewrite C, B, A.
Qed.
