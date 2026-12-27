(** The loop returns the sum of the last word it
    read and the fourth byte of that word. We follow
    this result into the return register while the
    epilogue restores the caller's frame.

    The slow poll may have changed the payload on
    earlier trips. We use the contents seen by the
    last pair of loads. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory
  Amd64Labels Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditDecodedRange
  Amd64Location Amd64LocationChoice Amd64LocationEntry Amd64CursorProgress
  Amd64CursorLoop Amd64CursorLoopLocations Amd64CursorLoopAccess Amd64CursorLoopPoll
  Amd64CursorLoopVisits Amd64CursorLoopEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Leaving the loop

    The procedure keeps its result in [%rdx] from
    the first move in the epilogue. It fetches the
    thread pointer and the old link from the frame
    before writing back the link. *)

Definition repeat_unlink_ops :=
  [Ordinary (IMov S64 (SReg R11) RDX);
   Ordinary (ILoad S64 (mkAddress RBP (-16)) RSI);
   Ordinary (ILoad S64 (mkAddress RBP (-72)) RDI)].

Definition repeat_restore_ops :=
  [Ordinary (IStore S64 RDI (mkAddress RSI 16));
   Ordinary (IBinary BXor S32 (SReg RAX) RAX);
   Ordinary (ILoad S64 (mkAddress RBP (-32)) RBX);
   Ordinary (ILoad S64 (mkAddress RBP (-40)) R12);
   Leave].

Local Ltac fetch_slot d Layout Memory Map Frame :=
  eapply advance_cons;
  [cbn [audit_step step];
   match goal with
   | |- context [accessible _ _ ?state] =>
       rewrite (loop_slot _ state d Layout Memory Map Frame ltac:(lia))
   end; reflexivity|].

Lemma loop_unlink w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 71 v ->
  exists t, loop_arrival w rt hs (tick+3) 74 t /\
    mapped t = mapped (initial w) /\ get_reg S64 RBP t = sp w - 8 /\
    get_reg S64 RDX t = get_reg S64 R11 v.
Proof.
  intros Layout Poll Memory Seen.
  assert (Decode : decoded_at repeat_byte_code 71 repeat_unlink_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (locations_at_sound _ _ _ _ 71 (hint_words repeat_byte_input)
    repeat_byte_rows ltac:(vm_compute; reflexivity) _ _ _ Layout Poll _ _ Seen) as Actual.
  pose proof (location_base _ _ _ _ Actual) as Frame.
  pose proof (proj1 (keep_headers _ _ _ _ (proj1 (repeat_byte_abi _ _ _ Layout Poll _ _ _ Seen))))
    as Map.
  assert (Exec : exists t, advances rt hs tick 71 repeat_unlink_ops v t /\
      mapped t = mapped (initial w) /\ get_reg S64 RBP t = sp w - 8 /\
      get_reg S64 RDX t = get_reg S64 R11 v).
  { unfold repeat_unlink_ops. eapply advance_cons; [reflexivity|].
    fetch_slot (-16) Layout Memory Map Frame. fetch_slot (-72) Layout Memory Map Frame.
    eexists. split; [reflexivity|]. split; [exact Map|]. split; [exact Frame|].
    rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    apply wrap_small, get_reg_range. }
  destruct Exec as (t & Run & Post). exists t. split; [|exact Post].
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.

Lemma loop_restore w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 71 v ->
  exists t, loop_arrival w rt hs (tick+8) 79 t /\ get_reg S64 RDX t = get_reg S64 R11 v.
Proof.
  intros Layout Poll Memory Start.
  destruct (loop_unlink _ _ _ _ _ Layout Poll Memory Start)
    as (u & Seen & Map & Frame & Result).
  assert (Decode : decoded_at repeat_byte_code 74 repeat_restore_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ RSI RDI Layout Poll Seen
    ltac:(vm_compute; reflexivity)) as Thread.
  assert (Pop : accessible S64 (sp w - 8) (initial w) = true).
  { unfold accessible. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    apply (loop_stack _ Memory). lia. }
  assert (Exec : exists t, advances rt hs (tick+3) 74 repeat_restore_ops u t /\
      get_reg S64 RDX t = get_reg S64 R11 v).
  { unfold repeat_restore_ops.
    eapply advance_cons; [cbn [audit_step step];
      now rewrite (loop_thread_slot _ _ RSI 16 Layout Memory Map Thread ltac:(lia))|].
    eapply advance_cons; [reflexivity|].
    fetch_slot (-32) Layout Memory Map Frame. fetch_slot (-40) Layout Memory Map Frame.
    match goal with
    | |- exists t, advances _ _ _ _ _ ?state t /\ _ => set (s := state)
    end.
    assert (Saved : accessible S64 (get_reg S64 RBP s) s = true).
    { change (accessible S64 (get_reg S64 RBP u) u = true). rewrite Frame.
      unfold accessible. rewrite Map. exact Pop. }
    eapply advance_cons; [cbn [audit_step]; now rewrite Saved|].
    eexists. split; [reflexivity|exact Result]. }
  destruct Exec as (t & Run & Post). exists t. split; [|exact Post].
  replace (tick+8)%nat with (tick+3+5)%nat by lia.
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.

Lemma loop_ret w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 79 v ->
  exists fuel target t trace,
    run_loop fuel rt hs repeat_byte_entry repeat_byte_code (initial w) =
      Some (Returned target,t,trace) /\
    restored repeat_byte_bounds w target t /\ List.length trace = S tick /\
    get_reg S64 RDX t = get_reg S64 RDX v.
Proof.
  intros Layout Poll Memory Seen.
  assert (Unique : unique_labels repeat_byte_code = true) by (vm_compute; reflexivity).
  assert (Ret : nth_error repeat_byte_code 79 = Some (Ins "ret" None []))
    by (vm_compute; reflexivity).
  destruct (abi_operand _ _ _ _ _ _ _ _ _ _ _ _ Return repeat_byte_abi Layout Poll Seen Ret eq_refl)
    as [Map Stack].
  assert (Caller : accessible S64 (sp w) (initial w) = true).
  { unfold accessible. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    apply (loop_stack _ Memory). lia. }
  assert (Step : exists target t, procedure_step rt (hs tick 79%nat) (Ins "ret" None []) v =
      Some (Stop (Returned target),t) /\ get_reg S64 RDX t = get_reg S64 RDX v).
  { cbn [respects] in Stack. cbn [procedure_step]. unfold accessible in *.
    rewrite Stack, Map, Caller. do 2 eexists. now split. }
  destruct Step as (target & t & Step & Reg).
  destruct (arrival_stop _ _ _ _ _ _ _ _ _ _ _ Unique Seen Ret Step)
    as (fuel & before & Count & Run).
  do 4 eexists. split; [exact Run|]. split.
  - exact (abi_returns _ _ _ _ _ _ _ _ _ _ repeat_byte_abi Layout Poll Run).
  - split; [rewrite length_app, Count; cbn; lia|exact Reg].
Qed.

(** ## The last trip

    Every trip except the last takes a back edge.
    The two trace lengths below count the cases where
    every poll takes the fast path or every poll calls
    the helper. Any mixture falls between them. *)

Definition earlier_trips w := Z.to_nat (requested_trips w - 1).

Definition loop_return w rt hs fuel target t trace :=
  run_loop fuel rt hs repeat_byte_entry repeat_byte_code (initial w) =
    Some (Returned target,t,trace) /\
  restored repeat_byte_bounds w target t /\
  (62 + 24 * earlier_trips w <= List.length trace <= 62 + 28 * earlier_trips w)%nat.

Theorem loop_returns w rt hs :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt -> loop_resumes w rt ->
  loop_access w Write = Some ok ->
  exists fuel target t trace tick v u, loop_return w rt hs fuel target t trace /\
    byte_trip w rt hs tick v u /\ loop_trips v = 1 /\
    get_reg S64 RDX t = loop_sum w u /\ List.length trace = (tick+28)%nat.
Proof.
  intros Layout Poll Memory Limit Origin Resume Grant.
  destruct (loop_begin w rt hs Layout Poll Memory Limit Origin Grant)
    as (first & Begin & Count & _).
  destruct (loop_exit_reached _ _ _ _ _ Layout Poll Memory Origin Resume (loop_read_grant _ Grant)
    Begin) as (tick & v & u & finish & Trip & Last & Exit & Sum & Bounds).
  destruct (loop_restore _ _ _ _ _ Layout Poll Memory Exit) as (r & Ready & Reg).
  destruct (loop_ret _ _ _ _ _ Layout Poll Memory Ready)
    as (fuel & target & t & trace & Run & Restored & Length & Result).
  assert (Trips : loop_trips first = requested_trips w) by (unfold loop_trips; now rewrite Count).
  rewrite Trips in Bounds. exists fuel,target,t,trace,tick,v,u.
  split.
  - split; [exact Run|]. split; [exact Restored|]. unfold earlier_trips. lia.
  - split; [exact Trip|]. split; [exact Last|]. split; [now rewrite Result, Reg|lia].
Qed.
