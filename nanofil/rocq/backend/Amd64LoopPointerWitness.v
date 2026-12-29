(** The compiled pointer round trip can call both runtime
    helpers between checking the destination and writing it.
    We apply the store theorem to this execution. We verify
    the helper condition at the actual calls and the frame
    and object conditions at the guard. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Frame Amd64Layout Amd64Flight
  Amd64Access Amd64Guarded Amd64Gimso Amd64Procedure Amd64LoopTrace Amd64LoopGuard
  Amd64Ensure Amd64Barrier Amd64ProcedureRoundTrip Amd64ProcedureTripIR Amd64StoreWitness
  Amd64LoopPointerEntry Amd64LoopPointerPath Amd64LoopPointerExamples
  Amd64LoopPointerInvariant Amd64LoopPointerReload Amd64LoopPointerStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Definition input := trip_machine 8200 24576 8200 0 1.
Local Definition choices := fun (_ _ : nat) (_ : flag) => false.
Local Definition events :=
  match observe_loop 100 trip_runtime choices trip_entry trip_code input with
  | Some tr => tr | _ => []
  end.

(** ## Checking the calls

    At each call the runtime can overwrite temporary registers.
    We check the destination address in the saved register
    and the lower bound in the root slot after the call. *)

Local Definition destination_ok s :=
  (get_reg S64 RBX s =? 8200) && (read_at S64 (bytes s) (slot_address 64 s) =? 8192).

Local Definition call_ok rt code s tr tick :=
  match nth_error tr tick with
  | Some (pc,_) =>
      match nth_error code (Z.to_nat pc) with
      | Some (Ins "call" None [OPlt (LSym name)]) =>
          match call_helper rt name (at_event s tr tick) with
          | Some t => destination_ok t
          | None => false
          end
      | _ => true
      end
  | _ => false
  end.

Local Lemma all_calls : forallb (call_ok trip_runtime trip_code input events) (seq 0 (List.length events)) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma has_destination t :
  frame_placed (rc_cx trip_context) t -> destination_ok t = true ->
  rooted trip_context (TAtom "dst") 8200 8192 t.
Proof.
  unfold destination_ok. rewrite andb_true_iff, !Z.eqb_eq. intros Frame [Addr Root].
  split; [exact Frame|]. split.
  - exists (PmReg HRbx). split; [vm_compute; reflexivity|exact Addr].
  - exists 64. split; [vm_compute; reflexivity|exact Root].
Qed.

Local Lemma event_index tick n : (tick < n)%nat -> In tick (seq 0 n).
Proof. rewrite in_seq. lia. Qed.

Local Lemma checked_call rt code s tr k j name call ret :
  forallb (call_ok rt code s tr) (seq 0 (List.length tr)) = true ->
  call_helper rt name call = Some ret ->
  executed code s tr k j (ins0 "call" [plt name]) call ->
  destination_ok ret = true.
Proof.
  intros Ok Return (tick & pc & out & Range & At & Line & ->).
  assert (InRange : (tick < List.length tr)%nat)
    by (apply nth_error_Some; now rewrite At).
  rewrite forallb_forall in Ok.
  specialize (Ok tick (event_index _ _ InRange)).
  unfold call_ok in Ok. rewrite At, Nat2Z.id, Line in Ok.
  cbn [ins0 plt] in Ok. now rewrite Return in Ok.
Qed.

Local Lemma helpers_keep_destination k j :
  keeps_destination trip_runtime (executed trip_code input events k j)
    trip_context (TAtom "dst") 8200 8192.
Proof.
  intros name call ret Kind Return Active [Frame _].
  apply has_destination.
  - eapply frame_placed_preserved; [exact Frame| |].
    all: destruct Kind as [-> | ->]; injection Return as <-; reflexivity.
  - exact (checked_call _ _ _ _ _ _ _ _ _ all_calls Return Active).
Qed.

(** ## The guard and the assigned homes

    The destination occupies the second word of a live
    sixteen-byte object. The first store checks that address
    at trace position 24. The assembly counts labels too, so
    the guard there starts at line 30. *)

Local Definition cx := rc_cx trip_context.
Local Definition at_check := at_event input events 24.

Local Lemma trip_slots : slots_laid_out cx.
Proof.
  apply Amd64StoreWitness.table_layout. unfold cx, trip_context.
  cbn [cx_slots cx_size rc_cx nm_of_list fold_left fst snd].
  repeat (apply bounded_by_add; [lia|reflexivity|]).
  intros n off H. rewrite nm_find_empty in H. discriminate.
Qed.

Local Definition frame_ok t :=
  (regs t RBP =? 4096) && forallb (fun i => mapped t (Z.of_nat i)) (seq 4016 80).

Local Lemma trip_frame_placed t : frame_ok t = true -> frame_placed cx t.
Proof.
  unfold frame_ok. rewrite andb_true_iff, Z.eqb_eq, forallb_forall.
  intros [BP Map]. unfold frame_placed. rewrite BP. change (cx_size cx) with 80.
  split; [change (80 <= 4096 < 2 ^ 64); lia|]. intros x X.
  rewrite <- (Z2Nat.id x) by lia. apply Map. apply in_seq. lia.
Qed.

Local Lemma trip_root : rooted trip_context (TAtom "dst") 8200 8192 at_check.
Proof.
  apply has_destination; [apply trip_frame_placed|]; vm_compute; reflexivity.
Qed.

Local Definition prefix := guard_lines cx None 8 Write 8.

Local Lemma trip_permitted :
  guarded trip_runtime (flags_from choices 24 30) at_check prefix trip_write
    (failure_label_aligned cx 8 Write 8) (trip_memory 0) 8200 8192 (Obj (global_id 8192))
    8 Write 8 Validate.XPtr Write.
Proof.
  apply guarded_registers.
  - unfold supported_check. split; [lia|auto].
  - vm_compute. repeat split; discriminate.
  - apply (GuardObject _ _ (global_id 8192) sample_region false).
    + constructor; vm_compute; try reflexivity; try discriminate. split; [discriminate|reflexivity].
    + vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact I.
  - vm_compute. reflexivity.
Qed.

(** ## Both writes on the same visit

    The store starts at line 43 and reloads the destination
    at line 62. We identify the two events by their position
    in the actual trace. The guard checks the pointer before
    either helper can overwrite the accumulator. *)

Local Definition only_at (tr : procedure_trace) line tick :=
  forallb (fun i =>
    match nth_error tr i with
    | Some (pc,_) => negb (pc =? line) || Nat.eqb i tick
    | None => false
    end) (seq 0 (List.length tr)).

Local Lemma exact_tick tr line tick i u :
  only_at tr line tick = true -> nth_error tr i = Some (line,u) -> i = tick.
Proof.
  unfold only_at. rewrite forallb_forall. intros All Seen.
  assert (Range : (i < List.length tr)%nat) by (apply nth_error_Some; now rewrite Seen).
  specialize (All i (event_index _ _ Range)).
  rewrite Seen, Z.eqb_refl in All. now apply Nat.eqb_eq.
Qed.

Local Lemma trip_entries : only_at events 43 37 = true /\ only_at events 62 54 = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma observed : loop_trace trip_runtime choices trip_entry trip_code input events.
Proof.
  apply (observed_loop 100). unfold events, observe_loop.
  assert (Start : Amd64ProcedureLoop.label_pc trip_code trip_entry = Some 5%nat)
    by (vm_compute; reflexivity).
  now rewrite Start.
Qed.

Local Definition tick (address : bool) := if address then 62%nat else 61%nat.

Local Lemma present (tr : procedure_trace) tick pc :
  option_map fst (nth_error tr tick) = Some pc ->
  exists out, nth_error tr tick = Some (pc,out).
Proof.
  destruct (nth_error tr tick) as [[q t]|]; [|discriminate].
  injection 1 as <-. exists t. reflexivity.
Qed.

Local Lemma transfer_seen address :
  exists out, nth_error events (tick address) =
    Some ((if address then 70 else 69),out).
Proof.
  apply present. destruct address; vm_compute; reflexivity.
Qed.

Local Lemma array_at_reload :
  read_at S64 (bytes (at_event input events 54)) (slot_address 16 (at_event input events 54)) = 12288.
Proof. vm_compute. reflexivity. Qed.

Local Lemma pre_size : List.length (firstn 30 trip_code) = 30%nat.
Proof. vm_compute. reflexivity. Qed.


(** We have computed the trace and the layout once. Keeping
    them opaque avoids reducing the whole compiler each time
    the proof rewrites an event position. *)
Local Opaque events input trip_code.

Example checked_write address :
  let n := tick address in
  let before := at_event input events n in
  exists out,
    nth_error events n = Some ((if address then 70 else 69),out) /\
    stays_inside 43 71 events 38 n /\
    authorized (trip_memory 0) (Obj (global_id 8192)) Validate.XPtr Write before /\
    ready_to_write 8200 8192 12288 before /\
    write_result address 8200 8192 12288 before out.
Proof.
  intros n before.
  destruct (transfer_seen address) as [out Seen]. exists out. split; [exact Seen|].
  pose proof (store_authorized trip_runtime choices trip_entry (firstn 30 trip_code)
    trip_context (TAtom "entry") "0" (Tmp (TAtom "v")) (TAtom "dst") address
    None 8 Write 8 (skipn 71 trip_code) input events n out) as Result.
  cbv zeta in Result.
  change (store_raw trip_context (TAtom "entry") "0" (Tmp (TAtom "v")) (TAtom "dst"))
    with trip_write in Result.
  fold cx prefix in Result.
  destruct trip_store_layout as (Layout & Entry).
  fold cx prefix in Layout. rewrite <- Layout in Result.
  rewrite pre_size in Result.
  replace (30 + List.length prefix)%nat with 43%nat in Result by (vm_compute; reflexivity).
  replace (43 + List.length trip_write)%nat with 71%nat in Result by (vm_compute; reflexivity).
  replace (Z.of_nat (43 + write_offset trip_context (TAtom "entry") "0"
    (Tmp (TAtom "v")) (TAtom "dst") address)) with (if address then 70 else 69)
    in Result by (destruct address; vm_compute; reflexivity).
  destruct (Result observed Entry Seen) as (_ & k & first & j & reload & _ & At & Reload & Stay & Permit).
  replace (Z.of_nat (43 + List.length
    (Amd64StoreEffects.prepare_lines cx (TAtom "entry") "0" (Tmp (TAtom "v")) (TAtom "dst"))))
    with 62 in Reload by (vm_compute; reflexivity).
  pose proof (exact_tick _ _ _ _ _ (proj1 trip_entries) At) as K.
  pose proof (exact_tick _ _ _ _ _ (proj2 trip_entries) Reload) as J.
  subst k j. split; [exact Stay|].
  assert (Fits : frame_encodable cx) by (change (80 <= 2147483648); lia).
  assert (Slot : slot cx KAux = Some 16) by (vm_compute; reflexivity).
  assert (Apart : away_from_flight cx (TAtom "dst") KAux) by (vm_compute; split; discriminate).
  replace (guard_start 37 prefix) with 24%nat in Permit by (vm_compute; reflexivity).
  pose proof trip_permitted as Guard. pose proof trip_root as Root.
  unfold at_check in Guard, Root.
  specialize (Permit (failure_label_aligned cx 8 Write 8) (trip_memory 0) 8200 8192 (Obj (global_id 8192)) 16 Guard trip_slots Fits Slot Apart Root
    (helpers_keep_destination _ _)).
  rewrite array_at_reload in Permit. exact (proj2 Permit).
Qed.
