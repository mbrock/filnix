(** The proof follows a native call for the number
    of trips determined by the IR. Each trip repeats
    the same access pattern. The data flowing through
    those accesses can be different every time. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64PatchBody Amd64EmitLinear Amd64EmitSpan Amd64BufferGuard Amd64CopyGuard Amd64CopyStart
  Regs Amd64PatchCode Amd64MovesFuse Amd64MovesIR Amd64BufferImage Amd64CopyBranch
  Amd64CopyLoop Amd64CopyEvidence Amd64MoveRegisters
  Amd64CursorLoopVisits Amd64CopyIRCount Amd64CopyIR Amd64CopyData Amd64CopyCountdown
  Amd64CountedNative Amd64CopyPoll Amd64CopyReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition trip_events (events : list payload_event) k := List.concat (repeat events k).
Definition copy_events w ms k := trip_events (map (move_event w) ms) k.

Lemma more_trips i k :
  0 <= i < size_modulus S64 ->
  trip_number i = S k ->
  0 <= decrement_word i < size_modulus S64 /\
  ((decrement_word i = 0 /\ k = O) \/
   (decrement_word i <> 0 /\ trip_number (decrement_word i) = k /\ (0 < k)%nat)).
Proof.
  intros Range Trips.
  rewrite (count_remaining i Range) in Trips. injection Trips as <-.
  pose proof (decrement_trips i Range) as [Pos Value].
  split; [lia|]. unfold trip_number, trips_left.
  destruct (decrement_word i =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. left. lia.
  - apply Z.eqb_neq in Zero. right. lia.
Qed.

Lemma image_kept w memory u v :
  payload_image w memory u -> keeps_payload w u v -> payload_image w memory v.
Proof. intros Image Kept x Cell. rewrite (Kept _ Cell). now apply Image. Qed.

(** We require the event sequence even when the
    caller cannot establish the initial contents
    of the buffer. The extra premise [track] lets
    us compare bytes on that same execution. *)
Definition native_trip site w rt hs events effect :=
  forall tick v (track : Prop) memory,
  counted_seen site w rt hs tick (counted_head site) v ->
  (track -> payload_image w memory v) ->
  exists k t, walk rt hs (counted_code site) tick (counted_head site) v events k (counted_turn site) t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    (track -> payload_image w (effect memory) t).

Theorem walk_trips site w rt hs events effect (track : Prop) k :
  counted_call site w rt -> copy_linked rt ->
  native_trip site w rt hs events effect ->
  ((1 < k)%nat -> counted_resumes (counted_bounds site) w rt) ->
  ((1 < k)%nat -> track -> quiet_poll w rt) ->
  forall tick v memory i,
  counted_seen site w rt hs tick (counted_head site) v ->
  get_reg S64 R12 v = i -> 0 <= i < size_modulus S64 ->
  trip_number i = k ->
  (track -> payload_image w memory v) ->
  exists last t,
    walk rt hs (counted_code site) tick (counted_head site) v
      (trip_events events k) last (counted_turn site + 14) t /\
    (track -> payload_image w (repeat_effect effect memory k) t).
Proof.
  intros Checked Linked Body.
  induction k as [|k IH]; intros Resume Quiet tick v memory i Seen Counter Range Trips Image.
  - rewrite (count_remaining i Range) in Trips. discriminate.
  - destruct (Body tick v track memory Seen Image)
      as (j & u & Moves & Value & After).
    rewrite Counter in Value.
    destruct (count_down_native site rt hs j u i (counted_offsets _ _ _ Checked) Value) as (r & Branch & Dec & Bytes).
    pose proof (walk_after Moves Branch) as Path.
    set (next := effect memory).
    assert (Updated : track -> payload_image w next r).
    { intro H. exact (image_bytes _ _ _ _ (After H) Bytes). }
    destruct (more_trips _ _ Range Trips) as [Small [[Last ->]|(More & Remaining & Pos)]].
    + unfold count_target in Path. rewrite Last, Z.eqb_refl in Path.
      exists (j+3)%nat,r. split; [|exact Updated].
      unfold trip_events. cbn [repeat List.concat]. now rewrite app_nil_r.
    + unfold count_target in Path. rewrite (proj2 (Z.eqb_neq _ _) More) in Path.
      pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Path Seen) as AtPoll.
      destruct (counted_next_trip _ _ _ _ _ _ Checked AtPoll Linked (Resume ltac:(lia)))
        as (l & a & Back & Same & Count & Cost).
      pose proof (walk_after Path Back) as Start.
      pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Seen) as Again.
      assert (Ready : track -> payload_image w next a).
      { intro H. exact (image_kept _ _ _ _ (Updated H) (Same (Quiet ltac:(lia) H))). }
      rewrite Dec in Count.
      destruct (IH (fun _ => Resume ltac:(lia)) (fun _ => Quiet ltac:(lia))
        l a next (decrement_word i) Again Count Small Remaining Ready) as (last & t & Tail & Done).
      exists last,t. split; [|exact Done].
      exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Tail).
Qed.

(** ## A complete returning call

    A call with a single trip needs no poll helper.
    For longer calls the helper must return if called.
    We only require it to leave the data alone when
    comparing the final bytes with the IR result. *)

Definition copy_trips w := trip_number (copy_input w).

Definition copy_alone w rt :=
  payload_image w (objects w) (initial w) /\
  ((1 < copy_trips w)%nat -> quiet_poll w rt).

Definition counted_returned a code w rt hs memory events :=
  exists target t tr,
    completes rt hs copy_entry code (initial w) (Returned target) t tr /\
    restored a w target t /\ get_reg S64 RAX t = 0 /\
    (copy_alone w rt -> payload_image w memory t) /\
    payload_trace code (initial w) tr = events /\
    ordered_attempts rt hs copy_entry code (initial w) events.

Definition copy_returned := counted_returned copy_bounds.

Definition counted_enter site w rt hs :=
  exists k u, walk rt hs (counted_code site) 0 5 (initial w) [] k (counted_head site) u /\
    same_payload w u /\ get_reg S64 R12 u = copy_input w.

Theorem run_counted_mapped site w rt hs events effect :
  counted_call site w rt -> copy_linked rt ->
  counted_enter site w rt hs -> native_trip site w rt hs events effect ->
  ((1 < copy_trips w)%nat -> counted_resumes (counted_bounds site) w rt) ->
  counted_returned (counted_bounds site) (counted_code site) w rt hs
    (repeat_effect effect (objects w) (copy_trips w)) (trip_events events (copy_trips w)).
Proof.
  intros Checked Linked (k & u & Start & Same & Count) Body Resume.
  pose proof (counted_begin _ w rt hs (counted_offsets _ _ _ Checked)) as Begin.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start Begin) as Seen.
  destruct (walk_trips site w rt hs events effect (copy_alone w rt) (copy_trips w)
    Checked Linked Body Resume (fun Many Track => proj2 Track Many)
    k u (objects w) (copy_input w) Seen Count (copy_input_range w) eq_refl
    (fun Track => image_initial _ _ (proj1 Track) Same)) as (j & v & Run & Image).
  destruct (run_counted_return _ _ _ _ _ _ _ Checked (walk_before Start Run))
    as (target & t & tr & Finish & Saved & Zero & Kept & Events & Order).
  exists target,t,tr. split; [exact Finish|]. split; [exact Saved|]. split; [exact Zero|].
  split; [|exact (conj Events Order)].
  intro Track. exact (image_kept _ _ _ _ (Image Track) Kept).
Qed.

Theorem run_copy_mapped n s d ms w rt hs :
  let body := moves s d ms in
  checked_copy n body w rt -> copy_linked rt ->
  buffer_check n w = Some ok ->
  Forall (fits_move n) body -> Forall (move_mapped w) body ->
  ((1 < copy_trips w)%nat -> copy_resumes w rt) ->
  copy_returned (copy_listing n body) w rt hs (copy_after w body)
    (copy_events w body (copy_trips w)).
Proof.
  intros body Checked Linked Grant All Mapped Resume.
  refine (run_counted_mapped (copy_site n body) w rt hs (map (move_event w) body)
    (fun m => moved_memory (buffer_base w) m body) (counted_copy _ _ _ _ Checked)
    Linked _ _ Resume).
  - exists 17%nat. exact (copy_enter _ _ _ _ hs Checked Linked).
  - intros tick v track m Seen Image.
    exact (copy_data _ s d ms _ _ _ _ _ _ _ Checked Seen Grant All Mapped Image).
Qed.
