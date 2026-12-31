(** We start at the function symbol with a mapped
    frame and enough stack space for the loop. The
    prologue links the frame into the thread record,
    then checks the caller's write permission.

    The initial store writes the seed before the
    first iteration. The counter comes from the
    other integer argument. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Coverage.
From Backend Require Import Asm Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Access Amd64Guarded
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64NativeHeap
  Amd64AuditWorld Amd64AuditAccess Amd64AuditCheck Amd64AuditABIRun
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditDecodedRange Amd64LocationEntry
  Amd64CursorLoop Amd64CursorLoopLocations Amd64CursorLoopAccess Amd64CursorLoopPoll
  Amd64CursorLoopVisits Amd64CursorLocation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition loop_limit w :=
  read_at S64 (bytes (initial w)) (thread w) < sp w - 88.

(** ## Opening the frame

    The push saves the incoming base pointer below
    the return address. That store misses the thread's
    limit word because the frame and the thread record
    are disjoint. *)

Definition repeat_open_ops :=
  [Push; Ordinary (IMov S64 (SReg RSP) RBP);
   Ordinary (IBinary BSub S64 (SImm 80) RSP);
   CompareStack RSP (mkAddress RDI 0); Overflow].

Lemma loop_thread_slot w v r d :
  well_placed repeat_byte_bounds w -> loop_memory w ->
  mapped v = mapped (initial w) -> get_reg S64 r v = thread w ->
  0 <= d <= 16 -> accessible S64 (effective_address (mkAddress r d) v) v = true.
Proof.
  intros Layout Memory Map Thread Range.
  pose proof (thread_top _ _ Layout) as Top.
  assert (Nonneg : 0 <= thread w) by apply get_reg_range.
  unfold accessible, effective_address. cbn [address_base address_displacement].
  rewrite Thread, wrap_small, Map by lia.
  apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  apply (loop_thread _ Memory). lia.
Qed.

Lemma loop_open w rt hs :
  well_placed repeat_byte_bounds w -> loop_memory w -> loop_limit w ->
  exists v, loop_arrival w rt hs 5 10 v /\
    mapped v = mapped (initial w) /\ get_reg S64 RBP v = sp w - 8.
Proof.
  intros Layout Memory Limit.
  assert (Entry : label_pc repeat_byte_code repeat_byte_entry = Some 5%nat)
    by (vm_compute; reflexivity).
  assert (Decode : decoded_at repeat_byte_code 5 repeat_open_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (ArriveEntry rt hs _ _ (initial w) _ Entry) as Start.
  assert (Exec : exists t, advances rt hs 0 5 repeat_open_ops (initial w) t /\
      mapped t = mapped (initial w) /\ get_reg S64 RBP t = sp w - 8).
  { pose proof (stack_extent _ _ Layout) as Lo. change (8 <= 104 <= sp w) in Lo.
    pose proof (stack_top _ _ Layout) as Hi.
    assert (Save : accessible S64 (wrap S64 (get_reg S64 RSP (initial w) - 8)) (initial w) = true).
    { fold (sp w). rewrite wrap_small by lia. unfold accessible. apply all_mapped_spec.
      intros i I. change (0 <= i < 8) in I. apply (loop_stack _ Memory). lia. }
    unfold repeat_open_ops. eapply advance_cons; [cbn [audit_step]; now rewrite Save|].
    eapply advance_cons; [reflexivity|]. eapply advance_cons; [reflexivity|].
    match goal with
    | |- exists t, advances _ _ _ _ _ ?state t /\ _ => set (u := state)
    end.
    assert (Frame : get_reg S64 RBP u = sp w - 8).
    { unfold u. cbn [binary_writes source_value]. rewrite get_reg_set_flags.
      rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by reflexivity.
      fold (sp w). repeat rewrite wrap_wrap. apply wrap_small. lia. }
    assert (Stack : get_reg S64 RSP u = sp w - 88).
    { unfold u. cbn [binary_writes source_value binary_value]. rewrite get_reg_set_flags.
      rewrite get_set_reg_same by reflexivity. rewrite get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity. fold (sp w). repeat rewrite wrap_wrap.
      change (wrap S64 80) with 80. rewrite (wrap_small S64 (sp w - 8)), wrap_small by lia. lia. }
    assert (Compare : read_at S64 (bytes u) (effective_address (mkAddress RDI 0) u) <
                       get_reg S64 RSP u).
    { rewrite Stack. change (read_at S64 (write_at S64 (bytes (initial w))
        (wrap S64 (sp w - 8)) (get_reg S64 RBP (initial w))) (wrap S64 (thread w + 0)) < sp w - 88).
      rewrite Z.add_0_r, (wrap_small S64 (thread w)) by apply get_reg_range.
      rewrite wrap_small by lia. rewrite read_write_at_apart; [exact Limit|].
      pose proof (distinct_areas _ _ Layout) as Apart.
      change (stack_depth repeat_byte_bounds) with 104 in Apart.
      change (Z.of_nat (size_bytes S64)) with 8. lia. }
    destruct (below_limit rt (hs 3%nat 8%nat) u Compare
      (loop_thread_slot _ u RDI 0 Layout Memory eq_refl eq_refl ltac:(lia)))
      as (v & Test & ContinueAt & Kept & Same).
    eapply advance_cons; [exact Test|]. eapply advance_cons; [apply ContinueAt|].
    eexists. split; [reflexivity|]. split; [exact Kept|now rewrite Same]. }
  destruct Exec as (t & Run & Post). exists t. split; [|exact Post].
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Start Run).
Qed.

Definition repeat_link_ops :=
  [Ordinary (IStore S64 RBX (mkAddress RBP (-32)));
   Ordinary (IStore S64 R12 (mkAddress RBP (-40)));
   Ordinary (IStore S64 RDI (mkAddress RBP (-16)));
   Ordinary (IBinary BXor S32 (SReg RAX) RAX);
   Ordinary (IStore S64 RAX (mkAddress RBP (-48)));
   Ordinary (ILoad S64 (mkAddress RDI 16) RAX);
   Ordinary (IStore S64 RAX (mkAddress RBP (-72)));
   Rip ".Lread_repeat..origin_c" RAX;
   Ordinary (IStore S64 RAX (mkAddress RBP (-64)));
   Lea (mkAddress RBP (-72)) RAX;
   Ordinary (IStore S64 RAX (mkAddress RDI 16));
   Ordinary (IMov S64 (SReg RDX) RBX);
   Ordinary (IStore S64 RCX (mkAddress RBP (-56)));
   Ordinary (IMov S64 (SReg R8) R12);
   Ordinary (IMov S64 (SReg R9) R10)].

Local Ltac name_frame_state :=
  match goal with
  | |- exists t, advances _ _ _ _ _ ?state t /\ _ =>
      let name := fresh "u" in set (name := state)
  end.

Local Ltac link_slot d Layout Memory Map Frame :=
  eapply advance_cons;
  [cbn [audit_step step];
   match goal with
   | |- context [accessible _ _ ?state] =>
       rewrite (loop_slot _ state d Layout Memory Map Frame ltac:(lia))
   end; reflexivity|].

Local Ltac link_thread Layout Memory Map Thread :=
  eapply advance_cons;
  [cbn [audit_step step];
   match goal with
   | |- context [accessible _ _ ?state] =>
       rewrite (loop_thread_slot _ state RDI 16 Layout Memory Map Thread ltac:(lia))
   end; reflexivity|].

Lemma loop_link w rt hs :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt ->
  exists v, loop_arrival w rt hs 20 26 v.
Proof.
  intros Layout Poll Memory Limit (origin & Linked).
  destruct (loop_open w rt hs Layout Memory Limit) as (v & Seen & Map & Frame).
  assert (Decode : decoded_at repeat_byte_code 10 repeat_link_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ RDI RDI Layout Poll Seen
    ltac:(vm_compute; reflexivity)) as Thread.
  assert (Exec : exists t, advances rt hs 5 10 repeat_link_ops v t /\ True).
  { unfold repeat_link_ops.
    link_slot (-32) Layout Memory Map Frame. link_slot (-40) Layout Memory Map Frame.
    link_slot (-16) Layout Memory Map Frame. eapply advance_cons; [reflexivity|].
    name_frame_state.
    link_slot (-48) Layout Memory Map Frame. link_thread Layout Memory Map Thread.
    link_slot (-72) Layout Memory Map Frame.
    name_frame_state. eapply advance_cons; [cbn [audit_step]; now rewrite Linked|].
    link_slot (-64) Layout Memory Map Frame. eapply advance_cons; [reflexivity|].
    name_frame_state. link_thread Layout Memory Map Thread. eapply advance_cons; [reflexivity|].
    link_slot (-56) Layout Memory Map Frame. eapply advance_cons; [reflexivity|].
    eapply advance_cons; [reflexivity|]. eexists. split; [reflexivity|exact I]. }
  destruct Exec as (t & Run & _).
  pose proof (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run) as Last.
  change (loop_arrival w rt hs 20 25 t) in Last.
  exists t. eapply ArriveLabel with (name := ".Lread_repeat.entry");
    [exact Last|vm_compute; reflexivity].
Qed.

(** ## The first word

    An accepted write covers a read of the same
    bytes. The pointer and the [[capability]] still
    name that word at the first loop header. *)

Lemma loop_read_grant w :
  loop_access w Write = Some ok -> loop_access w Read = Some ok.
Proof.
  unfold loop_access, access_res, cap_access_res.
  destruct (authority w RCX) as [|base|base| | | | ]; try discriminate; try auto.
  destruct (object_region base (m_regions (objects w))) as [reg|]; [|discriminate].
  destruct ((addr base <=? _) && (_ <=? r_end reg)); discriminate.
Qed.

Lemma loop_begin w rt hs :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt -> loop_access w Write = Some ok ->
  exists t, loop_arrival w rt hs 34 41 t /\
    get_reg S64 R12 t = get_reg S64 R8 (initial w) /\
    loop_word_now w t = get_reg S64 R9 (initial w).
Proof.
  intros Layout Poll Memory Limit Origin Grant.
  destruct (loop_link w rt hs Layout Poll Memory Limit Origin) as (s & Seen).
  destruct (loop_setup _ _ _ _ _ _ Layout Poll Memory Seen (or_introl eq_refl))
    as (u & Start & _).
  destruct (loop_decision _ _ _ _ _ Write Layout Poll Start)
    as (pass & k & v & Answer & Length & Here & _).
  rewrite Grant in Answer. injection Answer as <-.
  change (k = 33%nat) in Length. subst k. change (loop_arrival w rt hs 33 39 v) in Here.
  destruct (repeat_byte_guard_pair _ _ _ _ _ _ Layout Poll Here
    (or_intror (or_introl eq_refl))) as [Addr _].
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ R12 R8 Layout Poll Here
    ltac:(vm_compute; reflexivity)) as Count.
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ R10 R9 Layout Poll Here
    ltac:(vm_compute; reflexivity)) as Seed.
  pose proof (repeat_byte_live _ _ _ _ 39 _ Layout Poll ltac:(lia) Here) as Live.
  set (t := set_bytes (write_at S64 (bytes v) (get_reg S64 RDX (initial w))
    (get_reg S64 R9 (initial w))) v).
  assert (Next : loop_arrival w rt hs 34 40 t).
  { refine (decoded_successor _ _ _ _ _ _ _ _ (Ordinary (IStore S64 R10 (mkAddress RAX 0)))
      None _ _ Here _ _ eq_refl).
    - vm_compute. reflexivity.
    - cbn [audit_step step]. rewrite Amd64CursorProgress.base_operand, Addr, Seed.
      assert (Map : accessible S64 (get_reg S64 RDX (initial w)) v = true).
      { unfold accessible. rewrite (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))).
        exact (loop_word _ Memory). }
      now rewrite Map. }
  exists t. split.
  - eapply ArriveLabel with (name := ".Lread_repeat.body"); [exact Next|vm_compute; reflexivity].
  - split; [exact Count|]. unfold loop_word_now,t. rewrite bytes_set_bytes, read_write_at_same.
    now rewrite wrap_small by apply get_reg_range.
Qed.

(** ## Every byte read from entry

    The machine tests the counter after subtracting
    one. A zero argument therefore requests a full
    turn of the word counter. Each trip reaches a
    byte load with the caller's original authority,
    even if the poll ran on the previous trip. *)

Definition requested_trips w := trips_left (get_reg S64 R8 (initial w)).

Theorem loop_trips_from_entry w rt hs index :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt -> loop_resumes w rt ->
  loop_access w Write = Some ok -> Z.of_nat index < requested_trips w ->
  exists tick v u, byte_trip w rt hs tick v u /\
    (34 + 24*index <= tick <= 34 + 28*index)%nat /\
    loop_trips v = requested_trips w - Z.of_nat index /\
    repeat_byte_state w u /\
    cursor_payload repeat_byte_bounds w rt (hs (tick+14)%nat 55%nat) repeat_byte_load u RCX S8
      (mkAddress RAX 0) Read 1.
Proof.
  intros Layout Poll Memory Limit Origin Resume Grant Range.
  destruct (loop_begin w rt hs Layout Poll Memory Limit Origin Grant)
    as (first & Begin & Count & _).
  assert (Trips : loop_trips first = requested_trips w) by (unfold loop_trips; now rewrite Count).
  destruct (loop_trip_at _ _ _ _ _ index Layout Poll Memory Origin Resume (loop_read_grant _ Grant)
    Begin ltac:(now rewrite Trips)) as (tick & v & u & Trip & Bounds & Left & _).
  destruct (repeat_byte_authority _ _ _ _ _ Layout Poll (proj1 (proj2 Trip)))
    as (Live & _ & _ & _ & Permission).
  rewrite Trips in Left. exists tick,v,u.
  exact (conj Trip (conj Bounds (conj Left (conj Live Permission)))).
Qed.
