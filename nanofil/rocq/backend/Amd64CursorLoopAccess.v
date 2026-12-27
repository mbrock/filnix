(** On every iteration the machine reloads the lower
    word and checks the current header. We prove that
    it reaches the word load and the reused byte load
    under the caller's read permission.

    The proof permits the poll to change the contents
    of a writable object. Both loads see the contents
    of this iteration. The poll contract preserves the
    header and the memory map. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Checks Amd64Guarded Amd64Access
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt Amd64NativeHeap
  Amd64AuditWorld Amd64AuditAccess Amd64AuditCheck Amd64AuditABIRun Amd64AuditLines
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditDecodedRange Amd64AuditGuardArrival
  Amd64LocationEntry Amd64CursorProgress Amd64CursorLoop Amd64CursorLoopLocations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition loop_arrival w rt hs :=
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w).

Definition loop_access w need :=
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 need 1.

Record loop_memory w : Prop := {
  loop_stack : forall x, sp w - 104 <= x < sp w + 8 -> mapped (initial w) x = true;
  loop_thread : forall x, thread w <= x < thread w + 24 -> mapped (initial w) x = true;
  loop_word : accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true
}.

(** ## The words in the stack frame

    The top of the frame is eight bytes below the
    incoming stack pointer. The frame pointer remains
    there until the epilogue. *)

Lemma loop_slot w v d :
  well_placed repeat_byte_bounds w -> loop_memory w ->
  mapped v = mapped (initial w) -> get_reg S64 RBP v = sp w - 8 ->
  -96 <= d <= 0 -> accessible S64 (effective_address (mkAddress RBP d) v) v = true.
Proof.
  intros Layout Memory Map Frame Range.
  pose proof (stack_extent _ _ Layout) as Lo. change (8 <= 104 <= sp w) in Lo.
  pose proof (stack_top _ _ Layout) as Hi.
  unfold accessible, effective_address. cbn [address_base address_displacement].
  rewrite Frame, wrap_small, Map by lia.
  apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  apply (loop_stack _ Memory). lia.
Qed.

Lemma loop_live_slot w v d :
  well_placed repeat_byte_bounds w -> loop_memory w ->
  repeat_byte_state w v -> -96 <= d <= 0 ->
  accessible S64 (effective_address (mkAddress RBP d) v) v = true.
Proof.
  intros Layout Memory Live.
  exact (loop_slot _ _ _ Layout Memory (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live)))
    (loop_frame _ _ Live)).
Qed.

Definition repeat_setup_ops :=
  [Ordinary (IMov S64 (SReg RBX) RAX);
   Ordinary (ILoad S64 (mkAddress RBP (-56)) RCX)].

Lemma loop_setup w rt hs tick pc v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick pc v ->
  (pc = 26%nat \/ pc = 41%nat) ->
  exists t, loop_arrival w rt hs (tick+2) (pc+2) t /\
    get_reg S64 R12 t = get_reg S64 R12 v.
Proof.
  intros Layout Poll Memory Seen Pc.
  assert (Range : (26 <= pc <= 69)%nat) by lia.
  assert (Decode : decoded_at repeat_byte_code pc repeat_setup_ops).
  { apply decoded_range_at. destruct Pc as [->| ->]; vm_compute; reflexivity. }
  pose proof (repeat_byte_live _ _ _ _ _ _ Layout Poll Range Seen) as Live.
  assert (Exec : exists t, advances rt hs tick pc repeat_setup_ops v t /\
    get_reg S64 R12 t = get_reg S64 R12 v).
  { unfold repeat_setup_ops. eapply advance_cons; [reflexivity|].
    eapply advance_cons.
    - cbn [audit_step step]. match goal with
      | |- context [accessible _ _ ?state] =>
          rewrite (loop_slot _ state (-56) Layout Memory
            (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))) (loop_frame _ _ Live) ltac:(lia))
      end. reflexivity.
    - eexists. now split. }
  destruct Exec as (t & Run & Count). exists t. split; [|exact Count].
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.

(** ## The two decisions

    The entry check includes a test of the write flags.
    The read check in the loop compares the address and
    the end of the word with the current bounds. We
    identify the branch destination on both outcomes. *)

Definition loop_test need := match need with Read => 43%nat | Write => 28%nat end.
Definition loop_payload need := match need with Read => 52%nat | Write => 39%nat end.
Definition loop_failure need := match need with Read => 90%nat | Write => 96%nat end.
Definition loop_check need := guard_lines repeat_byte_context None 8 need 1.

Lemma loop_decision w rt hs tick v need :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_arrival w rt hs tick (loop_test need) v ->
  exists pass k t,
    access_decision (loop_access w need) = Some pass /\
    (if pass then k = (tick + List.length (loop_check need))%nat
     else (tick < k <= tick + List.length (loop_check need))%nat) /\
    loop_arrival w rt hs k (if pass then loop_payload need else loop_failure need) t /\
    check_keeps v t.
Proof.
  intros Layout Poll Seen.
  assert (Range : (26 <= loop_test need <= 69)%nat) by (destruct need; cbn; lia).
  pose proof (repeat_byte_live _ _ _ _ _ _ Layout Poll Range Seen) as Live.
  destruct (repeat_byte_guard_pair _ _ _ _ _ _ Layout Poll Seen
    ltac:(destruct need; unfold loop_test; auto)) as [Address Base].
  pose proof (headers_at_operand _ _ _ _ _ _
    (intact_headers _ _ _ Layout (loop_intact _ _ Live))
    (entry_roots _ _ Layout RCX (or_introl eq_refl)) eq_refl eq_refl Base) as Input.
  destruct (guard_decides repeat_byte_context v _ _ _ _ None 8 need 1
    ltac:(unfold supported_check; lia) Input Address Base I) as (pass & Answer & Decision).
  assert (Here : placed_at repeat_byte_code (loop_test need) (loop_check need)).
  { rewrite <- instructions_at_spec. destruct need; vm_compute; reflexivity. }
  assert (Fail : label_pc repeat_byte_code (failure_label_aligned repeat_byte_context 8 need 1)
      = Some (loop_failure need)) by (destruct need; vm_compute; reflexivity).
  destruct (guard_arrives _ _ _ _ _ _ _ _ repeat_byte_context None 8 need 1 _ _ _
    Seen Here Decision Fail) as (k & t & Keeps & Count & At).
  exists pass,k,t. split; [exact Answer|]. split; [exact Count|]. split; [|exact Keeps].
  destruct need; exact At.
Qed.

Lemma loop_read_reached w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  loop_arrival w rt hs tick 41 v ->
  exists t, loop_arrival w rt hs (tick+11) 52 t /\ get_reg S64 R12 t = get_reg S64 R12 v.
Proof.
  intros Layout Poll Memory Grant Seen.
  destruct (loop_setup _ _ _ _ _ _ Layout Poll Memory Seen (or_intror eq_refl))
    as (u & Start & Count).
  destruct (loop_decision _ _ _ _ _ Read Layout Poll Start)
    as (pass & k & t & Answer & Length & Here & _ & _ & Kept).
  rewrite Grant in Answer. injection Answer as <-.
  change (k = (tick + 2 + 9)%nat) in Length. replace k with (tick + 11)%nat in Here by lia.
  exists t. split; [exact Here|]. rewrite <- Count. unfold get_reg.
  now rewrite Kept by discriminate.
Qed.

(** ## From the word to the byte

    Neither address calculation writes memory.
    The register holding the word still contains the
    value at the base address when the byte load starts. *)

Definition repeat_load_ops :=
  [Ordinary (ILoad S64 (mkAddress RAX 0) R10);
   Lea (mkAddress RBX 3) R11; Lea (mkAddress RBX 3) RAX].

Lemma loop_read_to_byte w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 52 v ->
  exists u, loop_arrival w rt hs (tick+3) 55 u /\
    get_reg S64 R12 u = get_reg S64 R12 v /\
    get_reg S64 R10 u = read_at S64 (bytes u) (get_reg S64 RDX (initial w)).
Proof.
  intros Layout Poll Memory Seen.
  assert (Decode : decoded_at repeat_byte_code 52 repeat_load_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (repeat_byte_live _ _ _ _ 52 _ Layout Poll ltac:(lia) Seen) as Live.
  destruct (repeat_byte_guard_pair _ _ _ _ _ _ Layout Poll Seen
    (or_intror (or_intror (or_intror eq_refl)))) as [Addr _].
  assert (Map : accessible S64 (effective_address (mkAddress RAX 0) v) v = true).
  { unfold accessible. rewrite base_operand, Addr, (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))).
    exact (loop_word _ Memory). }
  assert (Exec : exists t, advances rt hs tick 52 repeat_load_ops v t /\
      get_reg S64 R12 t = get_reg S64 R12 v /\
      get_reg S64 R10 t = read_at S64 (bytes t) (get_reg S64 RDX (initial w))).
  { unfold repeat_load_ops. eapply advance_cons; [cbn [audit_step step]; now rewrite Map|].
    eapply advance_cons; [reflexivity|]. eapply advance_cons; [reflexivity|].
    eexists. split; [reflexivity|]. split; [reflexivity|].
    rewrite !get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity. rewrite base_operand, Addr.
    rewrite wrap_small by apply read_at_range. reflexivity. }
  destruct Exec as (u & Run & More).
  exists u. split; [|exact More]. exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.

Lemma loop_byte_mapped w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  loop_arrival w rt hs tick 55 v ->
  accessible S8 (effective_address (mkAddress RAX 0) v) v = true.
Proof.
  intros Layout Poll Memory Grant Seen.
  destruct (repeat_byte_authority _ _ _ _ _ Layout Poll Seen)
    as (Live & Flight & Addr & _).
  destruct (root_payload _ _ RCX _ _ _ _ Layout (or_introl eq_refl) Grant)
    as (root & reg & _ & Found & _ & Upper & _).
  pose proof (small_objects _ _ Layout _ _ Found) as Limit.
  pose proof (get_reg_range S64 RDX (initial w)) as Bounds.
  unfold accessible. rewrite (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))).
  rewrite base_operand, Addr, Flight. unfold raw_address. rewrite Z.mod_small by lia.
  pose proof (loop_word _ Memory) as Word. unfold accessible in Word.
  rewrite all_mapped_spec in Word. apply all_mapped_spec. intros i I.
  change (0 <= i < 1) in I. rewrite <- Z.add_assoc.
  apply Word. change (0 <= 3 + i < 8). lia.
Qed.

Definition loop_word_now w v :=
  read_at S64 (bytes v) (get_reg S64 RDX (initial w)).

Theorem loop_byte_reached w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  loop_arrival w rt hs tick 41 v ->
  exists u, loop_arrival w rt hs (tick+14) 55 u /\
    get_reg S64 R12 u = get_reg S64 R12 v /\ get_reg S64 R10 u = loop_word_now w u.
Proof.
  intros Layout Poll Memory Grant Seen.
  destruct (loop_read_reached _ _ _ _ _ Layout Poll Memory Grant Seen) as (s & Read & Count).
  destruct (loop_read_to_byte _ _ _ _ _ Layout Poll Memory Read) as (u & Load & Kept & Word).
  rewrite <- Nat.add_assoc in Load. exists u. split; [exact Load|].
  split; [now rewrite Kept|exact Word].
Qed.

Definition loop_sum w v :=
  wrap S64 (loop_word_now w v +
    read_at S8 (bytes v) (raw_address (get_reg S64 RDX (initial w)) 3)).

Local Lemma loop_narrow v b :
  0 <= b < size_modulus S8 ->
  get_reg S64 R11 (set_reg S32 R11 b v) = b.
Proof.
  intro Small. unfold get_reg. rewrite regs_set_reg_32.
  unfold size_modulus in *. cbn [size_bits] in *.
  rewrite (wrap_small S32 b); [apply wrap_small|]; unfold size_modulus; cbn [size_bits]; lia.
Qed.

Definition repeat_add_ops :=
  [Ordinary (ILoadExt false S8 S32 (mkAddress RAX 0) R11);
   Ordinary (IBinary BAdd S64 (SReg R10) R11)].

Theorem loop_sum_ready w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_access w Read = Some ok ->
  loop_arrival w rt hs tick 55 v -> get_reg S64 R10 v = loop_word_now w v ->
  exists t, loop_arrival w rt hs (tick+2) 57 t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\ get_reg S64 R11 t = loop_sum w v.
Proof.
  intros Layout Poll Memory Grant Seen Word.
  assert (Decode : decoded_at repeat_byte_code 55 repeat_add_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (loop_byte_mapped _ _ _ _ _ Layout Poll Memory Grant Seen) as Map.
  destruct (repeat_byte_authority _ _ _ _ _ Layout Poll Seen) as (_ & Flight & Address & _).
  assert (Exec : exists t, advances rt hs tick 55 repeat_add_ops v t /\
      get_reg S64 R12 t = get_reg S64 R12 v /\ get_reg S64 R11 t = loop_sum w v).
  { unfold repeat_add_ops. eapply advance_cons.
    - cbn [audit_step step]. change (size_ltb S8 S32) with true. now rewrite Map.
    - eapply advance_cons; [reflexivity|].
      eexists. split; [reflexivity|]. split; [reflexivity|].
      rewrite get_reg_set_flags. cbn [binary_writes].
      rewrite get_set_reg_same by reflexivity. cbn [binary_value source_value].
      rewrite wrap_wrap. rewrite loop_narrow by apply read_at_range.
      rewrite get_set_reg_other by discriminate.
      unfold loop_sum. rewrite base_operand, Address, Flight, Word, Z.add_comm. reflexivity. }
  destruct Exec as (t & Run & Post). exists t. split; [|exact Post].
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.
