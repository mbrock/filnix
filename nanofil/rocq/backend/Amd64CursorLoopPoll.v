(** After it computes the sum, the loop decrements
    the counter. Zero selects the exit. Every other
    value selects the back edge and the poll.

    We follow the actual test of the thread byte.
    The fast path skips the helper. The slow path
    needs two symbols and a returning call. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64Poll Amd64NativeHeap Amd64AuditWorld Amd64AuditCheck Amd64AuditABIRun
  Amd64AuditRegisters Amd64AuditTransfer Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditDecodedRange Amd64LocationEntry Amd64CursorLoop Amd64CursorLoopLocations
  Amd64CursorLoopAccess.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The counter branch

    The decrement uses a 64-bit address calculation.
    The comparison sets the zero flag from that word.
    Undefined flags cannot affect this decision. *)

Lemma decoded_successor rt hs entry code s tick pc v op dst t next :
  arrives rt hs entry code s tick pc v -> decoded_range code pc [op] ->
  audit_step rt (hs tick pc) op v = Some (Continue dst,t) ->
  next_pc code pc dst = Some next ->
  arrives rt hs entry code s (S tick) next t.
Proof.
  intros Seen Dec Step To.
  destruct (decoded_range_at _ _ _ Dec 0%nat op eq_refl) as (l & At & Read).
  rewrite Nat.add_0_r in At. destruct (decoded_instruction _ _ Read) as (name & sz & args & ->).
  refine (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen At _ To).
  now rewrite (audit_decode_sound _ _ _ _ _ Read).
Qed.

Lemma loop_if_zero w rt hs tick pc v label dest :
  loop_arrival w rt hs tick pc v ->
  decoded_range repeat_byte_code pc [Jump (Some CondE) label] ->
  label_pc repeat_byte_code label = Some dest ->
  loop_arrival w rt hs (S tick) (if flags v ZF then dest else S pc) v.
Proof.
  intros Seen Code Target.
  refine (decoded_successor _ _ _ _ _ _ _ _ _ (if flags v ZF then Some label else None)
    _ _ Seen Code eq_refl _).
  destruct (flags v ZF); [exact Target|reflexivity].
Qed.

Definition repeat_count_ops :=
  [Lea (mkAddress R12 (-1)) R10; Ordinary (IBinary BCmp S64 (SImm 0) R10)].

Definition loop_decrement v := wrap S64 (get_reg S64 R12 v - 1).

Lemma compare_zero v h :
  let z := get_reg S64 R10 v in
  flags (set_flags h (binary_flags BCmp S64 z (wrap S64 0)) v) ZF = (z =? 0).
Proof.
  intro z. change ((wrap S64 (z - 0) =? 0) = (z =? 0)).
  rewrite Z.sub_0_r, wrap_small by apply get_reg_range. reflexivity.
Qed.

Lemma loop_count_branch w rt hs tick v :
  loop_arrival w rt hs tick 57 v ->
  exists t, loop_arrival w rt hs (tick+3) (if loop_decrement v =? 0 then 71%nat else 60%nat) t /\
    get_reg S64 R10 t = loop_decrement v /\ get_reg S64 R11 t = get_reg S64 R11 v.
Proof.
  intro Seen.
  assert (Decode : decoded_at repeat_byte_code 57 repeat_count_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  assert (Exec : exists t, advances rt hs tick 57 repeat_count_ops v t /\
      flags t ZF = (loop_decrement v =? 0) /\
      get_reg S64 R10 t = loop_decrement v /\ get_reg S64 R11 t = get_reg S64 R11 v).
  { unfold repeat_count_ops. eapply advance_cons; [reflexivity|].
    eapply advance_cons; [reflexivity|].
    eexists. split; [reflexivity|].
    assert (Dec : get_reg S64 R10
      (set_reg S64 R10 (effective_address (mkAddress R12 (-1)) v) v) = loop_decrement v).
    { rewrite get_set_reg_same by reflexivity. unfold effective_address. now rewrite wrap_wrap. }
    split; [|exact (conj Dec eq_refl)].
    rewrite <- Dec. apply compare_zero. }
  destruct Exec as (t & Run & Zero & Result).
  pose proof (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run) as Test.
  assert (Edge : loop_arrival w rt hs (S (tick+2)) (if flags t ZF then 71%nat else 60%nat) t).
  { apply (loop_if_zero _ _ _ _ 59 _ ".Lread_repeat.exit" 71 Test);
      vm_compute; reflexivity. }
  rewrite Zero in Edge. exists t. split; [|exact Result].
  replace (tick+3)%nat with (S (tick+2)) by lia. exact Edge.
Qed.

(** ## The poll test

    The branch falls through when a request bit is set.
    The code has already copied the decremented count
    into a saved register before it tests those bits. *)

Definition repeat_poll_ops :=
  [Ordinary (IMov S64 (SReg R10) R12);
   Ordinary (ILoad S64 (mkAddress RBP (-16)) RDI)].

Lemma loop_poll_test w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 60 v ->
  exists t, loop_arrival w rt hs (tick+2) 62 t /\
    get_reg S64 R12 t = get_reg S64 R10 v /\ bytes t = bytes v.
Proof.
  intros Layout Poll Memory Seen.
  assert (Decode : decoded_at repeat_byte_code 60 repeat_poll_ops)
    by (apply decoded_range_at; vm_compute; reflexivity).
  pose proof (repeat_byte_live _ _ _ _ 60 _ Layout Poll ltac:(lia) Seen) as Live.
  assert (Exec : exists t, advances rt hs tick 60 repeat_poll_ops v t /\
      get_reg S64 R12 t = get_reg S64 R10 v /\ bytes t = bytes v).
  { unfold repeat_poll_ops. eapply advance_cons; [reflexivity|].
    eapply advance_cons.
    - cbn [audit_step step]. match goal with
      | |- context [accessible _ _ ?state] =>
          rewrite (loop_slot _ state (-16) Layout Memory
            (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))) (loop_frame _ _ Live) ltac:(lia))
      end. reflexivity.
    - eexists. split; [reflexivity|]. split; [|reflexivity].
      rewrite get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. }
  destruct Exec as (t & Run & Post). exists t. split; [|exact Post].
  exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Decode Seen Run).
Qed.

Lemma loop_poll_branch w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_arrival w rt hs tick 60 v ->
  exists u, loop_arrival w rt hs (tick+4)
    (if poll_clear v (thread w) then 69%nat else 64%nat) u /\
    get_reg S64 R12 u = get_reg S64 R10 v.
Proof.
  intros Layout Poll Memory Seen.
  destruct (loop_poll_test _ _ _ _ _ Layout Poll Memory Seen) as (t & Start & Count & Bytes).
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ RDI RDI Layout Poll Start
    ltac:(vm_compute; reflexivity)) as Thread.
  pose proof (repeat_byte_live _ _ _ _ 62 _ Layout Poll ltac:(lia) Start) as Live.
  assert (Addr : effective_address (mkAddress RDI 8) t = thread w + 8).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Thread.
    apply wrap_small. pose proof (thread_top _ _ Layout).
    pose proof (get_reg_range S64 RDI (initial w)). unfold thread in *. lia. }
  assert (Valid : accessible S8 (thread w + 8) t = true).
  { unfold accessible. rewrite (proj1 (keep_headers _ _ _ _ (loop_intact _ _ Live))).
    apply all_mapped_spec. intros i I. change (0 <= i < 1) in I.
    apply (loop_thread _ Memory). lia. }
  set (u := set_flags (hs (tick+2)%nat 62%nat)
    (binary_flags BTest S8 (read_at S8 (bytes t) (thread w + 8)) 14) t).
  assert (Test : loop_arrival w rt hs (S (tick+2)) 63 u).
  { refine (decoded_successor _ _ _ _ _ _ _ _ (TestByte 14 (mkAddress RDI 8)) None _ _
      Start _ _ eq_refl).
    - vm_compute. reflexivity.
    - cbn [audit_step]. now rewrite Addr, Valid. }
  pose proof (loop_if_zero _ _ _ _ 63 _ ".Lread_repeat.body..t.poll" 69 Test
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as Branch.
  assert (Clear : flags u ZF = poll_clear v (thread w)).
  { unfold u. rewrite Bytes. reflexivity. }
  rewrite Clear in Branch. exists u. split; [|exact Count].
  replace (tick+4)%nat with (S (S (tick+2))) by lia. exact Branch.
Qed.

(** ## A returning helper

    A memory safety contract need not promise progress.
    We separately specify the two symbol lookups and
    the existence of a result for a call with the given
    thread and location. The contents of the writable
    payload do not appear in this contract. *)

Definition loop_origin rt :=
  exists origin, symbol_address rt ".Lread_repeat..origin_c" = Some origin.

Definition loop_resumes w rt :=
  exists location, symbol_address rt ".Lread_repeat..origin_n" = Some location /\
    forall v, repeat_byte_state w v ->
      get_reg S64 RDI v = thread w -> get_reg S64 RSI v = wrap S64 location ->
      exists t, call_helper rt poll_helper v = Some t.

Theorem loop_helper_keeps w rt hs tick v t :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_arrival w rt hs tick 65 v -> call_helper rt poll_helper v = Some t ->
  loop_arrival w rt hs (S tick) 66 t /\ repeat_byte_state w t /\
  get_reg S64 R12 t = get_reg S64 R12 v /\
  same_headers (objects w) v t /\
  read_at S64 (bytes t) (get_reg S64 RBP t - 56) =
    read_at S64 (bytes v) (get_reg S64 RBP v - 56).
Proof.
  intros Layout Poll Seen Call.
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ RDI RDI Layout Poll Seen
    ltac:(vm_compute; reflexivity)) as Thread.
  destruct (Poll v t Thread Call) as (Kept & Safe & _).
  assert (Next : loop_arrival w rt hs (S tick) 66 t).
  { refine (decoded_successor _ _ _ _ _ _ _ _ (Invoke poll_helper) None _ _ Seen _ _ eq_refl).
    - vm_compute. reflexivity.
    - cbn [audit_step]. now rewrite Call. }
  pose proof (repeat_byte_live _ _ _ _ 65 _ Layout Poll ltac:(lia) Seen) as Before.
  pose proof (repeat_byte_live _ _ _ _ 66 _ Layout Poll ltac:(lia) Next) as After.
  split; [exact Next|]. split; [exact After|]. split.
  - apply Kept. cbn [caller_saved In]. intuition discriminate.
  - split; [exact (keep_headers _ _ _ _ Safe)|].
    now rewrite (loop_lower _ _ Before), (loop_lower _ _ After).
Qed.

Lemma loop_slow w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt ->
  loop_arrival w rt hs tick 64 v ->
  exists t, loop_arrival w rt hs (tick+4) 69 t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    exists x y, loop_arrival w rt hs (S tick) 65 x /\ call_helper rt poll_helper x = Some y /\
      same_headers (objects w) x y.
Proof.
  intros Layout Poll Memory (origin & Linked) (location & Site & Resume) Seen.
  set (x := set_reg S64 RSI location v).
  assert (Enter : loop_arrival w rt hs (S tick) 65 x).
  { refine (decoded_successor _ _ _ _ _ _ _ _ (Rip ".Lread_repeat..origin_n" RSI)
      None _ _ Seen _ _ eq_refl).
    - vm_compute. reflexivity.
    - cbn [audit_step]. now rewrite Site. }
  pose proof (repeat_byte_live _ _ _ _ 65 _ Layout Poll ltac:(lia) Enter) as Before.
  pose proof (repeat_byte_input_reg _ _ _ _ _ _ RDI RDI Layout Poll Enter
    ltac:(vm_compute; reflexivity)) as Thread.
  destruct (Resume x Before Thread (get_set_reg_same S64 S64 RSI location v ltac:(lia)))
    as (y & Call).
  destruct (loop_helper_keeps _ _ _ _ _ _ Layout Poll Enter Call)
    as (Return & Live & Count & Headers & _).
  set (u := set_reg S64 RAX origin y).
  assert (Restore : loop_arrival w rt hs (S (S (S tick))) 67 u).
  { refine (decoded_successor _ _ _ _ _ _ _ _ (Rip ".Lread_repeat..origin_c" RAX)
      None _ _ Return _ _ eq_refl).
    - vm_compute. reflexivity.
    - cbn [audit_step]. now rewrite Linked. }
  pose proof (repeat_byte_live _ _ _ _ 67 _ Layout Poll ltac:(lia) Restore) as Saved.
  assert (Store : exists t, loop_arrival w rt hs (S (S (S (S tick)))) 68 t /\
      get_reg S64 R12 t = get_reg S64 R12 y).
  { eexists. split.
    - refine (decoded_successor _ _ _ _ _ _ _ _ (Ordinary (IStore S64 RAX (mkAddress RBP (-64))))
        None _ _ Restore _ _ eq_refl).
      + vm_compute. reflexivity.
      + cbn [audit_step step]. rewrite (loop_live_slot _ _ (-64) Layout Memory Saved ltac:(lia)).
        reflexivity.
    - reflexivity. }
  destruct Store as (t & At & Kept). exists t. split.
  - replace (tick+4)%nat with (S (S (S (S tick)))) by lia.
    eapply ArriveLabel with (name := ".Lread_repeat.body..t.poll"); [exact At|]. vm_compute. reflexivity.
  - split; [now rewrite Kept, Count|]. exists x,y. auto.
Qed.

(** ## Rejoining the body

    The fast path takes five instructions to return to
    the first setup move. The slow path adds four more.
    Both paths restore the same lower word and preserve
    every object header, even if a poll changes the word
    that the next iteration will read. *)

Lemma loop_join w v t :
  repeat_byte_state w v -> repeat_byte_state w t ->
  same_headers (objects w) v t /\
  get_reg S64 RBX t = get_reg S64 RBX v /\
  read_at S64 (bytes t) (get_reg S64 RBP t - 56) =
    read_at S64 (bytes v) (get_reg S64 RBP v - 56).
Proof.
  intros Before After. split.
  - destruct (keep_headers _ _ _ _ (loop_intact _ _ Before)) as [Map Headers].
    destruct (keep_headers _ _ _ _ (loop_intact _ _ After)) as [Map' Headers'].
    split; [congruence|]. intros base reg Region x Range.
    now rewrite (Headers _ _ Region x Range), (Headers' _ _ Region x Range).
  - split.
    + now rewrite (loop_address _ _ Before), (loop_address _ _ After).
    + now rewrite (loop_lower _ _ Before), (loop_lower _ _ After).
Qed.

Lemma loop_jump_back w rt hs tick v :
  loop_arrival w rt hs tick 69 v -> loop_arrival w rt hs (S tick) 41 v.
Proof.
  intro Seen. refine (decoded_successor _ _ _ _ _ _ _ _ (Jump None ".Lread_repeat.body")
    (Some ".Lread_repeat.body") _ _ Seen _ eq_refl _); vm_compute; reflexivity.
Qed.

Definition poll_steps w v :=
  if poll_clear v (thread w) then 5%nat else 9%nat.

Theorem loop_backedge w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_origin rt -> loop_resumes w rt ->
  loop_arrival w rt hs tick 60 v ->
  exists t, loop_arrival w rt hs (tick+poll_steps w v) 41 t /\
    get_reg S64 R12 t = get_reg S64 R10 v /\
    repeat_byte_state w t /\ same_headers (objects w) v t /\
    (poll_clear v (thread w) = false ->
      exists x y, loop_arrival w rt hs (tick+5) 65 x /\ call_helper rt poll_helper x = Some y /\
        same_headers (objects w) x y).
Proof.
  intros Layout Poll Memory Linked Resume Seen.
  destruct (loop_poll_branch _ _ _ _ _ Layout Poll Memory Seen) as (u & Branch & Count).
  pose proof (repeat_byte_live _ _ _ _ 60 _ Layout Poll ltac:(lia) Seen) as Before.
  unfold poll_steps. destruct (poll_clear v (thread w)) eqn:Clear.
  - pose proof (loop_jump_back _ _ _ _ _ Branch) as Next.
    pose proof (repeat_byte_live _ _ _ _ 41 _ Layout Poll ltac:(lia) Next) as After.
    exists u. split; [replace (tick+5)%nat with (S (tick+4)) by lia; exact Next|].
    split; [exact Count|]. split; [exact After|].
    split; [exact (proj1 (loop_join _ _ _ Before After))|discriminate].
  - destruct (loop_slow _ _ _ _ _ Layout Poll Memory Linked Resume Branch)
      as (t & Done & Kept & Call).
    pose proof (loop_jump_back _ _ _ _ _ Done) as Next.
    pose proof (repeat_byte_live _ _ _ _ 41 _ Layout Poll ltac:(lia) Next) as After.
    exists t. split; [replace (tick+9)%nat with (S (tick+4+4)) by lia; exact Next|].
    split; [now rewrite Kept|]. split; [exact After|].
    split; [exact (proj1 (loop_join _ _ _ Before After))|].
    intros _. replace (tick+5)%nat with (S (tick+4)) by lia. exact Call.
Qed.
