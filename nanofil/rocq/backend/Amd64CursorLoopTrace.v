(** Each event at the byte load follows a word load
    through the same pointer. We read the incoming
    machine from the trace, recover the word and show
    what the load writes to the byte destination.

    The trace can end early. We need a completed
    return only when we want to count all the visits. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopTrace Amd64LoopPredecessor
  Amd64TraceDeterminism Amd64LoopGuard Amd64LoopAttempt Amd64NativeHeap Amd64AuditWorld Amd64AuditCheck
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditDecodedRange Amd64CursorProgress
  Amd64CursorLocation Amd64CursorTransfer Amd64CursorLoop Amd64CursorLoopLocations
  Amd64CursorLoopAccess Amd64CursorLoopPoll Amd64CursorLoopVisits Amd64CursorLoopEntry
  Amd64CursorLoopReturn Amd64CursorLoopSpacing Amd64CursorLoopCount.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The word from the same iteration

    A jump lands after a label. The three instructions
    between the word and the byte leave no label at
    which another path could enter. We walk back to
    this iteration's word load. *)

Local Lemma previous_op rt hs entry code s n pc v op :
  decoded_range code pc [op] -> arrives rt hs entry code s n (S pc) v ->
  exists k u, n = S k /\ arrives rt hs entry code s k pc u /\
    audit_step rt (hs k pc) op u = Some (Continue None,v).
Proof.
  intros Dec Seen.
  destruct (decoded_range_at _ _ _ Dec 0%nat op eq_refl) as (l & At & Read).
  rewrite Nat.add_0_r in At. destruct (decoded_instruction _ _ Read) as (name & sz & args & ->).
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen At) as (k & u & -> & Prior & Step).
  exists k,u. rewrite (audit_decode_sound _ _ _ _ _ Read) in Step. auto.
Qed.

Lemma loop_current_word w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_arrival w rt hs tick 55 v ->
  get_reg S64 R10 v = loop_word_now w v /\
  exists k u, tick = (k+3)%nat /\ loop_arrival w rt hs k 52 u /\
    loop_word_now w v = loop_word_now w u /\ loop_access w Read = Some ok.
Proof.
  intros Layout Poll Seen.
  destruct (previous_op _ _ _ repeat_byte_code _ _ 54 _ (Lea (mkAddress RBX 3) RAX)
    ltac:(vm_compute; reflexivity) Seen) as (j & t & -> & Last & Three).
  destruct (previous_op _ _ _ repeat_byte_code _ _ 53 _ (Lea (mkAddress RBX 3) R11)
    ltac:(vm_compute; reflexivity) Last) as (i & s & -> & First & Two).
  destruct (previous_op _ _ _ repeat_byte_code _ _ 52 _ (Ordinary (ILoad S64 (mkAddress RAX 0) R10))
    ltac:(vm_compute; reflexivity) First) as (k & u & -> & Word & One).
  destruct (repeat_byte_guard_pair _ _ _ _ _ _ Layout Poll Word
    (or_intror (or_intror (or_intror eq_refl)))) as [Addr _].
  pose proof (repeat_byte_grant _ _ _ _ _ _ Read Layout Poll Word
    (or_intror (conj eq_refl eq_refl))) as Grant.
  cbn [audit_step step] in One,Two,Three. injection Three as <-. injection Two as <-.
  destruct (accessible _ _ _) eqn:Map in One; [|discriminate]. injection One as <-.
  split.
  - rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
    rewrite base_operand, Addr, wrap_small by apply read_at_range. reflexivity.
  - exists k,u. split; [lia|]. exact (conj Word (conj eq_refl Grant)).
Qed.

Lemma repeat_byte_value rt h v action t :
  procedure_step rt h repeat_byte_load v = Some (action,t) ->
  get_reg S64 R11 t = read_at S8 (bytes v) (get_reg S64 RAX v).
Proof.
  assert (Decode : audit_decode repeat_byte_load =
      Some (Ordinary (ILoadExt false S8 S32 (mkAddress RAX 0) R11)))
    by (vm_compute; reflexivity).
  rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step step].
  change (size_ltb S8 S32) with true. destruct (accessible _ _ _); [|discriminate].
  intro Step. injection Step as _ <-. rewrite base_operand.
  pose proof (read_at_range S8 (bytes v) (get_reg S64 RAX v)) as Small.
  unfold get_reg at 1. rewrite regs_set_reg_32.
  unfold size_modulus in Small. cbn [size_bits] in Small.
  rewrite (wrap_small S32 _); [apply wrap_small|]; unfold size_modulus; cbn [size_bits]; lia.
Qed.

(** ## Every event, including a partial trace

    The incoming state gives both the current word
    and the address of the fourth byte. The outgoing
    state gives the byte itself. The [[validator]] fact
    justifies the access with the caller's authority. *)

Definition repeat_byte_event w rt hs trace tick t :=
  let v := at_event (initial w) trace tick in
  repeat_byte_state w v /\
  get_reg S64 R10 v = loop_word_now w v /\
  get_reg S64 RAX v = raw_address (get_reg S64 RDX (initial w)) 3 /\
  get_reg S64 R11 t = read_at S8 (bytes v) (get_reg S64 RAX v) /\
  access_res (objects w) (get_reg S64 RAX v) (authority w RCX) 1 Read 1 = Some ok /\
  cursor_payload repeat_byte_bounds w rt (hs tick 55%nat) repeat_byte_load v RCX S8
    (mkAddress RAX 0) Read 1 /\
  exists k u, tick = (k+3)%nat /\ loop_arrival w rt hs k 52 u /\
    loop_word_now w v = loop_word_now w u /\ loop_access w Read = Some ok.

Theorem loop_trace_bytes w rt hs trace :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_trace rt hs repeat_byte_entry repeat_byte_code (initial w) trace ->
  forall tick t, nth_error trace tick = Some (55,t) ->
    repeat_byte_event w rt hs trace tick t.
Proof.
  intros Layout Poll Path tick t Event.
  pose proof (visit_arrives _ _ _ _ _ _ _ 55 _ Path Event) as Seen.
  destruct (loop_event_step _ _ _ _ _ _ _ 55 _ _ _ _ Path Event repeat_byte_site)
    as (action & Step).
  destruct (repeat_byte_authority _ _ _ _ _ Layout Poll Seen)
    as (Live & Flight & Address & Grant & Permission).
  destruct (loop_current_word _ _ _ _ _ Layout Poll Seen) as [Word Earlier].
  unfold repeat_byte_event. split; [exact Live|]. split; [exact Word|].
  split; [exact (eq_trans Address Flight)|].
  split; [exact (repeat_byte_value _ _ _ _ _ Step)|].
  split; [exact (proj1 Grant)|]. exact (conj Permission Earlier).
Qed.

(** ## A complete run

    The caller gives the machine a writable word and
    enough space for its frame. Under the runtime's
    promise to return from a poll, the result and the
    exact number of reads refer to the same trace. *)

Theorem loop_counted_return w rt hs :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  loop_memory w -> loop_limit w -> loop_origin rt -> loop_resumes w rt ->
  loop_access w Write = Some ok ->
  exists fuel target t trace,
    loop_return w rt hs fuel target t trace /\
    count_occ Z.eq_dec (map fst trace) 55 = Z.to_nat (requested_trips w) /\
    (forall n out, nth_error trace n = Some (55,out) ->
      repeat_byte_event w rt hs trace n out) /\
    exists n v out, nth_error trace n = Some (55,out) /\
      at_event (initial w) trace n = v /\
      get_reg S64 RDX t = wrap S64 (get_reg S64 R10 v + get_reg S64 R11 out) /\
      List.length trace = (n+14)%nat.
Proof.
  intros Layout Poll Memory Limit Origin Resume Grant.
  destruct (loop_returns _ _ hs Layout Poll Memory Limit Origin Resume Grant)
    as (fuel & target & t & trace & tick & s & u & Returned & Trip & _ & Sum & Length).
  pose proof (proj1 Returned) as Run.
  pose proof (loop_trace_bytes _ _ _ _ Layout Poll (finished_trace _ _ _ _ _ _ _ _ _ Run))
    as Events.
  destruct (instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run (proj1 (proj2 Trip))
    repeat_byte_site) as (Here & out & Last).
  exists fuel,target,t,trace. split; [exact Returned|].
  split; [exact (loop_trace_count _ _ _ _ _ _ _ Layout Poll Memory Limit Origin Resume Grant Run)|].
  split; [exact Events|]. exists (tick+14)%nat,u,out.
  split; [exact Last|]. split; [exact Here|]. split; [|lia].
  specialize (Events _ _ Last). unfold repeat_byte_event in Events. rewrite Here in Events.
  destruct Events as (_ & Word & Addr & Value & _). now rewrite Word, Value, Addr.
Qed.
