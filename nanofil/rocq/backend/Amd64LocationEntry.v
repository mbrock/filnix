(** We run the prologue of the byte load procedure.
    The caller maps the stack frame and the thread record.
    The limit in the record leaves room for the frame.

    The first store saves the caller's frame pointer.
    Separation of the stack and thread record ensures that
    the limit still has its original value at the comparison.
    The spill and reload then reach the first bounds check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditDecodedRange
  Amd64AuditCheck Amd64ByteFamily
  Amd64LocationByte Amd64LocationPermission Amd64LocationDecision.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller's memory

    The incoming stack pointer names the return word.
    The frame extends downwards from that pointer.
    The first word of the thread record gives the limit. *)

(** The prologue reserves all but sixteen bytes of the frame.
    The caller maps the whole region, including the return
    address. The stack limit applies to the reserved part. *)

Record frame_ready depth w : Prop := {
  stack_present : forall x, sp w - depth <= x < sp w + 8 -> mapped (initial w) x = true;
  thread_present : forall x, thread w <= x < thread w + 24 -> mapped (initial w) x = true;
  limit_below : read_at S64 (bytes (initial w)) (thread w) < sp w - depth + 16
}.

Record byte_ready w : Prop := {
  byte_stack : forall x, sp w - 72 <= x < sp w + 8 -> mapped (initial w) x = true;
  byte_thread : forall x, thread w <= x < thread w + 24 -> mapped (initial w) x = true;
  byte_limit : read_at S64 (bytes (initial w)) (thread w) < sp w - 56
}.

Lemma byte_frame_ready w : byte_ready w -> frame_ready 72 w.
Proof.
  intros [Stack Thread Limit]. split; [exact Stack|exact Thread|].
  replace (sp w - 72 + 16) with (sp w - 56) by lia. exact Limit.
Qed.

Lemma stack_word_mapped depth w s p :
  frame_ready depth w -> mapped s = mapped (initial w) ->
  sp w - depth <= p -> p <= sp w -> accessible S64 p s = true.
Proof.
  intros Ready Map Lo Hi. unfold accessible. rewrite Map.
  apply all_mapped_spec. intros i Range. change (0 <= i < 8) in Range.
  apply (stack_present _ _ Ready). lia.
Qed.

Lemma frame_mapped w s p :
  byte_ready w -> mapped s = mapped (initial w) ->
  sp w - 72 <= p -> p <= sp w -> accessible S64 p s = true.
Proof.
  intro Ready. exact (stack_word_mapped _ _ _ _ (byte_frame_ready _ Ready)).
Qed.

Lemma thread_mapped w s p :
  byte_ready w -> mapped s = mapped (initial w) ->
  thread w <= p -> p <= thread w + 16 -> accessible S64 p s = true.
Proof.
  intros Ready Map Lo Hi. unfold accessible. rewrite Map.
  apply all_mapped_spec. intros i Range. change (0 <= i < 8) in Range.
  apply (byte_thread _ Ready). lia.
Qed.


(** ## Following the decoded instructions

    A straight run consumes one flag choice at each
    step. We record the successive states and then lift
    the run to the program counter in the entire file. *)

Fixpoint advances rt (hs : nat -> nat -> havoc) tick pc ops v t : Prop :=
  match ops with
  | [] => t = v
  | op :: rest => exists u,
      audit_step rt (hs tick pc) op v = Some (Continue None,u) /\
      advances rt hs (S tick) (S pc) rest u t
  end.

Theorem decoded_progress rt hs entry code s tick pc ops v t :
  decoded_at code pc ops ->
  arrives rt hs entry code s tick pc v ->
  advances rt hs tick pc ops v t ->
  arrives rt hs entry code s (tick + List.length ops) (pc + List.length ops) t.
Proof.
  revert tick pc v. induction ops as [|op ops IH]; intros tick pc v Decode Seen Path.
  - cbn [advances] in Path. subst t. now rewrite !Nat.add_0_r.
  - destruct Path as (u & Step & Rest).
    destruct (Decode 0%nat op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
    destruct (decoded_instruction _ _ Read) as (name & suffix & args & ->).
    cbn [List.length]. rewrite !Nat.add_succ_r, <- !Nat.add_succ_l.
    refine (IH _ _ _ (decoded_tail _ _ _ _ Decode) _ Rest).
    refine (ArriveNext _ _ _ _ _ _ _ _ _ _ _ None _ _ Seen At _ eq_refl).
    now rewrite (audit_decode_sound _ _ _ _ _ Read).
Qed.

Definition byte_prologue_ops :=
  [Push; Ordinary (IMov S64 (SReg RSP) RBP);
   Ordinary (IBinary BSub S64 (SImm 48) RSP);
   CompareStack RSP (mkAddress RDI 0); Overflow;
   Ordinary (IStore S64 RDI (mkAddress RBP (-8)));
   Ordinary (IMov S64 (SReg RDX) R10);
   Ordinary (IStore S64 RCX (mkAddress RBP (-32)))].

Definition byte_setup_ops :=
  [Ordinary (IMov S64 (SReg R10) RAX);
   Ordinary (ILoad S64 (mkAddress RBP (-32)) RCX)].

Lemma byte_prefix form d :
  let code := byte_template form d in
  0 <= d < 8 -> label_pc code byte_entry = Some 5%nat /\
  decoded_at code 5 byte_prologue_ops /\
  nth_error code 13 = Some (Label (LSym ".Lread_byte.entry")) /\
  decoded_at code 14 byte_setup_ops.
Proof.
  intros code Range.
  assert (Check : label_pc code byte_entry = Some 5%nat /\
    decoded_range code 5 byte_prologue_ops /\
    nth_error code 13 = Some (Label (LSym ".Lread_byte.entry")) /\
    decoded_range code 14 byte_setup_ops).
  { subst code. destruct form as [i|i]; each_byte d Range; vm_compute; now repeat split. }
  destruct Check as (Entry & Prologue & LabelAt & Setup).
  exact (conj Entry (conj (decoded_range_at _ _ _ Prologue)
    (conj LabelAt (decoded_range_at _ _ _ Setup)))).
Qed.

(** ## The stack comparison

    The comparison uses the first thread word after
    the push. We show that this word stayed intact
    and that the subtraction did not wrap. *)

Lemma byte_stack_range w :
  well_placed byte_bounds w -> 72 <= sp w /\ sp w + 8 <= size_modulus S64.
Proof.
  intro Layout. split; [exact (proj2 (stack_extent _ _ Layout))|exact (stack_top _ _ Layout)].
Qed.

Lemma limit_saved a w :
  well_placed a w -> frame_ready (stack_depth a) w ->
  read_at S64 (write_at S64 (bytes (initial w)) (sp w - 8)
    (get_reg S64 RBP (initial w))) (thread w) < sp w - stack_depth a + 16.
Proof.
  intros Layout Ready. rewrite read_write_at_apart; [exact (limit_below _ _ Ready)|].
  pose proof (distinct_areas _ _ Layout) as Apart.
  pose proof (stack_extent _ _ Layout).
  change (Z.of_nat (size_bytes S64)) with 8. lia.
Qed.

Definition byte_frame w v :=
  mapped v = mapped (initial w) /\ get_reg S64 RBP v = sp w - 8.

Lemma frame_slot_mapped w s off :
  well_placed byte_bounds w -> byte_ready w -> byte_frame w s ->
  -64 <= off <= 0 ->
  accessible S64 (effective_address (mkAddress RBP off) s) s = true.
Proof.
  intros Layout Ready (Map & BP) Offset. destruct (byte_stack_range _ Layout).
  unfold effective_address. cbn [address_base address_displacement].
  rewrite BP, wrap_small by lia. apply (frame_mapped _ _ _ Ready Map); lia.
Qed.

Lemma below_limit rt h s :
  read_at S64 (bytes s) (effective_address (mkAddress RDI 0) s) < get_reg S64 RSP s ->
  accessible S64 (effective_address (mkAddress RDI 0) s) s = true ->
  exists t, audit_step rt h (CompareStack RSP (mkAddress RDI 0)) s = Some (Continue None,t) /\
    (forall h', audit_step rt h' Overflow t = Some (Continue None,t)) /\
    mapped t = mapped s /\ get_reg S64 RBP t = get_reg S64 RBP s.
Proof.
  intros Less Valid. cbn [audit_step CompareStack compare_size compare_flags]. rewrite Valid.
  eexists. split; [reflexivity|]. split; [|now split].
  intro h'. cbn [condition_holds].
  cbn [flags set_flags binary_flags arith_flags].
  rewrite (proj2 (Z.ltb_lt _ _) Less). reflexivity.
Qed.


(** ## Saving both arguments

    The procedure saves the thread pointer before
    moving the pointer address to its register.
    It saves the lower word in a separate frame slot.
    Both stores finish before the first block label. *)

Lemma advance_cons rt hs tick pc op ops s u (P : machine -> Prop) :
  audit_step rt (hs tick pc) op s = Some (Continue None,u) ->
  (exists t, advances rt hs (S tick) (S pc) ops u t /\ P t) ->
  exists t, advances rt hs tick pc (op :: ops) s t /\ P t.
Proof.
  intros Step (t & Path & Post). exists t. split; [now exists u|exact Post].
Qed.

(** The subtraction leaves two machine words below
    the current stack pointer. The push already took
    one word, so the immediate is the total depth
    minus three words. *)

Definition enter_frame_ops depth :=
  [Push; Ordinary (IMov S64 (SReg RSP) RBP);
   Ordinary (IBinary BSub S64 (SImm (depth - 24)) RSP);
   CompareStack RSP (mkAddress RDI 0); Overflow].

Theorem enter_frame_runs a w rt hs pc :
  well_placed a w -> frame_ready (stack_depth a) w -> 24 <= stack_depth a ->
  exists v, advances rt hs 0 pc (enter_frame_ops (stack_depth a)) (initial w) v /\
    byte_frame w v.
Proof.
  intros Layout Ready Depth.
  pose proof (proj2 (stack_extent _ _ Layout)) as Lo.
  pose proof (stack_top _ _ Layout) as Hi.
  assert (PushOk : accessible S64 (wrap S64 (get_reg S64 RSP (initial w) - 8)) (initial w) = true).
  { fold (sp w). rewrite wrap_small by lia. apply (stack_word_mapped _ _ _ _ Ready eq_refl); lia. }
  unfold enter_frame_ops.
  eapply advance_cons; [cbn [audit_step]; rewrite PushOk; reflexivity|].
  eapply advance_cons; [reflexivity|].
  eapply advance_cons; [reflexivity|].

  match goal with
  | |- exists t, advances _ _ _ _ _ ?state t /\ _ => set (u := state)
  end.
  assert (BP : get_reg S64 RBP u = sp w - 8).
  { unfold u. cbn [binary_writes source_value]. rewrite get_reg_set_flags.
    rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity.
    fold (sp w). repeat rewrite wrap_wrap. apply wrap_small. lia. }
  assert (SP : get_reg S64 RSP u = sp w - stack_depth a + 16).
  { unfold u. cbn [binary_writes source_value binary_value]. rewrite get_reg_set_flags.
    rewrite get_set_reg_same by reflexivity.
    rewrite get_set_reg_other by discriminate.
    rewrite get_set_reg_same by reflexivity.
    fold (sp w). repeat rewrite wrap_wrap.
    rewrite (wrap_small S64 (stack_depth a - 24)) by lia.
    rewrite (wrap_small S64 (sp w - 8)), wrap_small by lia. lia. }
  assert (Base : effective_address (mkAddress RDI 0) u = thread w).
  { change (wrap S64 (thread w + 0) = thread w).
    rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  assert (Limit : read_at S64 (bytes u) (effective_address (mkAddress RDI 0) u) <
                  get_reg S64 RSP u).
  { rewrite SP, Base. change (read_at S64 (write_at S64 (bytes (initial w))
      (wrap S64 (sp w - 8)) (get_reg S64 RBP (initial w))) (thread w) < sp w - stack_depth a + 16).
    rewrite wrap_small by lia. exact (limit_saved _ _ Layout Ready). }
  assert (Map : accessible S64 (effective_address (mkAddress RDI 0) u) u = true).
  { rewrite Base. unfold accessible.
    apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    apply (thread_present _ _ Ready). lia. }
  destruct (below_limit rt (hs 3%nat (S (S (S pc)))) _ Limit Map)
    as (v & Compare & ContinueAt & Kept & Same).
  eapply advance_cons; [exact Compare|]. eapply advance_cons; [apply ContinueAt|].

  eexists. split; [reflexivity|]. split; [exact Kept|now rewrite Same].
Qed.

Lemma advance_prefix rt hs tick pc ops v u more (P : machine -> Prop) :
  advances rt hs tick pc ops v u ->
  (exists t, advances rt hs (tick + List.length ops) (pc + List.length ops) more u t /\ P t) ->
  exists t, advances rt hs tick pc (ops ++ more) v t /\ P t.
Proof.
  revert tick pc v. induction ops as [|op ops IH]; intros tick pc v Path Rest.
  - cbn [advances] in Path. subst u.
    cbn [List.length] in Rest. now rewrite !Nat.add_0_r in Rest.
  - destruct Path as (x & Step & Tail).
    cbn [List.length] in Rest. rewrite !Nat.add_succ_r, <- !Nat.add_succ_l in Rest.
    exact (advance_cons _ _ _ _ _ _ _ _ _ Step (IH _ _ _ Tail Rest)).
Qed.

Theorem byte_prologue_runs w rt hs :
  well_placed byte_bounds w -> byte_ready w ->
  exists v, advances rt hs 0 5 byte_prologue_ops (initial w) v /\ byte_frame w v.
Proof.
  intros Layout Ready.
  destruct (enter_frame_runs _ _ rt hs 5 Layout (byte_frame_ready _ Ready) ltac:(vm_compute; congruence))
    as (v & Start & Frame).
  refine (advance_prefix _ _ _ _ _ _ _
    [Ordinary (IStore S64 RDI (mkAddress RBP (-8)));
     Ordinary (IMov S64 (SReg RDX) R10);
     Ordinary (IStore S64 RCX (mkAddress RBP (-32)))] (byte_frame w) Start _).
  eapply advance_cons; [cbn [audit_step step];
    rewrite (frame_slot_mapped _ _ (-8) Layout Ready Frame ltac:(lia)); reflexivity|].
  eapply advance_cons; [reflexivity|].
  eapply advance_cons.
  - cbn [audit_step step].
    match goal with
    | |- context [accessible _ _ ?state] =>
        rewrite (frame_slot_mapped _ state (-32) Layout Ready Frame ltac:(lia))
    end. reflexivity.
  - eexists. split; [reflexivity|exact Frame].
Qed.

Lemma byte_setup_runs w v rt hs :
  well_placed byte_bounds w -> byte_ready w -> byte_frame w v ->
  exists t, advances rt hs 8 14 byte_setup_ops v t.
Proof.
  intros Layout Ready Frame.
  eexists. cbn [advances byte_setup_ops].
  eexists. split; [reflexivity|].
  eexists. split; [|reflexivity].
  cbn [audit_step step].
  match goal with
  | |- context [accessible _ _ ?state] =>
      rewrite (frame_slot_mapped _ state (-32) Layout Ready Frame ltac:(lia))
  end. reflexivity.
Qed.

Theorem byte_guard_reached n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> byte_ready w ->
  exists t, arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) 10 16 t.
Proof.
  intros Range Layout Ready.
  destruct (byte_prefix (choose_store n) _ Range) as (Entry & Prologue & LabelAt & Setup).
  destruct (byte_prologue_runs _ rt hs Layout Ready) as (v & Path & Frame).
  destruct (byte_setup_runs _ _ rt hs Layout Ready Frame) as (t & Run).
  pose proof (ArriveEntry rt hs _ _ (initial w) _ Entry) as First.
  pose proof (decoded_progress _ _ _ _ _ _ _ _ _ _ Prologue First Path) as Saved.
  pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Saved LabelAt) as Start.
  exists t. exact (decoded_progress _ _ _ _ _ _ _ _ _ _ Setup Start Run).
Qed.

(** ## The outcome from entry

    We compose the prologue with the guard. Reaching
    the store does not require the payload itself to be
    mapped. Its mapping decides whether the store can
    finish. *)

Theorem byte_store_reached n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  exists tick v, arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
    tick (byte_store_pc (choose_store n)) v.
Proof.
  intros Range Layout Poll Ready Pass.
  destruct (byte_guard_reached n _ _ rt hs Range Layout Ready) as (u & Seen).
  destruct (byte_branch _ _ _ _ _ _ _ Range Layout Poll Seen)
    as (test & tick & v & Answer & _ & Last).
  change (argument_result w = Some ok) in Pass.
  rewrite Pass in Answer. injection Answer as <-. now exists tick,v.
Qed.

Theorem byte_failure_reached n d w rt hs reason :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_result w = Some (RTrap reason) ->
  exists tick v, arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
    tick (byte_failure_pc (choose_store n)) v.
Proof.
  intros Range Layout Poll Ready Trap.
  destruct (byte_guard_reached n _ _ rt hs Range Layout Ready) as (u & Seen).
  destruct (byte_branch _ _ _ _ _ _ _ Range Layout Poll Seen)
    as (test & tick & v & Answer & _ & Last).
  rewrite Trap in Answer. injection Answer as <-. now exists tick,v.
Qed.
