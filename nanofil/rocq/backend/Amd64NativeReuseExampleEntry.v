(** The [[check]] in [read_byte] uses an address held in a
    register and a [[lower]] word reloaded from the stack.
    We show that both words are the original arguments even
    when the caller provides arbitrary registers and memory.
    This lets us impose the mapping bound just once at entry. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64LoopAttempt Amd64LoopPredecessor Amd64LoopPointerEntry Amd64NativePolicy
  Amd64NativeHeader Amd64NativeRenew Amd64NativeTransfer Amd64RawAuthorityExamples Amd64ReuseAgreement
  Amd64ProcedureAgreement Amd64NativeReadBack Amd64NativeReuseExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Opaque emitted_byte_code.

(** ## The instructions before the check

    The stack test can stop the function. Every instruction
    that continues preserves the caller's address in RDX and
    the lower bound in RCX until the prologue saves the pair. *)

Local Definition no_reentry (l : line) :=
  match branch_target l with
  | None => true
  | Some name =>
      match label_pc emitted_byte_code name with
      | None => true
      | Some pc => Nat.ltb 16 pc
      end
  end.

Local Lemma jumps_past_check rt h u v i l target pc :
  nth_error emitted_byte_code i = Some l ->
  procedure_step rt h l u = Some (Continue (Some target),v) ->
  label_pc emitted_byte_code target = Some pc ->
  (16 < pc)%nat.
Proof.
  intros Line Step Dst.
  assert (Safe : forallb no_reentry emitted_byte_code = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) Safe _ (nth_error_In _ _ Line)) as Target.
  unfold no_reentry in Target.
  rewrite (procedure_target _ _ _ _ _ _ Step), Dst in Target.
  now apply Nat.ltb_lt.
Qed.

Local Definition slot_address s := effective_address (mkAddress RBP (-32)) s.

Local Definition stack_word s p :=
  read_at S64 (bytes s) (slot_address s) = p.

Local Definition inputs s pc t :=
  mapped t = mapped s /\
  get_reg S64 RCX t = get_reg S64 RCX s /\
  (if Nat.leb pc 11 then get_reg S64 RDX t else get_reg S64 R10 t) = get_reg S64 RDX s /\
  ((13 <= pc)%nat -> stack_word t (get_reg S64 RCX s)) /\
  ((15 <= pc)%nat -> get_reg S64 RAX t = get_reg S64 RDX s).

Local Ltac prefix_step i l u Bound Line Step :=
  let At := fresh "At" in
  assert (At : nth_error (firstn 16 emitted_byte_code) i = Some l)
    by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Bound); exact Line);
  clear Line;
  let code := eval vm_compute in (firstn 16 emitted_byte_code) in
  change (nth_error code i = Some l) in At;
  do 16 (try (destruct i as [|i]; [injection At as <- |])); try lia;
  cbn [procedure_step] in Step; try discriminate Step;
  first [
    injection Step as <-
  | unfold flow_step, check_step in Step;
    match type of Step with
    | context[decode_line ?move] =>
        let decoded := eval vm_compute in (decode_line move) in
        change (decode_line move) with decoded in Step
    end;
    cbn [step] in Step;
    destruct (accessible S64 _ u); [injection Step as <- |discriminate Step]
  | try (destruct (sized_register _ _); [|discriminate Step];
         destruct (memory_operand _); [|discriminate Step]);
    destruct (accessible _ _ _); [injection Step as <- |discriminate Step]
  | rewrite String.eqb_refl in Step;
    destruct (condition_holds _ _); [discriminate Step|injection Step as <-]
  ].

Local Lemma through_prefix rt h s u v i l :
  (i < 16)%nat ->
  nth_error emitted_byte_code i = Some l ->
  inputs s i u ->
  procedure_step rt h l u = Some (Continue None,v) ->
  inputs s (S i) v.
Proof.
  intros Bound Line (Map & Base & Address & Slot & Ptr) Step.
  prefix_step i l u Bound Line Step.
  all: cbn [Nat.leb] in Address.
  all: try solve [repeat split; [exact Map|exact Base|exact Address|lia|lia]].
  - repeat split; [exact Map|exact Base| |lia|lia].
    cbn [Nat.leb].
    rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply get_reg_range.
    exact Address.
  - repeat split; [exact Map|exact Base|exact Address| |lia].
    intros _. change (read_at S64
      (write_at S64 (bytes u) (slot_address u) (get_reg S64 RCX u)) (slot_address u) =
      get_reg S64 RCX s).
    rewrite read_write_at_same, wrap_small by apply get_reg_range. exact Base.
  - repeat split; [exact Map|exact Base|exact Address| |lia]. intros _. apply Slot. lia.
  - repeat split; [exact Map|exact Base|exact Address| |].
    + intros _. apply (Slot ltac:(lia)).
    + intros _. rewrite get_set_reg_same by reflexivity.
      rewrite wrap_small by apply get_reg_range. exact Address.
  - repeat split; [exact Map| |exact Address| |].
    + rewrite get_set_reg_same by reflexivity.
      specialize (Slot ltac:(lia)). unfold stack_word, slot_address in Slot.
      rewrite Slot. apply wrap_small, get_reg_range.
    + intros _. apply (Slot ltac:(lia)).
    + intros _. apply (Ptr ltac:(lia)).
Qed.

(** ## The stack writes in the prologue

    Saving RBP, the thread pointer and the lower word affects
    three eight-byte ranges. We use the addresses computed by
    the machine even when the caller's stack pointer wraps. *)

Definition pushed s := wrap S64 (get_reg S64 RSP s - 8).

Definition outside_word p a := a < p \/ p + 8 <= a.

Definition outside_slots s a :=
  outside_word (pushed s) a /\
  outside_word (wrap S64 (pushed s + -8)) a /\
  outside_word (wrap S64 (pushed s + -32)) a.

Local Definition frame s pc t :=
  ((pc <= 6)%nat -> get_reg S64 RSP t =
    if Nat.eqb pc 6 then pushed s else get_reg S64 RSP s) /\
  ((7 <= pc)%nat -> get_reg S64 RBP t = pushed s) /\
  forall a, outside_slots s a -> bytes t a = bytes s a.

Local Lemma through_frame rt h s u v i l :
  (i < 16)%nat ->
  nth_error emitted_byte_code i = Some l ->
  frame s i u ->
  procedure_step rt h l u = Some (Continue None,v) ->
  frame s (S i) v.
Proof.
  intros Bound Line [Sp [Bp Bytes]] Step.
  prefix_step i l u Bound Line Step.
  all: try solve [repeat split;
    [first [lia|intros _; exact (Sp ltac:(lia))]
    |first [lia|intros _; exact (Bp ltac:(lia))]
    |exact Bytes]].
  - specialize (Sp ltac:(lia)). cbn [Nat.eqb] in Sp. rewrite Sp.
    repeat split; [|lia|].
    + intros _. rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
    + intros a Away. rewrite <- (Bytes a Away).
      apply write_bytes_outside. exact (proj1 Away).
  - repeat split; [lia| |exact Bytes].
    intros _. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact (Sp ltac:(lia)).
  - repeat split; [lia|intros _; exact (Bp ltac:(lia))|].
    intros a Away. rewrite <- (Bytes a Away).
    apply write_bytes_outside. unfold effective_address.
    cbn [address_base address_displacement]. rewrite (Bp ltac:(lia)).
    exact (proj1 (proj2 Away)).
  - repeat split; [lia|intros _; exact (Bp ltac:(lia))|].
    intros a Away. rewrite <- (Bytes a Away).
    apply write_bytes_outside. unfold effective_address.
    cbn [address_base address_displacement]. rewrite (Bp ltac:(lia)).
    exact (proj2 (proj2 Away)).
Qed.

Lemma prefix_inputs rt hs s k pc t :
  arrives rt hs byte_entry emitted_byte_code s k pc t ->
  (pc <= 16)%nat -> inputs s pc t /\ frame s pc t.
Proof.
  intro Seen.
  induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Bound.
  - assert (Start : label_pc emitted_byte_code byte_entry = Some 5%nat)
      by (vm_compute; reflexivity).
    rewrite Start in Entry. injection Entry as <-.
    repeat split; try reflexivity; lia.
  - destruct (IH ltac:(lia)) as [Args Stack]. split.
    + eapply (through_prefix rt (hs n i) _ _ _ i _); [lia|exact At|exact Args|reflexivity].
    + eapply (through_frame rt (hs n i) _ _ _ i _); [lia|exact At|exact Stack|reflexivity].
  - destruct dst as [target|].
    + pose proof (jumps_past_check _ _ _ _ _ _ _ _ At Step Next). lia.
    + injection Next as <-.
      destruct (IH ltac:(lia)) as [Args Stack]. split.
      * eapply through_prefix; [lia|exact At|exact Args|exact Step].
      * eapply through_frame; [lia|exact At|exact Stack|exact Step].
Qed.

(** ## Original arguments at both accesses

    The guard preserves the argument pair. The store leaves
    the lower word in RCX and the load borrows it directly.
    Only the address changes, by the displacement of three. *)

Lemma word_arguments rt hs s j old :
  arrives rt hs byte_entry emitted_byte_code s j 27 old ->
  mapped old = mapped s /\
  get_reg S64 RCX old = get_reg S64 RCX s /\
  get_reg S64 RAX old = get_reg S64 RDX s /\
  forall a, outside_slots s a -> bytes old a = bytes s a.
Proof.
  intro Seen.
  destruct (arrival_guard _ _ _ _ _ 16 byte_context None 8 Write 1 j old
    byte_guard_placed Seen) as (_ & v & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as [_ [[Same [Mapped Keep]] _]].
  destruct (prefix_inputs _ _ _ _ _ _ At ltac:(lia))
    as [(Map & Base & _ & _ & Pointer) [_ [_ Bytes]]].
  specialize (Pointer ltac:(lia)).
  split; [now rewrite Mapped|]. unfold get_reg in *.
  rewrite (Keep RCX), (Keep RAX) by discriminate. rewrite Same. auto.
Qed.

(** ## The caller's header

    An arbitrary stack address can overlap a header. To speak
    about the bounds that existed at function entry we therefore
    ask that the three writes miss the header. The arguments and
    the current bounds need no such disjointness assumption. *)

Definition separate_header s :=
  forall d, -16 <= d < 0 ->
    outside_slots s (effective_address (mkAddress RCX d) s).

Lemma caller_header rt hs s j old :
  arrives rt hs byte_entry emitted_byte_code s j 27 old ->
  separate_header s -> header_preserved old s.
Proof.
  intros Seen Apart.
  destruct (word_arguments _ _ _ _ _ Seen) as (Map & Base & _ & Bytes).
  split; [exact (eq_sym Map)|]. intros d Range a.
  symmetry. apply Bytes. unfold a, effective_address.
  cbn [address_base address_displacement]. rewrite Base. now apply Apart.
Qed.

Lemma earlier_header old v s :
  get_reg S64 RCX v = get_reg S64 RCX old ->
  header_preserved old v -> header_preserved old s ->
  header_preserved v s.
Proof.
  intros Base [Map Keep] [Mapped Saved].
  split; [congruence|]. intros d Range a.
  unfold a, effective_address. cbn [address_base address_displacement].
  rewrite Base. transitivity (bytes old (effective_address (mkAddress RCX d) old)).
  - exact (Saved d Range).
  - exact (eq_sym (Keep d Range)).
Qed.

Definition argument_access s v off n r :=
  let p := get_reg S64 RDX s + off in
  mapped v = mapped s /\
  get_reg S64 RCX v = get_reg S64 RCX s /\
  get_reg S64 RAX v = p /\
  native_policy v None n r 1 /\
  (separate_header s ->
    header_preserved v s /\
    native_policy (set_reg S64 RAX p s) None n r 1 /\
    forall i, 0 <= i < n ->
      wrap S64 (p+i) = p+i /\
      get_reg S64 RCX s <= p+i < upper_word s).

Local Lemma argument_tests s v off n r :
  user_mapping s ->
  mapped v = mapped s ->
  get_reg S64 RCX v = get_reg S64 RCX s ->
  get_reg S64 RAX v = get_reg S64 RDX s + off ->
  native_policy v None n r 1 ->
  (separate_header s -> header_preserved v s) ->
  argument_access s v off n r.
Proof.
  intros User Map Base Addr Pass Keep. unfold argument_access.
  split; [exact Map|]. split; [exact Base|]. split; [exact Addr|].
  split; [exact Pass|]. intro Apart.
  specialize (Keep Apart). split; [exact Keep|].
  assert (Large : 16 <= get_reg S64 RCX v).
  { apply (user_header _ _ _ _ Pass). intros a Mapped. apply User. now rewrite <- Map. }
  split.
  - apply (reload_policy v _ _ _ _ _ Large); [exact Keep| |exact (eq_sym Base)|exact Pass].
    rewrite get_set_reg_same by reflexivity.
    rewrite <- Addr. apply wrap_small, get_reg_range.
  - intros i Index.
    pose proof (full_operand_bounds _ _ _ _ Pass i Index) as Bounds.
    pose proof (header_read _ _ S64 (-16) Large Keep ltac:(lia) ltac:(cbn; lia)) as Upper.
    cbn zeta in Bounds, Upper. rewrite <- Upper in Bounds.
    unfold upper_word, effective_address in *.
    cbn [address_base address_displacement] in Bounds.
    rewrite Base, Addr in Bounds. exact Bounds.
Qed.

(** Both access sites use the same incoming pair of words.
    The second access also has a witness for the earlier
    visit that provided the check. *)
Definition argument_operands code :=
  forall rt hs s k pc v l,
    user_mapping s ->
    arrives rt hs byte_entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    (pc = 27%nat /\ l = payload_store /\
      argument_access s v 0 8 Write /\
      full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Write 1) \/
    (pc = 31%nat /\ l = payload_load /\
      argument_access s v 3 1 Read /\
      full_transfer rt (hs k pc) l v v S8 (mkAddress RAX 0) Read 1 /\
      (exists j old, k = (j+3)%nat /\
        arrives rt hs byte_entry code s j 27 old /\
        native_policy old None 8 Write 1 /\ header_preserved old v) /\
      exists t, procedure_step rt (hs k pc) l v = Some (Continue None,t) /\
        get_reg S64 R10 t = 18).

Theorem byte_argument_operands : argument_operands emitted_byte_code.
Proof.
  intros rt hs s k pc v l User Seen Line Used.
  destruct (Amd64NativeReuseExample.all_byte_operands _ _ Line Used) as [[-> ->]|[-> ->]].
  - destruct (store_inputs _ _ _ _ _ _ Seen) as [Policy _].
    destruct (word_arguments _ _ _ _ _ Seen) as (Map & Base & Address & _).
    left. split; [reflexivity|]. split; [reflexivity|]. split.
    + apply argument_tests; try assumption.
      * now rewrite Z.add_0_r.
      * exact (caller_header _ _ _ _ _ Seen).
    + apply full_transfer_decoded; try reflexivity;
        [discriminate|apply Amd64NativeReuseExample.through_rax_address|exact Policy].
  - destruct (every_reused_load _ _ _ _ _ Seen)
      as [(j & old & Time & Prior & Store & After & _ & Preserved) [_ Result]].
    destruct (word_arguments _ _ _ _ _ Prior) as (Map & Base & Address & _).
    destruct After as (Lo & Addr & _ & _ & Mapped & _).
    assert (Current : user_mapping v).
    { intros a Valid. apply User. now rewrite <- Map, <- Mapped. }
    destruct (Preserved Current) as [Header Policy].
    right. split; [reflexivity|]. split; [reflexivity|]. split.
    + apply argument_tests; try assumption; try congruence.
      intro Apart. exact (earlier_header _ _ _ Lo Header (caller_header _ _ _ _ _ Prior Apart)).
    + split.
      * apply full_transfer_decoded; try reflexivity;
          [apply Amd64NativeReuseExample.through_rax_address|exact Policy].
      * split; [|exact Result]. exists j,old.
        exact (conj Time (conj Prior (conj Store Header))).
Qed.

Theorem compiled_byte_arguments :
  exists ps outputs code,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    Validate.valid byte_module = Some true /\
    argument_operands code.
Proof.
  destruct byte_piece as (ps & outputs & pl & code & Entry & All & First & Final &
    Valid & Lower & Emit).
  exists ps,outputs,code. split; [exact Entry|]. split; [exact All|].
  split; [exact First|]. split; [exact Final|]. split; [exact Valid|].
  rewrite (Amd64RawAuthorityExamples.concrete_piece pl code Lower Emit).
  exact byte_argument_operands.
Qed.
