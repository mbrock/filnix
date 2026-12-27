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
  Amd64ProcedureAgreement Amd64NativeReadBack Amd64NativeReuseExample Amd64NativeEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Opaque emitted_byte_code.

(** ## The instructions before the check

    The stack test can stop the function. Every instruction
    that continues preserves the caller's address in RDX and
    the lower bound in RCX until the prologue saves the pair. *)

Definition byte_layout := entry_layout_of 48 (-8) (-32) ".Lread_byte.entry".

Lemma byte_prologue : entry_at emitted_byte_code byte_entry 5 byte_layout.
Proof. vm_compute. repeat split. Qed.

Local Definition slot_address s := effective_address (mkAddress RBP (-32)) s.

Local Definition stack_word s p :=
  read_at S64 (bytes s) (slot_address s) = p.

Local Definition inputs s pc t :=
  mapped t = mapped s /\
  get_reg S64 RCX t = get_reg S64 RCX s /\
  (if Nat.leb pc 11 then get_reg S64 RDX t else get_reg S64 R10 t) = get_reg S64 RDX s /\
  ((13 <= pc)%nat -> stack_word t (get_reg S64 RCX s)) /\
  ((15 <= pc)%nat -> get_reg S64 RAX t = get_reg S64 RDX s).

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

Local Lemma byte_inputs rt hs s k pc t :
  arrives rt hs byte_entry emitted_byte_code s k pc t ->
  (pc <= 14)%nat -> inputs s pc t /\ frame s pc t.
Proof.
  intros Seen Bound.
  destruct (reached_entry _ _ _ _ _ _ _ _ _ _ byte_prologue Seen Bound)
    as [Lo (Map & Base & Address & Saved & Sp & Bp & Bytes)].
  assert (UseRDX : Nat.leb pc 11 = Nat.leb (pc-5) 6).
  { apply Bool.eq_true_iff_eq. rewrite !Nat.leb_le. lia. }
  assert (Pushed : Nat.eqb pc 6 = Nat.eqb (pc-5) 1).
  { apply Bool.eq_true_iff_eq. rewrite !Nat.eqb_eq. lia. }
  split.
  - unfold inputs. rewrite UseRDX. repeat split;
      [exact Map|exact Base|exact Address|intros After; exact (Saved ltac:(lia))|lia].
  - unfold frame. rewrite Pushed. repeat split;
      [intros Before; exact (Sp ltac:(lia))|intros After; exact (Bp ltac:(lia))|exact Bytes].
Qed.

(** The two moves after the prologue copy R10 into RAX and
    reload RCX. Neither move changes the saved base or the
    caller's memory. *)
Local Lemma byte_address rt hs s k t :
  arrives rt hs byte_entry emitted_byte_code s k 15 t ->
  inputs s 15 t /\ frame s 15 t.
Proof.
  intro Seen.
  assert (Move : nth_error emitted_byte_code 14 =
    Some (ins "mov" "q" [reg "r10";reg "rax"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 14 t _ _ _ Seen Move)
    as (i & u & _ & Prior & Step).
  destruct (byte_inputs _ _ _ _ _ _ Prior ltac:(lia))
    as [(Map & Base & Address & Saved & _) (_ & Bp & Bytes)].
  change (Some (Continue None,set_reg S64 RAX (get_reg S64 R10 u) u) =
    Some (Continue None,t)) in Step. injection Step as <-.
  split; [|repeat split; [lia|intros _; exact (Bp ltac:(lia))|exact Bytes]].
  repeat split; [exact Map|exact Base|exact Address|intros After; exact (Saved ltac:(lia))|].
  intros _. rewrite get_set_reg_same by reflexivity.
  rewrite wrap_small by apply get_reg_range. exact Address.
Qed.

Lemma prefix_inputs rt hs s k pc t :
  arrives rt hs byte_entry emitted_byte_code s k pc t ->
  (pc <= 16)%nat -> inputs s pc t /\ frame s pc t.
Proof.
  intros Seen Bound.
  assert (Cases : (pc <= 14 \/ pc = 15 \/ pc = 16)%nat) by lia.
  destruct Cases as [Early|[-> | ->]].
  - exact (byte_inputs _ _ _ _ _ _ Seen Early).
  - exact (byte_address _ _ _ _ _ Seen).
  - assert (Load : nth_error emitted_byte_code 15 =
      Some (ins "mov" "q" [mem (-32) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
    destruct (arrives_predecessor _ _ _ _ _ _ 15 t _ _ _ Seen Load)
      as (i & u & _ & Prior & Step).
    destruct (byte_address _ _ _ _ _ Prior)
      as [(Map & Base & Address & Saved & Pointer) (_ & Bp & Bytes)].
    cbn [procedure_step ins mem reg] in Step.
    unfold flow_step, check_step in Step.
    change (decode_line _) with (Some (ILoad S64 (mkAddress RBP (-32)) RCX)) in Step.
    cbn [step] in Step. destruct (accessible S64 _ u); [|discriminate].
    injection Step as <-.
    split; [|repeat split; [lia|intros _; exact (Bp ltac:(lia))|exact Bytes]].
    specialize (Saved ltac:(lia)).
    repeat split;
      [exact Map| |exact Address|intros _; exact Saved|intros _; exact (Pointer ltac:(lia))].
    rewrite get_set_reg_same by reflexivity. unfold stack_word, slot_address in Saved.
    rewrite Saved. apply wrap_small, get_reg_range.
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
  argument_access_with separate_header s v off n r.

Local Definition argument_tests := argument_tests_with separate_header.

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
