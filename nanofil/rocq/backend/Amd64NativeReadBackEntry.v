(** The compiled [read_back] function adds eight to its
    incoming address, reads a word, then reads another word
    at the original address. The second [[check]] omits one
    bound. We identify both operands from the actual caller
    state and recover their full bounds at each visit. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64LoopAttempt Amd64LoopPredecessor Amd64LoopPointerEntry Amd64NativePolicy
  Amd64NativeHeader Amd64NativeRenew Amd64NativeTransfer Amd64ProcedureExamples
  Amd64ProcedureAgreement Amd64NativeReadBack Amd64NativeReuseExample
  Amd64NativeReuseExampleEntry Amd64HalfReachExamples Amd64LoopAttemptExamples
  Amd64NativeEntry Amd64CompiledExamples Amd64RawAuthorityExamples Amd64ReuseAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The stack layout

    The frame for [read_back] holds more temporaries than
    the frame for [read_byte]. Both preserve the same pair
    of input words. Their spill offsets determine the addresses
    that must miss the caller's header. *)

Definition read_layout := entry_layout_of 64 (-16) (-40) ".Lread_back.entry".

Lemma read_prologue : entry_at read_back_code read_back_entry 5 read_layout.
Proof. vm_compute. repeat split. Qed.

Definition separate_read_header := separate_entry read_layout.
Definition read_access := argument_access_with separate_read_header.

Lemma byte_layout_arguments s v off n r :
  argument_access s v off n r <->
  argument_access_with (separate_entry byte_layout) s v off n r.
Proof. reflexivity. Qed.

Local Opaque read_back_code.

(** ## The first address

    After the prologue an address calculation adds eight to R10.
    The next instruction reads the saved lower word. The full
    guard preserves these inputs until the first load. *)

Lemma read_inputs rt hs s j v :
  arrives rt hs read_back_entry read_back_code s j 16 v ->
  mapped v = mapped s /\
  get_reg S64 RCX v = get_reg S64 RCX s /\
  get_reg S64 RAX v = wrap S64 (get_reg S64 RDX s + 8) /\
  forall a, outside_entry read_layout s a -> bytes v a = bytes s a.
Proof.
  intro Seen.
  assert (Lo : nth_error read_back_code 15 =
    Some (ins "mov" "q" [mem (-40) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
  assert (Add : nth_error read_back_code 14 =
    Some (ins "lea" "q" [mem 8 "r10";reg "rax"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 15 v _ _ _ Seen Lo)
    as (i & u & _ & Before & Load).
  destruct (arrives_predecessor _ _ _ _ _ _ 14 u _ _ _ Before Add)
    as (k & t & _ & Body & Lea).
  destruct (entry_arguments _ _ _ _ _ _ _ _ _ read_prologue Body)
    as (Map & Address & Saved & Bytes).
  rewrite (Amd64NativeReadBack.load_lower _ _ _ _ Load).
  change (Some (Continue None,set_reg S64 RAX
    (wrap S64 (get_reg S64 R10 t + 8)) t) = Some (Continue None,u)) in Lea.
  injection Lea as <-. split; [exact Map|]. split.
  - rewrite get_set_reg_same by reflexivity.
    rewrite (Amd64NativeReadBack.saved_after_move _ RAX) by discriminate.
    change (saved_lower t = get_reg S64 RCX s) in Saved.
    rewrite Saved. apply wrap_small, get_reg_range.
  - split; [|exact Bytes].
    rewrite (get_set_reg_other S64 S64 RCX RAX) by discriminate.
    rewrite get_set_reg_same by reflexivity. now rewrite wrap_wrap, Address.
Qed.

(** If adding eight had wrapped, the resulting address would
    be below eight. A mapped header leaves no room for such a
    small checked address. *)
Lemma added_eight p v :
  0 <= p < size_modulus S64 ->
  user_mapping v ->
  native_policy v None 8 Read 1 ->
  get_reg S64 RAX v = wrap S64 (p+8) ->
  get_reg S64 RAX v = p + 8.
Proof.
  intros Range User Policy Sum.
  pose proof (user_header _ _ _ _ Policy User) as Base.
  destruct Policy as [_ [[_ Lo] _]].
  assert (LargeWord : 8 < size_modulus S64) by (vm_compute; reflexivity).
  destruct (Z_lt_ge_dec (p+8) (size_modulus S64)) as [Small|Large].
  - rewrite Sum. apply wrap_small. lia.
  - assert (Low : wrap S64 (p+8) = p+8 - size_modulus S64).
    { unfold wrap. symmetry. apply Z.mod_unique with (q := 1); [left|]; lia. }
    rewrite Low in Sum. lia.
Qed.

Theorem first_read_arguments rt hs s j v :
  user_mapping s ->
  arrives rt hs read_back_entry read_back_code s j 25 v ->
  read_access s v 8 8 Read.
Proof.
  intros User Seen.
  destruct (arrival_guard _ _ _ _ _ 16 (rc_cx read_context) None 8 Read 1 j v
    Amd64LoopAttemptExamples.first_guard_placed Seen) as (_ & u & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as (_ & [Same [Mapped Keep]] & _ & Policy).
  destruct (read_inputs _ _ _ _ _ At) as (Map & Base & Address & Bytes).
  assert (Lo : get_reg S64 RCX v = get_reg S64 RCX s).
  { unfold get_reg in *. rewrite (Keep RCX) by discriminate. exact Base. }
  assert (Pointer : get_reg S64 RAX v = wrap S64 (get_reg S64 RDX s + 8)).
  { unfold get_reg in *. rewrite (Keep RAX) by discriminate. exact Address. }
  assert (Mapping : mapped v = mapped s) by congruence.
  assert (Current : user_mapping v).
  { intros a M. apply User. now rewrite <- Mapping. }
  apply argument_tests_with; try assumption.
  - exact (added_eight _ _ (get_reg_range S64 RDX s) Current Policy Pointer).
  - intro Apart. split; [exact (eq_sym Mapping)|]. intros d Range a.
    symmetry. rewrite Same. apply Bytes. unfold a, effective_address.
    cbn [address_base address_displacement]. rewrite Lo. now apply Apart.
Qed.

(** ## The return to the original address

    The second load uses the address held in R10 all along.
    The preceding payload read and the register moves preserve
    every byte. This gives both visits the same header. *)

Definition earlier_read rt hs s k v :=
  exists j old, (j < k)%nat /\
    arrives rt hs read_back_entry read_back_code s j 25 old /\
    read_access s old 8 8 Read /\ bytes v = bytes old /\ mapped v = mapped old.

Theorem second_read_arguments rt hs s k v :
  user_mapping s ->
  arrives rt hs read_back_entry read_back_code s k 32 v ->
  read_access s v 0 8 Read /\ earlier_read rt hs s k v.
Proof.
  intros User Seen.
  destruct (arrival_guard _ _ _ _ _ 28 (rc_cx read_context) (Some Lower) 8 Read 1 k v
    Amd64NativeReadBack.second_guard_placed Seen) as (Count & u & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as (_ & [Same [Mapped Keep]] & _).
  destruct (Amd64NativeReadBack.return_inputs _ _ _ _ _ _ At)
    as (j & old & Earlier & First & Bytes & Map & MappedOld & Base & Address).
  pose proof (first_read_arguments _ _ _ _ _ User First) as Original.
  pose proof Original as (OM & OL & OA & Policy & Prior).
  assert (Mapping : mapped v = mapped s) by congruence.
  assert (Current : user_mapping v).
  { intros a M. apply User. now rewrite <- Mapping. }
  assert (Lo : get_reg S64 RCX v = get_reg S64 RCX s).
  { unfold get_reg in *. rewrite (Keep RCX) by discriminate. congruence. }
  assert (Pointer : get_reg S64 RAX v = get_reg S64 RDX s + 0).
  { assert (Eq : get_reg S64 RAX v = get_reg S64 RAX u).
    { unfold get_reg. now rewrite (Keep RAX) by discriminate. }
    rewrite Eq, Address, OA, Z.add_0_r.
    replace (get_reg S64 RDX s + 8 + -8) with (get_reg S64 RDX s) by lia.
    apply wrap_small, get_reg_range. }
  split.
  - apply argument_tests_with; try assumption.
    + exact (proj2 (history_policy _ _ _ _ _ _ _ _ _ _
        (second_history _ _ _ _ _ _ Seen Current))).
    + intro Apart. destruct (Prior Apart) as [Saved _].
      eapply (earlier_header old v s); [congruence| |exact Saved].
      split; [congruence|]. intros d Bound a. now rewrite Same, Bytes.
  - exists j,old. split.
    + change (j < k - 4)%nat in Earlier. lia.
    + split; [exact First|]. split; [exact Original|]. split; congruence.
Qed.

(** ## All payload visits

    The compiler emits exactly two loads through RAX. We keep
    the instruction's transfer law alongside the bounds on the
    original argument. It describes the value read on success
    and the effect of an inaccessible address. *)

Definition read_at_argument rt hs s k pc v :=
  (pc = 25%nat /\ read_access s v 8 8 Read) \/
  (pc = 32%nat /\ read_access s v 0 8 Read /\ earlier_read rt hs s k v).

Definition read_operands code :=
  forall rt hs s k pc v l,
    user_mapping s ->
    arrives rt hs read_back_entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    read_at_argument rt hs s k pc v /\
    guarded_history rt hs read_back_entry code s k v 8 Read 1 /\
    full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Read 1.

Theorem read_argument_operands : read_operands read_back_code.
Proof.
  intros rt hs s k pc v l User Seen Line Used.
  destruct (Amd64NativeReadBack.all_at_rax _ _ Line Used) as [Position _].
  assert (Inputs : read_at_argument rt hs s k pc v).
  { destruct Position as [-> | ->].
    - left. split; [reflexivity|]. exact (first_read_arguments _ _ _ _ _ User Seen).
    - right. split; [reflexivity|]. exact (second_read_arguments _ _ _ _ _ User Seen). }
  split; [exact Inputs|].
  apply (every_read_back_attempt _ _ _ _ _ _ _ _ Seen Line Used).
  intros a Mapped. apply User.
  destruct Inputs as [[_ [Map _]]|[_ [[Map _] _]]]; now rewrite <- Map.
Qed.

Theorem compiled_read_arguments :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_reads = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [read_back_code] /\
    final_module CMCombined unchecked_reads = Some reads_module /\
    Validate.valid reads_module = Some true /\
    safe_runs reads_module outputs /\
    read_operands read_back_code.
Proof.
  destruct compiled_read_back as (ps & outputs & Build & Forced & First & Final & Safe & _).
  destruct combined_reads as (chunks & pieces & _ & _ & _ & Valid & _).
  exists ps,outputs. split; [exact Build|]. split; [exact Forced|].
  split; [exact First|]. split; [exact Final|]. split; [exact Valid|].
  exact (conj Safe read_argument_operands).
Qed.

(** The earlier examples give both functions a stack near 4096
    and a header below 8192. These placements meet the caller
    conditions for every argument address and all payload bytes. *)
Lemma read_back_caller p limit :
  user_mapping (read_back_machine p limit) /\
  separate_read_header (read_back_machine p limit).
Proof.
  split.
  - intros a Mapped. change (read_back_mapped a = true) in Mapped.
    unfold read_back_mapped in Mapped.
    rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt in Mapped. lia.
  - intros d Range.
    change (misses_word 4096 (wrap S64 (8192+d)) /\
            misses_word 4080 (wrap S64 (8192+d)) /\
            misses_word 4056 (wrap S64 (8192+d))).
    assert (Large : 8192 < size_modulus S64) by (vm_compute; reflexivity).
    rewrite wrap_small by lia. unfold misses_word. lia.
Qed.

Lemma read_byte_caller data p :
  user_mapping (byte_machine data p) /\
  separate_header (byte_machine data p).
Proof.
  split; [exact (proj1 (read_back_caller p 2048))|].
  intros d Range.
  change (misses_word 4096 (wrap S64 (8192+d)) /\
          misses_word 4088 (wrap S64 (8192+d)) /\
          misses_word 4064 (wrap S64 (8192+d))).
  assert (Large : 8192 < size_modulus S64) by (vm_compute; reflexivity).
  rewrite wrap_small by lia. unfold misses_word. lia.
Qed.
