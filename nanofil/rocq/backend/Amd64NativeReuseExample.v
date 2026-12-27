(** The compiled [read_byte] function stores a word in one
    block and reads its fourth byte in the next. We follow
    an attempt to load that byte back to the store that
    checked the entire word. Every such load reads eighteen
    because the store writes the value [0x12345678].

    We recover the earlier bounds for any incoming machine.
    If mapped addresses fit in user space, the header also
    survives the store and the load would pass a fresh check. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Guarded
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPredecessor Amd64LoopPointerEntry Amd64NativePolicy
  Amd64NativeRenew Amd64LoopOperand Amd64NativeHeader Amd64NativeTransfer
  Amd64RawAuthorityExamples Amd64ReuseAgreement Amd64ProcedureAgreement
  Amd64NativeReadBack Amd64NativeReusePolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The guard on the word store

    The [[check]] reads the lower bound and tests the writable
    range. Its failure label uses the function name. We check the
    resulting instruction sequence against the compiler output. *)

Definition byte_context := mkCtx "read_byte" nm_empty nm_empty 0 0 nm_empty.
Definition byte_guard := guard_lines byte_context None 8 Write 1.

Lemma byte_guard_placed : placed_at emitted_byte_code 16 byte_guard.
Proof.
  pose proof (placed_in_piece (firstn 16 emitted_byte_code) byte_guard
    (skipn 27 emitted_byte_code)) as Here.
  assert (Code : firstn 16 emitted_byte_code ++ byte_guard ++
    skipn 27 emitted_byte_code = emitted_byte_code) by (vm_compute; reflexivity).
  rewrite Code in Here. exact Here.
Qed.

Local Opaque emitted_byte_code.

Local Lemma load_base rt h s t :
  procedure_step rt h (ins "mov" "q" [mem (-32) "rbp";reg "rcx"]) s =
    Some (Continue None,t) ->
  exists lower, t = set_reg S64 RCX lower s.
Proof.
  intro Step.
  cbn [procedure_step ins mem reg] in Step.
  unfold flow_step, check_step in Step.
  change (decode_line _) with (Some (ILoad S64 (mkAddress RBP (-32)) RCX)) in Step.
  cbn [step] in Step.
  destruct (accessible S64 _ s); [|discriminate].
  injection Step as <-. eexists. reflexivity.
Qed.

Lemma store_inputs rt hs entry s j old :
  arrives rt hs entry emitted_byte_code s j 27 old ->
  native_policy old None 8 Write 1 /\
  get_reg S64 RAX old = get_reg S64 R10 old.
Proof.
  intro Seen.
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  split; [exact (arrival_native _ _ _ _ _ 16 byte_context None 8 Write 1 j old
    Span byte_guard_placed Seen)|].
  destruct (arrival_guard _ _ _ _ _ 16 byte_context None 8 Write 1 j old
    byte_guard_placed Seen) as (_ & v & At & Flow).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as [_ [[_ [_ Keep]] _]].
  assert (Lo : nth_error emitted_byte_code 15 =
    Some (ins "mov" "q" [mem (-32) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
  assert (Move : nth_error emitted_byte_code 14 =
    Some (ins "mov" "q" [reg "r10";reg "rax"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 15 v _ _ _ At Lo)
    as (i & u & _ & Before & Load).
  destruct (arrives_predecessor _ _ _ _ _ _ 14 u _ _ _ Before Move)
    as (k & t & _ & _ & Copy).
  assert (Equal : get_reg S64 RAX v = get_reg S64 R10 v).
  { destruct (load_base _ _ _ _ Load) as [base ->].
    change (Some (Continue None,set_reg S64 RAX (get_reg S64 R10 t) t) =
      Some (Continue None,u)) in Copy.
    injection Copy as <-.
    rewrite (get_set_reg_other S64 S64 RCX RAX) by discriminate.
    rewrite (get_set_reg_other S64 S64 RCX R10) by discriminate.
    rewrite (get_set_reg_other S64 S64 RAX R10) by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range. }
  unfold get_reg in *. rewrite (Keep RAX), (Keep R10) by discriminate. exact Equal.
Qed.

(** ## Crossing the block boundary

    The second block starts with a label. We inspect all branch
    targets in the function to exclude a jump to that label.
    Its only predecessor is the store. *)

Local Definition skips_next (l : line) :=
  match branch_target l with
  | None => true
  | Some name => negb (enters_inside emitted_byte_code 28 30 name)
  end.

Local Lemma through_next rt hs s k t :
  arrives rt hs byte_entry emitted_byte_code s k 29 t ->
  arrives rt hs byte_entry emitted_byte_code s k 28 t.
Proof.
  intro Seen.
  inversion Seen as [pc Entry|j pc v name Here LabelAt
    |j pc u op sz args dst v next Prev At Step Next]; subst.
  - assert (Start : label_pc emitted_byte_code byte_entry = Some 5%nat)
      by (vm_compute; reflexivity). congruence.
  - assumption.
  - destruct dst as [target|].
    + assert (All : forallb skips_next emitted_byte_code = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ At)) as Edge.
      unfold skips_next in Edge. rewrite (procedure_target _ _ _ _ _ _ Step) in Edge.
      change (label_pc emitted_byte_code target = Some 29%nat) in Next.
      unfold enters_inside in Edge. rewrite Next in Edge. discriminate.
    + injection Next as ->.
      assert (LabelAt : nth_error emitted_byte_code 28 =
          Some (Label (LSym ".Lread_byte.next"))) by (vm_compute; reflexivity).
      congruence.
Qed.

Local Lemma through_rax_address s :
  effective_address (mkAddress RAX 0) s = get_reg S64 RAX s.
Proof.
  unfold effective_address. cbn. rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Local Lemma stored_word rt h s t :
  procedure_step rt h payload_store s = Some (Continue None,t) ->
  accessible S64 (get_reg S64 RAX s) s = true /\
  t = set_bytes (write_at S64 (bytes s) (get_reg S64 RAX s) 305419896) s.
Proof.
  intro Step.
  cbn [procedure_step payload_store ins mem] in Step.
  change (flow_step rt h payload_store s) with
    ((if accessible S64 (effective_address (mkAddress RAX 0) s) s then
      Some (None,set_bytes
        (write_at S64 (bytes s) (effective_address (mkAddress RAX 0) s) 305419896) s,[])
    else None) : flow_result) in Step.
  rewrite through_rax_address in Step. destruct (accessible S64 _ s); [|discriminate].
  split; [reflexivity|now injection Step].
Qed.

Local Lemma plus_three rt h s t dest :
  (dest = R11 \/ dest = RAX) ->
  procedure_step rt h (ins "lea" "q" [mem 3 "r10";
      reg (match dest with R11 => "r11" | _ => "rax" end)]) s = Some (Continue None,t) ->
  t = set_reg S64 dest (wrap S64 (get_reg S64 R10 s + 3)) s.
Proof.
  intros [->| ->] Step.
  - change (Some (Continue None,set_reg S64 R11 (wrap S64 (get_reg S64 R10 s + 3)) s) =
      Some (Continue None,t)) in Step. now injection Step.
  - change (Some (Continue None,set_reg S64 RAX (wrap S64 (get_reg S64 R10 s + 3)) s) =
      Some (Continue None,t)) in Step. now injection Step.
Qed.

(** ## The address and header at the load

    The store writes eight bytes. The two address calculations
    that follow preserve the underlying pointer in R10 and its
    [[lower]] word in RCX. We can therefore recover both the
    checked pointer and the resulting memory at the byte load. *)

Definition after_word old v :=
  let p := get_reg S64 RAX old in
  get_reg S64 RCX v = get_reg S64 RCX old /\
  get_reg S64 RAX v = p + 3 /\
  accessible S64 p old = true /\
  bytes v = write_at S64 (bytes old) p 305419896 /\
  mapped v = mapped old /\
  (16 <= get_reg S64 RCX old -> header_preserved old v).

Theorem byte_predecessor rt hs s k v :
  arrives rt hs byte_entry emitted_byte_code s k 31 v ->
  exists j old, k = (j+3)%nat /\
    arrives rt hs byte_entry emitted_byte_code s j 27 old /\
    native_policy old None 8 Write 1 /\ after_word old v.
Proof.
  intro Seen.
  assert (Address : nth_error emitted_byte_code 30 =
    Some (ins "lea" "q" [mem 3 "r10";reg "rax"])) by (vm_compute; reflexivity).
  assert (Flight : nth_error emitted_byte_code 29 =
    Some (ins "lea" "q" [mem 3 "r10";reg "r11"])) by (vm_compute; reflexivity).
  assert (Word : nth_error emitted_byte_code 27 =
    Some payload_store) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 30 v _ _ _ Seen Address)
    as (i & t & -> & Prior & Lea).
  destruct (arrives_predecessor _ _ _ _ _ _ 29 t _ _ _ Prior Flight)
    as (h & u & -> & Across & Shift).
  destruct (arrives_predecessor _ _ _ _ _ _ 27 u _ _ _ (through_next _ _ _ _ _ Across) Word)
    as (j & old & -> & At & Store).
  destruct (store_inputs _ _ _ _ _ _ At) as [Policy Addressed].
  exists j,old. split; [lia|]. split; [exact At|]. split; [exact Policy|].
  destruct (full_operand_bounds _ _ _ _ Policy 3 ltac:(lia)) as [NoWrap _].
  rewrite (plus_three _ _ _ _ RAX (or_intror eq_refl) Lea),
    (plus_three _ _ _ _ R11 (or_introl eq_refl) Shift).
  destruct (stored_word _ _ _ _ Store) as [Access ->].
  unfold after_word. cbn zeta.
  split.
  - rewrite (get_set_reg_other S64 S64 RAX RCX) by discriminate.
    rewrite (get_set_reg_other S64 S64 R11 RCX) by discriminate. reflexivity.
  - split.
    + rewrite get_set_reg_same by reflexivity.
      rewrite (get_set_reg_other S64 S64 R11 R10) by discriminate.
      rewrite get_reg_set_bytes, <- Addressed, wrap_wrap. exact NoWrap.
    + split; [exact Access|]. split; [reflexivity|]. split; [reflexivity|].
      intro Base. eapply (transfer_header old _ S64 (get_reg S64 RAX old) Write).
      * split; [reflexivity|]. right. split; [reflexivity|]. now exists 305419896.
      * exact Base.
      * exact (proj2 (proj1 (proj2 Policy))).
Qed.

(** Every full [[check]] loads the upper bound at a displacement
    of minus sixteen. A wrapped address would be well above the
    user address space, so the load itself excludes underflow. *)
Lemma user_header old n r al :
  native_policy old None n r al ->
  user_mapping old -> 16 <= get_reg S64 RCX old.
Proof.
  intros [_ [_ [Access _]]] User.
  apply andb_true_iff in Access as [Mapped _].
  pose proof (User _ Mapped) as Bound.
  unfold effective_address in Bound. cbn [address_base address_displacement] in Bound.
  destruct (Z_le_gt_dec 16 (get_reg S64 RCX old)) as [Enough|Small]; [exact Enough|].
  pose proof (get_reg_range S64 RCX old).
  assert (Wrapped : wrap S64 (get_reg S64 RCX old + -16) =
      get_reg S64 RCX old - 16 + 2^64).
  { change ((get_reg S64 RCX old + -16) mod 2 ^ 64 = get_reg S64 RCX old - 16 + 2^64).
    symmetry. apply Z.mod_unique with (q := -1); [left|]; lia. }
  rewrite Wrapped in Bound. lia.
Qed.

Lemma byte_policy old v :
  native_policy old None 8 Write 1 ->
  16 <= get_reg S64 RCX old ->
  after_word old v -> native_policy v None 1 Read 1.
Proof.
  intros Policy Base (Lo & Addr & _ & _ & _ & Header).
  set (p := get_reg S64 RAX old).
  assert (Start : get_reg S64 RAX old = raw_address p 0).
  { unfold p, raw_address. rewrite Z.add_0_r. symmetry.
    apply Z.mod_small, get_reg_range. }
  pose proof (covered_policy old v load_byte (TAtom "chk0")
    (Validate.XLoad (LdNarrow Ub)) 3 Read 0 8 Write 1 p
    eq_refl eq_refl Policy Base Start (Header Base)) as Tests.
  eapply (reload_policy (reloaded_pair old v (raw_address p 3)) v).
  - rewrite reloaded_lower. exact Base.
  - split; [reflexivity|]. intros d Range. reflexivity.
  - rewrite reloaded_address.
    change (get_reg S64 RAX v = wrap S64 (wrap S64 (get_reg S64 RAX old + 3))).
    rewrite wrap_wrap. destruct (full_operand_bounds _ _ _ _ Policy 3 ltac:(lia))
      as [Same _]. now rewrite Same.
  - rewrite reloaded_lower. exact Lo.
  - exact Tests.
Qed.

(** ## The value of the fourth byte

    The successful store establishes that all eight addresses
    are mapped. The load reads one of these bytes and extends
    it to a word. We derive the result independently of the
    incoming memory contents. *)

Lemma fourth_byte old v :
  after_word old v ->
  accessible S8 (get_reg S64 RAX v) v = true /\
  read_at S8 (bytes v) (get_reg S64 RAX v) = 18.
Proof.
  intros (_ & Addr & Access & Bytes & Map & _).
  rewrite Addr. split.
  - unfold accessible in *. rewrite Map.
    pose proof (proj1 (all_mapped_spec _ _ _) Access 3 ltac:(cbn; lia)) as At.
    change (mapped old (get_reg S64 RAX old + 3) && true = true). now rewrite At.
  - rewrite Bytes. unfold read_at, write_at.
    cbn [read_bytes size_bytes]. rewrite write_bytes_inside by (cbn; lia). reflexivity.
Qed.

Lemma fourth_load rt h old v :
  after_word old v ->
  procedure_step rt h payload_load v = Some (Continue None,set_reg S32 R10 18 v).
Proof.
  intro After. destruct (fourth_byte _ _ After) as [Access Read].
  cbn [procedure_step payload_load ins mem reg].
  unfold flow_step, check_step.
  change (decode_line _) with (Some (ILoadExt false S8 S32 (mkAddress RAX 0) R10)).
  cbn [step]. rewrite through_rax_address, Access, Read. reflexivity.
Qed.

Theorem every_reused_load rt hs s k v :
  arrives rt hs byte_entry emitted_byte_code s k 31 v ->
  (exists j old, k = (j+3)%nat /\
    arrives rt hs byte_entry emitted_byte_code s j 27 old /\
    native_policy old None 8 Write 1 /\ after_word old v /\
    get_reg S64 RCX old <= get_reg S64 RAX v < upper_word old /\
    (user_mapping v -> header_preserved old v /\ native_policy v None 1 Read 1)) /\
  accessible S8 (get_reg S64 RAX v) v = true /\
  exists t, procedure_step rt (hs k 31%nat) payload_load v = Some (Continue None,t) /\
    get_reg S64 R10 t = 18.
Proof.
  intro Seen.
  destruct (byte_predecessor _ _ _ _ _ Seen) as (j & old & Time & Prior & Policy & After).
  split.
  - exists j,old. split; [exact Time|]. split; [exact Prior|].
    split; [exact Policy|]. split; [exact After|].
    pose proof After as (_ & Addr & _ & _ & Map & Keep). split.
    + rewrite Addr. exact (proj2 (full_operand_bounds _ _ _ _ Policy 3 ltac:(lia))).
    + intro User.
      assert (Base : 16 <= get_reg S64 RCX old).
      { apply (user_header _ _ _ _ Policy). intros p Mapped. apply User.
        now rewrite Map. }
      split; [exact (Keep Base)|].
      exact (byte_policy _ _ Policy Base After).
  - split; [exact (proj1 (fourth_byte _ _ After))|].
    exists (set_reg S32 R10 18 v). split; [exact (fourth_load _ _ _ _ After)|reflexivity].
Qed.

(** ## Both payload instructions in the compiler output

    We enumerate all memory operands through RAX. The store
    uses its own guard and the load borrows that guard across
    the label. For either operand we recover the full policy
    in the state that is about to execute the instruction. *)

Local Lemma all_byte_operands pc l :
  nth_error emitted_byte_code pc = Some l -> through_rax l = true ->
  (pc = 27%nat /\ l = payload_store) \/ (pc = 31%nat /\ l = payload_load).
Proof.
  intros Line Used.
  pose proof (Amd64NativeReadBack.through_position _ _ _ Line Used) as InList.
  assert (Both : Amd64NativeReadBack.positions emitted_byte_code = [27%nat;31%nat])
    by (vm_compute; reflexivity).
  rewrite Both in InList. destruct InList as [<-|[<-|[]]].
  - left. split; [reflexivity|].
    assert (At : nth_error emitted_byte_code 27 = Some payload_store)
      by (vm_compute; reflexivity). congruence.
  - right. split; [reflexivity|].
    assert (At : nth_error emitted_byte_code 31 = Some payload_load)
      by (vm_compute; reflexivity). congruence.
Qed.

Definition protected_operands code :=
  forall rt hs s k pc v l,
    arrives rt hs byte_entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    user_mapping v ->
    16 <= get_reg S64 RCX v /\
    ((pc = 27%nat /\ l = payload_store /\
      full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Write 1) \/
     (pc = 31%nat /\ l = payload_load /\
      full_transfer rt (hs k pc) l v v S8 (mkAddress RAX 0) Read 1 /\
      (exists j old, k = (j+3)%nat /\
        arrives rt hs byte_entry code s j 27 old /\
        native_policy old None 8 Write 1 /\ after_word old v /\ header_preserved old v) /\
      exists t, procedure_step rt (hs k pc) l v = Some (Continue None,t) /\
        get_reg S64 R10 t = 18)).

Theorem every_byte_attempt : protected_operands emitted_byte_code.
Proof.
  intros rt hs s k pc v l Seen Line Used User.
  destruct (all_byte_operands _ _ Line Used) as [[-> ->]|[-> ->]].
  - destruct (store_inputs _ _ _ _ _ _ Seen) as [Policy _].
    split; [exact (user_header _ _ _ _ Policy User)|].
    left. split; [reflexivity|]. split; [reflexivity|].
    apply full_transfer_decoded; try reflexivity;
      [discriminate|apply through_rax_address|exact Policy].
  - destruct (every_reused_load _ _ _ _ _ Seen)
      as [(j & old & Time & Prior & Original & After & Bound & Preserved) [_ Result]].
    destruct (Preserved User) as [Header Policy].
    split; [exact (user_header _ _ _ _ Policy User)|].
    right. split; [reflexivity|]. split; [reflexivity|]. split.
    + apply full_transfer_decoded; try reflexivity; [apply through_rax_address|exact Policy].
    + split; [|exact Result]. exists j,old.
      exact (conj Time (conj Prior (conj Original (conj After Header)))).
Qed.

Theorem compiled_byte_attempts :
  exists ps outputs code,
    compile_allocated_checks CMCombined unchecked_byte = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [code] /\
    final_module CMCombined unchecked_byte = Some byte_module /\
    Validate.valid byte_module = Some true /\
    protected_operands code.
Proof.
  destruct byte_piece as (ps & outputs & pl & code & Entry & All & First & Final &
    Valid & Lower & Emit).
  exists ps,outputs,code. split; [exact Entry|]. split; [exact All|].
  split; [exact First|]. split; [exact Final|]. split; [exact Valid|].
  rewrite (Amd64RawAuthorityExamples.concrete_piece pl code Lower Emit).
  exact every_byte_attempt.
Qed.
