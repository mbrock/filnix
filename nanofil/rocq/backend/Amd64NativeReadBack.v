(** We start at the second load in the compiled [read_back]
    function and work backwards. Its [[half_check|half check]]
    tests only the lower bound. We find the earlier full check
    and prove that the two loads used the same [[lower]] word
    and addresses eight bytes apart.

    This argument allows arbitrary register and memory contents.
    We require the mapped addresses to fit in the user address
    space. No other assumption about the incoming stack, the
    header or the runtime is needed to recover the bounds. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Guarded
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64NativePolicy Amd64NativeRenew Amd64HalfReachExamples Amd64ProcedureExamples
  Amd64LoopAttemptExamples Amd64LoopOperand Amd64NativeTransfer Amd64ProcedureAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The loads before each comparison

    Both checks reload the lower word from the stack.
    We name its slot by the address the processor computes.
    Whether the slot belongs to a valid frame is immaterial
    to the equality of the two words. *)

Definition saved_lower s :=
  read_at S64 (bytes s) (effective_address (mkAddress RBP (-40)) s).

Local Lemma load_lower rt h s t :
  procedure_step rt h (ins "mov" "q" [mem (-40) "rbp";reg "rcx"]) s =
    Some (Continue None,t) ->
  t = set_reg S64 RCX (saved_lower s) s.
Proof.
  intro Step.
  cbn [procedure_step ins mem reg] in Step.
  unfold flow_step, check_step in Step.
  change (decode_line _) with (Some (ILoad S64 (mkAddress RBP (-40)) RCX)) in Step.
  cbn [step] in Step.
  destruct (accessible S64 _ s); [|discriminate].
  now injection Step.
Qed.

Local Lemma load_first rt h s t :
  procedure_step rt h (ins "mov" "q" [mem 0 "rax";reg "r11"]) s =
    Some (Continue None,t) ->
  mapped s (get_reg S64 RAX s) = true /\
  t = set_reg S64 R11 (read_at S64 (bytes s) (get_reg S64 RAX s)) s.
Proof.
  intro Step.
  cbn [procedure_step ins mem reg] in Step.
  unfold flow_step, check_step in Step.
  change (decode_line _) with (Some (ILoad S64 (mkAddress RAX 0) R11)) in Step.
  cbn [step] in Step.
  assert (Addr : effective_address (mkAddress RAX 0) s = get_reg S64 RAX s).
  { unfold effective_address. cbn. rewrite Z.add_0_r. apply wrap_small, get_reg_range. }
  rewrite Addr in Step.
  destruct (accessible S64 _ s) eqn:OK; [|discriminate].
  split; [now apply andb_true_iff in OK as [Mapped _]|now injection Step].
Qed.

Local Lemma saved_after_move s g a :
  RBP <> g -> saved_lower (set_reg S64 g a s) = saved_lower s.
Proof.
  intro Other. unfold saved_lower, effective_address.
  cbn [address_base address_displacement]. now rewrite get_set_reg_other.
Qed.

Local Lemma saved_after_check s t :
  check_keeps s t -> saved_lower t = saved_lower s.
Proof.
  intros [Bytes [Map Reg]]. unfold saved_lower, effective_address, get_reg.
  cbn [address_base address_displacement]. rewrite Bytes, Reg by discriminate. reflexivity.
Qed.

Local Lemma through_check s t r :
  check_keeps s t -> r <> RDX -> get_reg S64 r t = get_reg S64 r s.
Proof.
  intros [_ [_ Keep]] Other. unfold get_reg. now rewrite Keep.
Qed.

(** ## The address at the first access

    We trace the computation back to the addition of eight
    and the first reload. The full check preserves the original
    pointer in register R10 and the saved lower word. *)

Local Lemma first_inputs rt hs entry s k old :
  arrives rt hs entry read_back_code s k 25 old ->
  get_reg S64 RAX old = wrap S64 (get_reg S64 R10 old + 8) /\
  get_reg S64 RCX old = wrap S64 (saved_lower old).
Proof.
  intro Seen.
  destruct (arrival_guard _ _ _ _ _ 16 (rc_cx read_context) None 8 Read 1 k old
    Amd64LoopAttemptExamples.first_guard_placed Seen) as (_ & v & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow) as [_ [Keep _]].
  rewrite (through_check _ _ RAX Keep), (through_check _ _ R10 Keep),
    (through_check _ _ RCX Keep), (saved_after_check _ _ Keep) by discriminate.
  assert (Lo : nth_error read_back_code 15 =
    Some (ins "mov" "q" [mem (-40) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
  assert (Add : nth_error read_back_code 14 =
    Some (ins "lea" "q" [mem 8 "r10";reg "rax"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 15 v _ _ _ At Lo)
    as (i & u & _ & Before & Load).
  destruct (arrives_predecessor _ _ _ _ _ _ 14 u _ _ _ Before Add)
    as (j & t & _ & _ & Lea).
  rewrite (load_lower _ _ _ _ Load).
  change (Some (Continue None,set_reg S64 RAX
    (wrap S64 (get_reg S64 R10 t + 8)) t) = Some (Continue None,u)) in Lea.
  injection Lea as <-.
  split.
  - rewrite (get_set_reg_other S64 S64 RCX RAX) by discriminate.
    rewrite (get_set_reg_other S64 S64 RCX R10) by discriminate.
    rewrite (get_set_reg_other S64 S64 RAX R10) by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
  - rewrite get_set_reg_same by reflexivity.
    rewrite (saved_after_move _ RCX) by discriminate. reflexivity.
Qed.

(** ## Moving back to the original pointer

    The first load writes R11. Neither R10 nor the slot
    holding the lower word changes, so the second check sees
    exactly the same base with the displacement undone. *)

Local Lemma return_inputs rt hs entry s k v :
  arrives rt hs entry read_back_code s k 28 v ->
  exists j old, (j < k)%nat /\ arrives rt hs entry read_back_code s j 25 old /\
    bytes v = bytes old /\ mapped v = mapped old /\
    mapped old (get_reg S64 RAX old) = true /\
    get_reg S64 RCX v = get_reg S64 RCX old /\
    get_reg S64 RAX v = wrap S64 (get_reg S64 RAX old + -8).
Proof.
  intro Seen.
  assert (Lo : nth_error read_back_code 27 =
    Some (ins "mov" "q" [mem (-40) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
  assert (Move : nth_error read_back_code 26 =
    Some (ins "mov" "q" [reg "r10";reg "rax"])) by (vm_compute; reflexivity).
  assert (Payload : nth_error read_back_code 25 =
    Some (ins "mov" "q" [mem 0 "rax";reg "r11"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 27 v _ _ _ Seen Lo)
    as (i & t & -> & Prior & Load).
  destruct (arrives_predecessor _ _ _ _ _ _ 26 t _ _ _ Prior Move)
    as (h & u & -> & Before & Copy).
  destruct (arrives_predecessor _ _ _ _ _ _ 25 u _ _ _ Before Payload)
    as (j & old & -> & First & Read).
  exists j,old. split; [lia|]. split; [exact First|].
  destruct (first_inputs _ _ _ _ _ _ First) as [Address Base].
  destruct (load_first _ _ _ _ Read) as [Mapped ->].
  rewrite (load_lower _ _ _ _ Load).
  change (Some (Continue None,set_reg S64 RAX (get_reg S64 R10 old)
    (set_reg S64 R11 (read_at S64 (bytes old) (get_reg S64 RAX old)) old)) =
    Some (Continue None,t)) in Copy.
  injection Copy as <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Mapped|]. split.
  - rewrite get_set_reg_same by reflexivity.
    rewrite (saved_after_move _ RAX), (saved_after_move _ R11) by discriminate.
    exact (eq_sym Base).
  - rewrite (get_set_reg_other S64 S64 RCX RAX) by discriminate.
    rewrite get_set_reg_same by reflexivity.
    rewrite Address, wrap_add_l. f_equal. ring.
Qed.

Definition user_mapping s :=
  forall p, mapped s p = true -> p < 2 ^ 48.

Definition second_guard := guard_lines (rc_cx read_context) (Some Lower) 8 Read 1.

Local Lemma second_guard_placed :
  placed_at read_back_code 28 second_guard.
Proof.
  pose proof (placed_in_piece (firstn 28 read_back_code) second_guard (skipn 32 read_back_code))
    as Here.
  assert (Code : firstn 28 read_back_code ++ second_guard ++ skipn 32 read_back_code = read_back_code)
    by (vm_compute; reflexivity).
  rewrite Code in Here. exact Here.
Qed.

Theorem second_history rt hs entry s k v :
  arrives rt hs entry read_back_code s k 32 v ->
  user_mapping v ->
  guarded_history rt hs entry read_back_code s k v 8 Read 1.
Proof.
  intros Seen User.
  destruct (arrival_guard _ _ _ _ _ 28 (rc_cx read_context) (Some Lower) 8 Read 1 k v
    second_guard_placed Seen) as (Count & u & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow) as [_ [Keep _]].
  destruct (return_inputs _ _ _ _ _ _ At)
    as (j & old & Earlier & First & Bytes & Map & Mapped & Base & Address).
  pose proof (arrival_native _ _ _ _ _ 16 (rc_cx read_context) None 8 Read 1 j old
    Span Amd64LoopAttemptExamples.first_guard_placed First) as Full.
  assert (Before : (j < k)%nat).
  { change (j < k - 4)%nat in Earlier. lia. }
  refine (SubsequentGuard _ _ _ _ _ 28 (rc_cx read_context) _ _ _ _ _
    j old 8 Read 1 Lower (-8) Span second_guard_placed Seen Before _ _).
  - unfold follows_span.
    assert (Lo : get_reg S64 RCX v = get_reg S64 RCX old).
    { rewrite (through_check _ _ RCX Keep) by discriminate. exact Base. }
    split; [exact Lo|]. split.
    + rewrite (through_check _ _ RAX Keep) by discriminate. exact Address.
    + destruct Keep as [Same [Mapping _]]. split.
      * apply Z.lt_le_incl. apply User. now rewrite Mapping, Map.
      * split; [reflexivity|]. intros _ _.
        destruct Full as [_ [_ [Access _]]].
        unfold accessible, upper_word, effective_address.
        cbn [address_base address_displacement].
        rewrite Lo, Mapping, Map, Same, Bytes. split; [exact Access|lia].
  - exact (InitialGuard _ _ _ _ _ 16 (rc_cx read_context) j old 8 Read 1
      Span Amd64LoopAttemptExamples.first_guard_placed First).
Qed.

(** ## All payload operands of the compiled function

    We classify the memory operands that use RAX by enumerating
    the lines of the actual compiler output. For either load we
    obtain the full bounds on every visit, before the processor
    attempts to read the payload. *)

Local Definition at_rax code i :=
  match nth_error code i with
  | Some l => through_rax l
  | None => false
  end.

Local Definition positions code :=
  filter (at_rax code) (seq 0 (List.length code)).

Local Lemma through_position code i l :
  nth_error code i = Some l -> through_rax l = true -> In i (positions code).
Proof.
  intros Line Used. apply filter_In. split.
  - apply in_seq. rewrite Nat.add_0_l. split; [lia|].
    apply nth_error_Some. now rewrite Line.
  - unfold at_rax. now rewrite Line.
Qed.

Local Opaque read_back_code.

Local Lemma all_at_rax i l :
  nth_error read_back_code i = Some l -> through_rax l = true ->
  (i = 25%nat \/ i = 32%nat) /\
  decoded_payload l = Some (S64,mkAddress RAX 0) /\ read_line l.
Proof.
  intros Line Used.
  pose proof (through_position _ _ _ Line Used) as Listed.
  assert (Both : positions read_back_code = [25%nat;32%nat])
    by (vm_compute; reflexivity).
  rewrite Both in Listed. destruct Listed as [<-|[<-|[]]].
  - split; [now left|].
    assert (At : nth_error read_back_code 25 =
      Some (ins "mov" "q" [mem 0 "rax";reg "r11"])) by (vm_compute; reflexivity).
    rewrite At in Line. injection Line as <-. split; reflexivity.
  - split; [now right|].
    assert (At : nth_error read_back_code 32 =
      Some (ins "mov" "q" [mem 0 "rax";reg "r10"])) by (vm_compute; reflexivity).
    rewrite At in Line. injection Line as <-. split; reflexivity.
Qed.

Theorem every_read_back_attempt rt hs entry s k pc v l :
  arrives rt hs entry read_back_code s k pc v ->
  nth_error read_back_code pc = Some l -> through_rax l = true ->
  user_mapping v ->
  guarded_history rt hs entry read_back_code s k v 8 Read 1 /\
  full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Read 1.
Proof.
  intros Seen Line Used User.
  destruct (all_at_rax _ _ Line Used) as [Position [Decoded Mode]].
  assert (History : guarded_history rt hs entry read_back_code s k v 8 Read 1).
  { destruct Position as [-> | ->].
    - apply (InitialGuard _ _ _ _ _ 16 (rc_cx read_context)).
      + split; [lia|now left].
      + exact Amd64LoopAttemptExamples.first_guard_placed.
      + exact Seen.
    - exact (second_history _ _ _ _ _ _ Seen User). }
  split; [exact History|].
  apply full_transfer_decoded; try reflexivity; try assumption.
  - now intros _.
  - unfold effective_address. cbn. rewrite Z.add_0_r. apply wrap_small, get_reg_range.
  - exact (proj2 (history_policy _ _ _ _ _ _ _ _ _ _ History)).
Qed.
