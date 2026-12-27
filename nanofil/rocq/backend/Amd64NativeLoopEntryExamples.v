(** The [[capability]] of a loop argument can lose write
    permission during a poll. We connect each attempted
    store in the compiled [count_down] to the object at
    that visit. We then show that the callback which marks
    the object read-only prevents any further attempt. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64LoopAttempt Amd64NativePolicy Amd64NativeHeader Amd64NativeTransfer
  Amd64ProcedureExamples Amd64ProcedureAgreement Amd64NativeReuseExample
  Amd64NativeEntry Amd64ProcedureLoopExamples Amd64ProcedureLoopCount
  Amd64ProcedureLoopIRGuard Amd64ProcedureLoopPoll Amd64Poll Amd64NativeLoopEntry
  Amd64NativeObject Amd64NativeCaller Amd64NativeGuarantee.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Opaque repeat_code.

(** ## The object at a visit

    The caller supplies the address and the lower bound.
    The current memory supplies the end and flags. The
    correspondence can use a different memory at each
    visit, and the payload itself need not be mapped. *)

Theorem count_permission rt hs s k v m c :
  separate_count_slot s -> count_poll rt s ->
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  guard_input v m (get_reg S64 RCX s) c ->
  caller_permission s v m c 0 8 Write.
Proof.
  intros Apart Poll Seen Current.
  destruct (count_store_arguments _ _ _ _ _ Apart Poll Seen) as (Address & Base & Policy).
  unfold caller_permission. rewrite Amd64NativeReuseExample.through_rax_address.
  split; [now rewrite Z.add_0_r|]. split.
  - exact (proj1 (native_permission _ _ _ _ 8 Write 1 ltac:(lia) Base Current) Policy).
  - exact (native_live _ _ _ _ 8 Write 1 ltac:(lia) Base Current Policy).
Qed.

(** A fresh check runs immediately before the store. Its
    execution consumes eleven instructions and preserves
    the current memory and all registers except RDX. *)
Definition current_count_check rt hs code s k v :=
  exists j u, k = (j+11)%nat /\
    arrives rt hs repeat_entry code s j 26 u /\
    run_flow rt (flags_from hs j 26) count_guard u = Some (None,v,[]) /\
    check_keeps u v /\ native_policy u None 8 Write 1.

Lemma count_check_at_visit rt hs s k v :
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  current_count_check rt hs repeat_code s k v.
Proof.
  intro Seen.
  destruct (arrival_guard _ _ _ _ _ 26 count_context None 8 Write 1 k v
    count_guard_placed Seen) as (Count & u & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as (_ & Keep & Policy & _).
  exists (guard_start k count_guard),u. split.
  - change (11 <= k)%nat in Count. change (k = k - 11 + 11)%nat. lia.
  - exact (conj At (conj Flow (conj Keep Policy))).
Qed.

Definition count_operands code :=
  forall rt hs s k pc v l,
    arrives rt hs repeat_entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    pc = 37%nat /\ l = count_store /\
    current_count_check rt hs code s k v /\
    full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Write 1 /\
    (separate_count_slot s -> count_poll rt s ->
      get_reg S64 RAX v = get_reg S64 RDX s /\
      get_reg S64 RCX v = get_reg S64 RCX s /\
      forall m c, guard_input v m (get_reg S64 RCX s) c ->
        caller_permission s v m c 0 8 Write).

Theorem count_argument_operands : count_operands repeat_code.
Proof.
  intros rt hs s k pc v l Seen Line Used.
  destruct (every_count_attempt _ _ _ _ _ _ _ _ Seen Line Used)
    as (-> & -> & _ & _ & Transfer).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (count_check_at_visit _ _ _ _ _ Seen).
  - split; [exact Transfer|]. intros Apart Poll.
    destruct (count_store_arguments _ _ _ _ _ Apart Poll Seen) as (Addr & Base & _).
    split; [exact Addr|]. split; [exact Base|]. intros m c.
    exact (count_permission _ _ _ _ _ m c Apart Poll Seen).
Qed.

Theorem compiled_count_capability :
  exists ps outputs md,
    compile_allocated_checks CMCombined unchecked_repeat = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [repeat_code] /\
    final_module CMCombined unchecked_repeat = Some md /\
    access_guarantees md outputs /\
    count_operands repeat_code.
Proof.
  destruct compiled_repeat as (ps & outputs & md & Build & Forced & First & Final & _).
  destruct (compiled_attempts _ _ _ _ (or_introl Build) Forced)
    as (out & Found & _ & Guarantees).
  rewrite Final in Found. injection Found as <-.
  exists ps,outputs,md. split; [exact Build|]. split; [exact Forced|].
  split; [exact First|]. split; [exact Final|].
  exact (conj Guarantees count_argument_operands).
Qed.

(** ## Two callbacks

    The ordinary runtime for the example never returns
    from a slow poll. The second runtime sets the read-only
    bit and can overwrite all caller-saved registers. The
    proof allows any original value in the flags byte. *)

Lemma ordinary_count_poll s : count_poll count_linkage s.
Proof. intros u t Call. discriminate Call. Qed.

Lemma repeat_frame_conditions n :
  separate_count_slot (repeat_machine n) /\
  count_poll count_linkage (repeat_machine n).
Proof.
  split; [|apply ordinary_count_poll].
  change (4048 + 8 <= 8192 \/ 8192 + 8 <= 4048). lia.
Qed.

Local Lemma protection_return volatile flags u t :
  call_helper (poll_linkage volatile flags) poll_helper u = Some t ->
  t = protect volatile flags u.
Proof.
  cbn [call_helper poll_linkage]. rewrite String.eqb_refl. cbn [andb].
  destruct (accessible S8 8190 u); [now injection 1|discriminate].
Qed.

Lemma protecting_count_poll volatile flags s :
  misses_word (saved_count s) 8190 ->
  count_poll (poll_linkage volatile flags) s.
Proof.
  intros Apart u t Call Bp. rewrite (protection_return _ _ _ _ Call).
  split; [reflexivity|]. split; [reflexivity|]. cbn [bytes protect].
  apply read_write_at_apart. unfold misses_word in Apart. cbn [size_bytes]. lia.
Qed.

Lemma read_only_bit z : Z.land (wrap S8 (Z.lor z 2)) 6 <> 0.
Proof.
  intro Clear.
  pose proof (f_equal (fun x => Z.testbit x 1) Clear) as Bit.
  change (Z.testbit (Z.land (Z.lor z 2 mod 2 ^ 8) 6) 1 = false) in Bit.
  rewrite Z.land_spec, Z.mod_pow2_bits_low, Z.lor_spec in Bit by lia.
  destruct (Z.testbit z 1); discriminate.
Qed.

Lemma protection_denies volatile flags s u t :
  get_reg S64 RCX s = 8192 ->
  call_helper (poll_linkage volatile flags) poll_helper u = Some t ->
  denied_count s t.
Proof.
  intros Base Call. rewrite (protection_return _ _ _ _ Call).
  unfold denied_count, count_flags, effective_address.
  cbn [bytes protect address_base address_displacement]. rewrite Base.
  change (wrap S64 (8192 + -2)) with 8190.
  rewrite read_write_at_same. apply read_only_bit.
Qed.

(** If a later instruction is pending, the earlier call
    returned. Two visits with the same instruction count
    agree on the machine and the instruction. *)
Local Lemma earlier_poll_return rt hs s j u k pc v :
  arrives rt hs repeat_entry repeat_code s j 46 u ->
  arrives rt hs repeat_entry repeat_code s k pc v ->
  (j < k)%nat ->
  exists t, call_helper rt poll_helper u = Some t.
Proof.
  intros Call Seen.
  induction Seen as [i Entry|n i w name Prior IH At
    |n i w op sz args dst v next Prior IH At Step Next]; intro Later.
  - lia.
  - exact (IH Later).
  - destruct (Nat.eq_dec j n) as [Now|Before]; [|apply IH; lia].
    subst n. assert (Line : nth_error repeat_code 46 = Some (ins0 "call" [plt poll_helper]))
      by (vm_compute; reflexivity).
    destruct (Amd64TraceDeterminism.pending_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Call Prior Line At) as [<- <-].
    rewrite Line in At. injection At as <- <- <-.
    rewrite (procedure_helper rt _ poll_helper u) in Step by discriminate.
    destruct (call_helper rt poll_helper u) as [t|]; [exists t; reflexivity|discriminate Step].
Qed.

(** The callback updates the flags at 8190. The destination
    must miss the saved word and both frame writes must miss
    the flags. The old flags, counter and upper bound can take
    any values. *)
Theorem protecting_poll_stops_stores volatile flags hs s j u k pc v l :
  get_reg S64 RCX s = 8192 ->
  separate_count_slot s -> misses_word (saved_count s) 8190 -> separate_count_flags s ->
  arrives (poll_linkage volatile flags) hs repeat_entry repeat_code s j 46 u ->
  (j < k)%nat ->
  arrives (poll_linkage volatile flags) hs repeat_entry repeat_code s k pc v ->
  nth_error repeat_code pc = Some l -> through_rax l = false.
Proof.
  intros Base Apart Slot Origin Here Later Seen Line.
  destruct (through_rax l) eqn:Used; [|reflexivity].
  destruct (every_count_attempt _ _ _ _ _ _ _ _ Seen Line Used) as [-> _].
  destruct (earlier_poll_return _ _ _ _ _ _ _ _ Here Seen Later) as [t Call].
  pose proof (protecting_count_poll volatile flags _ Slot) as Poll.
  pose proof (protection_denies _ _ _ _ _ Base Call) as Denied.
  exfalso. exact (revoked_after_count_poll _ _ _ _ _ _ _ _
    Apart Poll Origin Here Call Denied Later Seen).
Qed.

(** The original slow-poll example satisfies the separation
    conditions. The result holds for every counter value and
    every choice of volatile registers and flags. *)
Theorem requested_stops_stores volatile flags hs n j u k pc v l :
  arrives (poll_linkage volatile flags) hs repeat_entry repeat_code (requested n) j 46 u ->
  (j < k)%nat ->
  arrives (poll_linkage volatile flags) hs repeat_entry repeat_code (requested n) k pc v ->
  nth_error repeat_code pc = Some l -> through_rax l = false.
Proof.
  apply (protecting_poll_stops_stores _ _ _ _ _ _ _ _ _ _).
  - reflexivity.
  - exact (proj1 (repeat_frame_conditions n)).
  - change (misses_word 4048 8190). unfold misses_word. lia.
  - change (misses_word 4040 8190). unfold misses_word. lia.
Qed.
