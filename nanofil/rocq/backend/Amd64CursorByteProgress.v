(** The byte function stores a word and reads one of its
    bytes. If the machine can write all eight bytes, then
    the later load also has a mapped address. We use the
    address that the allocator recovered from the caller
    at each instruction.

    We start at the actual store, after the permission
    check. The next block reuses that [[proof]]. The
    machine reaches the return after seven instructions
    in either form of the store. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditDecode Amd64AuditEffect Amd64AuditAccess
  Amd64AuditCheck Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64ByteFamily Amd64ByteCertificate Amd64LocationByte Amd64LocationPermission
  Amd64LocationEntry Amd64CursorProgress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The instructions after the guard

    Both encodings write eight bytes through [%rax].
    The label consumes no flag choice. After that label
    we find the same sequence of memory operands in both
    layouts, even at displacement zero. *)

Definition word_destination := Operand (mkAddress RAX 0) 8 Write.
Definition byte_source_operand := Operand (mkAddress RAX 0) 1 Read.

Lemma byte_store_progress form d :
  fits_store form = true -> 0 <= d < 8 ->
  progress_at (byte_template form d) (byte_store_pc form) = Some word_destination.
Proof.
  intros Fits Range. destruct form as [i|i].
  - destruct (store_decode _ Fits) as (name & suffix & args & Here & Dec).
    unfold progress_at. cbn [byte_store_pc].
    rewrite (store_position _ _ Range), Here, Dec.
    cbn [store_opcode falls_through]. cbn [fits_store] in Fits.
    now rewrite Fits.
  - each_byte d Range; vm_compute; reflexivity.
Qed.

Definition byte_exit_pc form := (byte_reuse_pc form + 5)%nat.

Lemma byte_suffix_progress form d :
  let code := byte_template form d in
  let first := byte_store_pc form in
  let reuse := byte_reuse_pc form in
  0 <= d < 8 ->
  unique_labels code = true /\
  nth_error code (S first) = Some (Label (LSym ".Lread_byte.next")) /\
  progress_at code (S (S first)) = Some Registers /\
  S (S (S first)) = reuse /\
  progress_at code reuse = Some Registers /\
  progress_at code (S reuse) = Some byte_source_operand /\
  progress_at code (S (S reuse)) = Some Registers /\
  progress_at code (S (S (S reuse))) = Some Registers /\
  nth_error code (S (S (S (S reuse)))) = Some (Ins "leave" None []) /\
  nth_error code (S (S (S (S (S reuse))))) = Some (Ins "ret" None []).
Proof.
  cbv zeta. intros Range. destruct form as [i|i]; each_byte d Range; vm_compute; repeat split.
Qed.

(** ## The selected byte

    A successful check places the whole word inside
    an object. The upper bound on objects prevents the
    byte offset from wrapping the machine address. *)

Lemma mapped_argument_byte w d :
  well_placed byte_bounds w -> argument_can_store w ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true ->
  0 <= d < 8 ->
  accessible S8 (raw_address (get_reg S64 RDX (initial w)) d) (initial w) = true.
Proof.
  intros Layout Grant Word Range.
  destruct (root_payload _ _ RCX _ _ _ _ Layout (or_introl eq_refl) Grant)
    as (root & reg & _ & Found & _ & Upper & _).
  pose proof (small_objects _ _ Layout _ _ Found) as Limit.
  pose proof (get_reg_range S64 RDX (initial w)) as Bounds.
  unfold raw_address. rewrite Z.mod_small by lia.
  unfold accessible in *. rewrite all_mapped_spec in Word.
  apply all_mapped_spec. intros i I. change (0 <= i < 1) in I.
  rewrite <- Z.add_assoc. apply Word. change (0 <= d + i < 8). lia.
Qed.

Lemma byte_store_to_load n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
    tick (byte_store_pc (choose_store n)) v ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true ->
  exists u, arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
    (tick + 3) (S (byte_reuse_pc (choose_store n))) u /\
    bytes_available (mapped (initial w)) u byte_source_operand.
Proof.
  intros Range Layout Poll Seen Word.
  pose proof (byte_abi n d Range) as ABI.
  pose proof (byte_store_progress _ _ (store_fits n) Range) as Store.
  destruct (byte_suffix_progress (choose_store n) _ Range)
    as (_ & LabelAt & Add & Where & LeaAt & _).
  destruct (byte_store_inputs _ _ _ _ _ _ _ Range Layout Poll Seen)
    as (Address & _ & _ & Check).
  rewrite Address in Check.
  assert (Ready : bytes_available (mapped (initial w)) v word_destination).
  { cbn [bytes_available word_destination]. rewrite base_operand, Address. exact Word. }
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Seen Store Ready) as [s Next].
  pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Next LabelAt) as Start.
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Start Add I) as [t Added].
  rewrite Where in Added.
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Added LeaAt I) as [u Load].
  exists u. split.
  - replace (tick + 3)%nat with (S (S (S tick))) by lia. exact Load.
  - destruct (byte_load_inputs _ _ _ _ _ _ _ Range Layout Poll Load) as (Source & _).
    cbn [bytes_available byte_source_operand]. rewrite base_operand, Source.
    exact (mapped_argument_byte _ _ Layout Check Word Range).
Qed.

(** ## Returning to the caller

    At the store we only need the map for the word,
    the saved frame pointer and the return address. To
    start from entry we also need the caller's stack and
    thread record for the prologue. *)

Theorem byte_after_store n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
    tick (byte_store_pc (choose_store n)) v ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true ->
  accessible S64 (sp w - 8) (initial w) = true ->
  accessible S64 (sp w) (initial w) = true ->
  exists u target t fuel before,
    arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w)
      (tick + 7) (byte_exit_pc (choose_store n)) u /\
    procedure_step rt (hs (tick + 7)%nat (byte_exit_pc (choose_store n)))
      (Ins "ret" None []) u = Some (Stop (Returned target),t) /\
    restored byte_bounds w target t /\ List.length before = (tick + 7)%nat /\
    run_loop fuel rt hs byte_entry (byte_template (choose_store n) d) (initial w) =
      Some (Returned target,t,before ++ [(Z.of_nat (byte_exit_pc (choose_store n)),t)]).
Proof.
  intros Range Layout Poll Seen Word Saved Caller.
  pose proof (byte_abi n d Range) as ABI.
  destruct (byte_suffix_progress (choose_store n) _ Range)
    as (Unique & _ & _ & _ & _ & ReadAt & Move & Clear & Pop & Ret).
  destruct (byte_store_to_load _ _ _ _ _ _ _ Range Layout Poll Seen Word) as (s & Read & Map).
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Read ReadAt Map) as [x Loaded].
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Loaded Move I) as [y Moved].
  destruct (progress_next _ _ _ _ _ _ _ _ _ _ ABI Layout Poll Moved Clear I) as [z Done].
  pose proof (abi_finish _ _ _ _ _ _ _ _ _ ABI Layout Poll Unique Done Pop Ret Saved Caller)
    as Result.
  unfold byte_exit_pc. rewrite !Nat.add_succ_r, !Nat.add_0_r in *. exact Result.
Qed.

Theorem byte_native_returns n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  byte_ready w -> argument_can_store w ->
  accessible S64 (get_reg S64 RDX (initial w)) (initial w) = true ->
  exists fuel target t trace,
    run_loop fuel rt hs byte_entry (byte_template (choose_store n) d) (initial w) =
      Some (Returned target,t,trace) /\ restored byte_bounds w target t.
Proof.
  intros Range Layout Poll Ready Pass Map.
  destruct (byte_store_reached n _ _ _ hs Range Layout Poll Ready Pass) as (tick & v & Seen).
  destruct (byte_after_store _ _ _ _ _ _ _ Range Layout Poll Seen Map
    (frame_mapped _ (initial w) (sp w - 8) Ready eq_refl ltac:(lia) ltac:(lia))
    (frame_mapped _ (initial w) (sp w) Ready eq_refl ltac:(lia) ltac:(lia)))
    as (u & target & t & fuel & before & _ & _ & Restored & _ & Run).
  do 4 eexists. exact (conj Run Restored).
Qed.
