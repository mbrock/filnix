(** Each store in the compiled countdown needs a check on
    that visit. We instantiate the heap proof with both of the
    example runtimes. The address, including any attempt to point
    into the stack, remains the caller's choice. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64NativeHeap Amd64NativeEntry
  Amd64ProcedureExamples Amd64ProcedureAgreement Amd64HalfReachExamples
  Amd64ProcedureLoopExamples Amd64ProcedureLoopCount Amd64ProcedureLoopPoll
  Amd64NativeLoopEntry Amd64NativeLoopEntryExamples Amd64NativeLoopHeap
  Amd64NativeGuarantee.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque repeat_code.

(** ## The compilation result

    Every payload access in this function uses [%rax]. We
    identify the machine instruction before asking whether
    it produces a result. *)

Definition count_heap_safety code :=
  forall rt hs s m ro c k pc v l,
    count_input rt s m ro c ->
    arrives rt hs repeat_entry code s k pc v ->
    nth_error code pc = Some l -> through_rax l = true ->
    pc = 37%nat /\ l = count_store /\ count_transfer rt hs s k v m ro c.

Theorem compiled_loop_heap :
  exists ps outputs md,
    compile_allocated_checks CMCombined unchecked_repeat = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs O = Some [repeat_code] /\
    final_module CMCombined unchecked_repeat = Some md /\
    access_guarantees md outputs /\ count_operands repeat_code /\
    count_heap_safety repeat_code.
Proof.
  destruct compiled_count_capability as (ps & outputs & md & Built & Forced & First & Final &
    Guarantees & Operands).
  exists ps,outputs,md. split; [exact Built|]. split; [exact Forced|].
  split; [exact First|]. split; [exact Final|]. split; [exact Guarantees|].
  split; [exact Operands|]. intros rt hs s m ro c k pc v l Input Seen Line Payload.
  destruct (Operands _ _ _ _ _ _ _ Seen Line Payload) as (-> & -> & _).
  split; [reflexivity|]. split; [reflexivity|].
  exact (every_count_transfer _ _ _ _ _ _ _ _ Input Seen).
Qed.

(** ## The example caller

    The stack sits below the thread record. The object starts
    at 8192. Its header and payload miss both the frame and the
    link in the thread record. *)

Definition supply_address s p := set_reg S64 RDX p s.
Definition writable_objects (_ : oid) := false.

Lemma example_region base reg :
  object_region base (m_regions half_memory) = Some reg ->
  base = global_id 8192 /\ reg = mkRegion (global_id 8192) 8208 Heap Live.
Proof.
  cbn [m_regions half_memory object_region r_id].
  destruct (oid_eqb (global_id 8192) base) eqn:Here; [|discriminate].
  apply oid_eqb_eq in Here. intro Found. injection Found as <-. auto.
Qed.

Lemma example_frame s :
  entry_bp s = 4096 -> get_reg S64 RDI s = 6144 -> count_frame half_memory s.
Proof.
  intros Stack Thread. unfold count_frame, outside_headers, effective_address.
  cbn [address_base address_displacement]. rewrite Stack, Thread.
  split; [lia|]. split; intros b reg Region;
    destruct (example_region _ _ Region) as [-> ->].
  - right. cbn [addr global_id]; lia.
  - left. vm_compute. discriminate.
Qed.

Lemma example_input rt s :
  entry_bp s = 4096 -> get_reg S64 RDI s = 6144 -> get_reg S64 RCX s = 8192 ->
  read_at S64 (bytes s) 8176 = 8208 -> read_at S8 (bytes s) 8190 = 0 ->
  mapped s = read_back_mapped ->
  count_runtime rt half_memory s ->
  count_input rt s half_memory writable_objects (Obj (global_id 8192)).
Proof.
  intros Stack Thread Base End Flags Map Runtime.
  constructor.
  - exact (example_frame _ Stack Thread).
  - intros b reg d obj Region Other Apart.
    destruct (example_region _ _ Region) as [-> _].
    destruct (example_region _ _ Other) as [-> _]. contradiction.
  - intros b reg Region. destruct (example_region _ _ Region) as [-> ->].
    constructor; try reflexivity; try discriminate.
    + cbn [addr global_id]; lia.
    + unfold accessible. cbn [mapped set_reg]. now rewrite Map.
    + exact End.
    + unfold accessible. cbn [mapped set_reg]. now rewrite Map.
    + change (Z.testbit (read_at S8 (bytes s) 8190) 2 = false). now rewrite Flags.
    + change (Z.testbit (read_at S8 (bytes s) 8190) 1 = false). now rewrite Flags.
    + unfold accessible. cbn [mapped set_reg]. now rewrite Map.
    + intro Tag. apply (f_equal (fun x => Z.testbit x 55)) in Tag. cbn beta in Tag.
      rewrite Z.land_spec in Tag.
      change (Z.testbit (read_bytes (6+2) (bytes s) 8184) (7+48) && true = true)%bool in Tag.
      rewrite <- Z.shiftr_spec, Z.shiftr_div_pow2, read_bytes_split in Tag by lia.
      change (8 * Z.of_nat 6) with 48 in Tag.
      rewrite Z.mul_comm, Z.div_add, Z.div_small, Z.add_0_l in Tag by (try apply read_bytes_range; lia).
      change (read_bytes 1 (bytes s) 8190 = 0) in Flags.
      rewrite (read_bytes_prefix 1 2) in Flags by lia.
      apply (f_equal (fun x => Z.testbit x 7)) in Flags. cbn beta in Flags.
      rewrite Z.testbit_mod_pow2 in Flags by lia.
      change (Z.testbit (read_bytes 2 (bytes s) 8190) 7 = false) in Flags.
      change (8184 + Z.of_nat 6) with 8190 in Tag. rewrite Flags in Tag. discriminate.
  - rewrite Base. exact (RegionRoot half_memory writable_objects (global_id 8192) (mkRegion (global_id 8192) 8208 Heap Live) eq_refl).
  - exact Runtime.
Qed.

Example count_input_clear p n :
  count_input count_linkage (supply_address (repeat_machine n) p)
    half_memory writable_objects (Obj (global_id 8192)).
Proof.
  apply example_input; try reflexivity. split.
  - apply ordinary_count_poll.
  - intros u t Call. discriminate Call.
Qed.

Example count_input_requested volatile flags p n :
  count_input (poll_linkage volatile flags) (supply_address (requested n) p)
    half_memory writable_objects (Obj (global_id 8192)).
Proof.
  apply example_input; try reflexivity. split.
  - apply protecting_count_poll. change (misses_word 4048 8190). unfold misses_word. lia.
  - intros u t Call _. right. eapply protection_denies; [reflexivity|exact Call].
Qed.

(** Both tests permit arbitrary loop counts and arbitrary choices
    for the undefined flags. The example uses an unaligned store,
    so even an address one byte past the start can pass. *)

Lemma count_store_range rt hs s k v :
  count_input rt s half_memory writable_objects (Obj (global_id 8192)) ->
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  8192 <= get_reg S64 RDX s <= 8200.
Proof.
  intros Input Seen. destruct (every_count_transfer _ _ _ _ _ _ _ _ Input Seen)
    as (_ & _ & Address & _).
  destruct Address as (Where & _ & i & reg & ro & E & _ & Region & _ & _ & Lo & Hi).
  destruct (example_region _ _ Region) as [Base ->]. cbn [r_end] in Hi. rewrite Base in E. cbn [addr global_id] in E. lia.
Qed.

Example no_saved_slot_attempt volatile flags hs n k v :
  ~ arrives (poll_linkage volatile flags) hs repeat_entry repeat_code
    (supply_address (requested n) 4048) k 37 v.
Proof.
  exact (saved_root_cannot_be_written _ _ _ _ _ _ _ _
    (count_input_requested volatile flags 4048 n) eq_refl).
Qed.
