(** A pointer compare and swap compares addresses. Even when the
    expected pointer carries a different [[capability]], equal
    addresses select the replacement. The instruction returns both
    words of the old pointer on either path.

    We compare the IR steps with the instructions that the register
    allocator emits. We assume a contract for the helper on a stable
    memory slot. The proof covers the calling convention and the
    [[check]]. It leaves concurrency inside the runtime to the contract. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Ops Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Flight
  Amd64Reload Amd64Access Amd64Flow Amd64IR Amd64PointerCheck Amd64Shadow
  Amd64PointerLoad Amd64PointerStore Amd64Origin Amd64AtomicSlot Amd64AtomicAccess
  Amd64ReusedCheck Amd64PointerSpan Amd64StoreFrame Amd64AllocatedHome
  Amd64AllocatedCheck Amd64AllocatedPair Amd64AllocatedPointerLoad Amd64Callee
  Amd64AllocatedAtomicLoad Amd64Guarded Amd64CmpXchgIR Amd64PointerCas.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Keeping the outgoing arguments separate

    The incoming shadow may hold a [[box]]. We check that the header,
    shadow and box are readable with the two outgoing words excluded.
    This single restriction works with every shadow representation. *)

Definition without_arguments s :=
  let sp := get_reg S64 RSP s in
  mkMachineState (regs s) (flags s) (bytes s)
    (fun p => mapped s p && ((p <? sp - 16) || (sp <=? p))) (x87 s) (xmm_bits s).

Local Lemma checked_location cx s u m a :
  scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
  ready cx u m a S64 -> a + 8 <= get_reg S64 RSP s - 16 \/ get_reg S64 RSP s <= a ->
  outside_word cx (without_arguments s) a /\
  read_at S64 (bytes s) a = load_bytes m a 8.
Proof.
  intros [M G] B A [Acc [Apart Addr]] Free.
  split; [|now rewrite <- B]. split; [rewrite <- A; apply get_reg_range|]. split.
  - apply all_mapped_spec. intros i I. apply andb_true_iff. split.
    + rewrite <- M. apply (proj1 (all_mapped_spec _ _ _) Acc i I).
    + rewrite orb_true_iff, Z.ltb_lt, Z.leb_le. cbn in I. lia.
  - rewrite (G RBP) in Apart by discriminate. exact Apart.
Qed.

Lemma cas_keeps_words cx s origin na nl call :
  origin_layout cx -> cas_saved cx s origin na nl call ->
  keeps_outside_words cx (without_arguments s) call.
Proof.
  intros [[Bottom Height] _] [R [M [_ [_ B]]]] a [Addr [Map Apart]].
  unfold accessible in Map. rewrite all_mapped_spec in Map.
  cbn [without_arguments regs mapped] in Map, Apart.
  split.
  - split; [exact Addr|]. split; [|now rewrite R].
    apply all_mapped_spec. intros i I. rewrite M.
    exact (proj1 (proj1 (andb_true_iff _ _) (Map i I))).
  - pose proof (Map 0 ltac:(cbn; lia)) as First.
    pose proof (Map 7 ltac:(cbn; lia)) as Last.
    rewrite andb_true_iff, orb_true_iff, Z.ltb_lt, Z.leb_le in First, Last.
    rewrite B. unfold stack_bytes, origin_address.
    rewrite !read_write_at_apart by (change (Z.of_nat (size_bytes S64)) with 8; unfold eight; lia).
    reflexivity.
Qed.

(** The argument stores lie below the caller's frame. All slots
    lie above the origin, and the helper preserves the frame. *)
Lemma cas_return_slots cx s origin na nl call ret :
  slots_laid_out cx -> origin_layout cx -> cas_space cx s ->
  cas_saved cx s origin na nl call -> helper_frame cx call ret ->
  restored_slots cx s ret.
Proof.
  intros L O [[_ Top] _] [R [_ [_ [_ B]]]] [T [F Pres]].
  split; [congruence|]. split; [exact F|]. intros k off K.
  rewrite <- (slot_after_origin cx s origin k off O K).
  unfold slot_address. rewrite T.
  transitivity (read_at S64 (bytes call) (regs call RBP - off)).
  - apply read_at_agree. intros j J.
    apply Pres. destruct (L _ _ K). cbn in J. lia.
  - rewrite R, B. unfold stack_bytes.
    destruct (L _ _ K). rewrite !read_write_at_apart by (cbn; lia). reflexivity.
Qed.

(** ## What the helper must do

    The IR compares the address in the old pointer with the expected
    address. On a match it updates both parts of the slot. On a
    mismatch it leaves the IR memory unchanged, even if the helper
    changed the representation in [[aux]]. *)

Definition cas_choice old expected replacement :=
  if ptr_addr old =? ptr_addr expected then replacement else old.

Definition cas_memory m a expected replacement :=
  if ptr_addr (loaded_ptr m a) =? ptr_addr expected
  then store_atomic m a replacement else m.

Lemma cas_ir m a c expected replacement :
  atomic_addr m a = load_bytes m a 8 ->
  access_res m a c 8 Write 8 = Some ok ->
  Ops.cas_res CasP P m a c (WPtr expected) (WPtr replacement) =
    Some (RVal (WPtr (loaded_ptr m a)),cas_memory m a expected replacement).
Proof.
  intros Same Pass. unfold Ops.cas_res, cas_memory. cbn [cas_bytes loaded_ptr ptr_addr].
  rewrite Pass, Same. destruct (load_bytes m a 8 =? ptr_addr expected); reflexivity.
Qed.

Lemma cas_readback cx t m base a c expected replacement symbols :
  let x := cas_choice (loaded_ptr m a) expected replacement in
  let m' := cas_memory m a expected replacement in
  atomic_addr m a = load_bytes m a 8 ->
  access_res m a c 8 Write 8 = Some ok -> 0 <= ptr_addr replacement < size_modulus S64 ->
  atomic_pair cx t base a (ptr_addr x) (native_lower symbols (ptr_cap x)) ->
  Ops.pointer_load_effects m' a Validate.atomic_load_effects = Some x /\
  atomic_slot cx t m' base a symbols.
Proof.
  intros x m' Same Pass Fit. unfold x, m', cas_choice, cas_memory.
  destruct (ptr_addr (loaded_ptr m a) =? ptr_addr expected); intro Pair.
  - destruct (atomic_write_readback cx t m base a c replacement symbols Pass Fit Pair)
      as [after [_ [Store Post]]].
    change (Some (store_atomic m a replacement) = Some after) in Store.
    injection Store as <-. exact Post.
  - exact (conj (stable_read _ _ Same) (conj Same Pair)).
Qed.

(** The helper receives a complete pointer for each operand and
    returns the previous pointer. It may change scratch registers,
    allocate a box or install an auxiliary array. *)
Definition cas_contract rt cx s a base origin thread old expected replacement symbols :=
  let lower x := native_lower symbols (ptr_cap x) in
  let chosen := cas_choice old expected replacement in
  forall call,
    cas_entry cx a base origin thread (ptr_addr expected) (lower expected)
      (ptr_addr replacement) (lower replacement) call ->
    cas_saved cx s origin (ptr_addr replacement) (lower replacement) call ->
    16 <= base < 2 ^ 48 -> base <= a -> a mod 8 = 0 ->
    atomic_pair cx call base a (ptr_addr old) (lower old) ->
    exists ret, call_helper rt cas_symbol call = Some ret /\
      helper_frame cx call ret /\ callee_preserved call ret /\
      get_reg S64 RSP ret = get_reg S64 RSP call /\
      get_reg S64 RAX ret = ptr_addr old /\ get_reg S64 RDX ret = lower old /\
      atomic_pair cx ret base a (ptr_addr chosen) (lower chosen).

Local Lemma saved_after_check cx s u origin na nl call :
  scratch_only s u -> bytes u = bytes s ->
  cas_saved cx u origin na nl call -> cas_saved cx s origin na nl call.
Proof.
  intros [M G] B [R [Map [SP [Keep Bytes]]]].
  unfold origin_address, get_reg in *. rewrite G in R, SP by discriminate.
  rewrite (G RBP), (G RSP) in Bytes by discriminate.
  rewrite M in Map. rewrite B in Bytes.
  split; [exact R|]. split; [exact Map|]. split; [exact SP|]. split; [|exact Bytes].
  intros r H. rewrite (Keep r H). apply G; destruct r; discriminate.
Qed.

(** ## A checked exchange

    The successful check authorizes a write to an aligned pointer
    slot. Only this branch needs space for arguments or a working
    helper. A failed check skips all of the argument moves. *)

Definition cas_post rt rc s d l root m a base origin thread old expected replacement symbols t trace :=
  let cx := rc_cx rc in
  let lower x := native_lower symbols (ptr_cap x) in
  let m' := cas_memory m a expected replacement in
  exists call ret,
    trace = [(cas_symbol,call)] /\
    cas_entry cx a base origin thread (ptr_addr expected) (lower expected)
      (ptr_addr replacement) (lower replacement) call /\
    cas_saved cx s origin (ptr_addr replacement) (lower replacement) call /\
    call_helper rt cas_symbol call = Some ret /\
    restored_slots cx s ret /\ callee_preserved s ret /\
    get_reg S64 RSP t = get_reg S64 RSP s /\
    allocated_load_result rc ret t d l root (ptr_addr old) (lower old) /\
    Ops.pointer_load_effects m' a Validate.atomic_load_effects = Some (cas_choice old expected replacement) /\
    atomic_slot cx t m' base a symbols.

Theorem allocated_pointer_cas_pair ge cfg b rest j env m p q earlier side d e v
    rt hs rc i s a base c symbols origin thread l root expected replacement n rights al :
  let cx := rc_cx rc in
  supported_check n al -> covers_operand (Validate.XCas CasP) Write n rights al ->
  test_inputs env p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
  let env' := put q (WPtr (mkPtr a c)) env in
  let old := loaded_ptr m a in
  let lower x := native_lower symbols (ptr_cap x) in
  (access_res m a c n rights al = Some ok ->
    value_x ge env' P e = Some (WPtr expected) /\
    value_x ge env' P v = Some (WPtr replacement) /\
    allocated_source rc s e (ptr_addr expected) (lower expected) /\
    allocated_source rc s v (ptr_addr replacement) (lower replacement) /\
    pointer_destination rc d l root /\
    origin_layout cx /\ call_origin rt cx origin /\ thread_slot cx s thread /\
    cas_space cx s /\ (a + 8 <= get_reg S64 RSP s - 16 \/ get_reg S64 RSP s <= a) /\
    stable_shadow cx (without_arguments s) m base a (ptr_addr old) (lower old) /\
    cas_contract rt cx s a base origin thread old expected replacement symbols) ->
  allocated_pair_agrees ge cfg b rest j env m (aligned_test p q earlier side n rights al)
    (Let d P (RawCas CasP 0) [Tmp q; e; v]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al)
    (put d (WPtr old) env') (cas_memory m a expected replacement)
    (cas_post rt rc s d l root m a base origin thread old expected replacement symbols).
Proof.
  intros cx N Cover Env L E F Ptr Heap env' old lower Valid.
  refine (allocated_pair ge cfg b rest j env m p q earlier side _
    (ACas d P CasP 0 (AtValue (Tmp p)) e v) rt hs rc i s a base c S64 n rights al
    _ _ _ N (proj1 Cover) Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - apply (skips_access _ _ _ p); [exact N|reflexivity].
  - intro Access.
    destruct (Valid Access) as [Ex [New [X [Y [Dest [O [Link [Thread [Space [Free [[Same Shadow] Helper]]]]]]]]]]].
    destruct (pointer_in_span _ _ _ _ _ _ _ _ _ _ Write Cover Heap Access)
      as [Pass [Word Range]].
    destruct (pointer_bounds _ _ _ _ _ _ _ _ Word Pass) as [_ [Le Al]].
    split.
    + refine (cas_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (allocated_address_exact _ _ _ _ _ Ptr) _ Ex New (cas_ir _ _ _ _ _ Same Pass)).
      unfold env'. now rewrite lookup_put_name, term_eqb_refl.
    + intros u Keep B A C Ready.
      destruct (checked_location _ _ _ _ _ Keep B A Ready Free) as [Data Addr].
      pose proof (allocated_source_preserved _ _ _ _ _ _ Keep B X) as Xu.
      pose proof (allocated_source_preserved _ _ _ _ _ _ Keep B Y) as Yu.
      destruct Keep as [M G].
      assert (BP : regs u RBP = regs s RBP) by (apply G; discriminate).
      assert (SP : get_reg S64 RSP u = get_reg S64 RSP s) by
        (unfold get_reg; rewrite G by discriminate; reflexivity).
      pose proof (frame_placed_preserved cx s u F BP M) as Placed.
      assert (T : thread_slot cx u thread).
      { unfold thread_slot, slot_address. now rewrite BP, B. }
      assert (Room : cas_space cx u).
      { unfold cas_space, accessible in *. now rewrite BP, SP, M. }
      destruct (allocated_pointer_cas rt (advance hs (allocated_prefix rc p side n rights al))
        rc u a base origin thread e _ _ v _ _ d l root L E Placed O Link Room A C T Xu Yu Dest)
        as [call [Args [Saved Resume]]].
      pose proof (saved_after_check _ _ _ _ _ _ _ (conj M G) B Saved) as Before.
      assert (Pair : atomic_pair cx call base a (ptr_addr old) (lower old)).
      { apply (atomic_pair_kept _ _ _ _ _ _ _ (cas_keeps_words _ _ _ _ _ _ O Before)).
        exact (conj Data (conj Addr Shadow)). }
      destruct (Helper call Args Before Range Le Al Pair)
        as [ret [Return [Frame [Callee [Stack [R [D After]]]]]]].
      pose proof (cas_return_slots _ _ _ _ _ _ _ L O Space Before Frame) as Slots.
      destruct (Resume ret Return (proj1 (proj2 Frame)) Stack) as [t [Run [Result Restored]]].
      rewrite R, D in Result. rewrite SP in Restored.
      destruct (allocated_source_range _ _ _ _ _ Y) as [Fit _].
      pose proof (atomic_pair_kept _ _ _ _ _ _ _
         (allocated_flight_keeps_words _ _ _ _ _ _ _ _ L Result) After) as Final.
      exists t, [(cas_symbol,call)]. split; [exact Run|].
      exists call, ret. split; [reflexivity|]. split; [exact Args|]. split; [exact Before|].
      split; [exact Return|]. split; [exact Slots|]. split.
      * destruct Before as [_ [_ [_ [Homes _]]]]. exact (callee_preserved_trans _ _ _ Homes Callee).
      * split; [exact Restored|]. split; [exact Result|].
        exact (cas_readback _ _ _ _ _ _ _ _ _ Same Pass Fit Final).
Qed.
