(** The pointer examples use a runtime that clobbers scratch
    registers on every call. Here we verify that this runtime
    satisfies the contracts for the store and that its frame
    supplies all the required slots.

    We let the initial presence of the [[aux]] array and the
    marking flag vary independently. The same proof then covers
    calling neither helper, calling either one and calling both. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Ops Validate.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Frame Amd64Layout Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64Aux Amd64Reload Amd64Shadow Amd64Ensure Amd64Barrier Amd64Published
  Amd64StoreFrame Amd64StoreContracts Amd64StoreEffects Amd64PointerExamples Amd64PointerStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The frame and the object

    The destination is the second word of a sixteen-byte object.
    Its old value has an address even when no array exists to
    supply the corresponding [[lower]] bound. *)

Definition sample_region := mkRegion (Oid 8192 O) 8208 Heap Live.

Definition sample_memory (present : bool) :=
  mkMem (write_at S64 zero_bytes 8200 28680)
    [sample_region; mkRegion (Oid 24576 O) 24592 Heap Live; mkRegion (Oid 28672 O) 28688 Heap Live]
    (fun x => if present && (x =? 8200) then Obj (Oid 28672 O) else CNone) (fun _ => None).

Definition sample_state (present : bool) (mark : Z) :=
  pointer_state 8200 8192 (if present then 12288 else 0)
    (if present then 28672 else 0) mark.

(** A bound on the table covers every key the emitter can ask for. *)
Local Lemma table_layout cx :
  bounded_by (cx_slots cx) (cx_size cx) -> slots_laid_out cx.
Proof. intros Bound k off. apply Bound. Qed.

(** Every offset in the example's slot table lies on an eight-byte
    boundary inside the frame. This proof covers arbitrary lookup keys. *)
Lemma pointer_frame_layout : slots_laid_out pointer_frame.
Proof.
  apply table_layout. unfold pointer_frame.
  cbn [cx_slots cx_size nm_of_list fold_left fst snd].
  repeat (apply bounded_by_add; [lia|reflexivity|]).
  intros n off H. rewrite nm_find_empty in H. discriminate.
Qed.

(** The frame occupies the last eighty bytes below address 4096.
    The mapping covers the entire frame on every path. *)
Lemma sample_frame present mark : frame_placed pointer_frame (sample_state present mark).
Proof.
  split.
  - change (80 <= 4096 < 2 ^ 64). lia.
  - intros x X. change (4096 - 80 <= x < 4096) in X.
    assert (M : ((4016 <=? x) && (x <? 4096)) = true).
    { rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
    unfold sample_state, pointer_state. cbn [mapped mkMachine]. now rewrite M.
Qed.

(** The two pointer operands have independent address and root slots. *)
Lemma sample_operands present mark :
  pointer_slot pointer_frame (sample_state present mark) (TAtom "p") 8200 8192 /\
  stored_pointer pointer_frame (sample_state present mark) (Tmp (TAtom "v")) 24584 24576.
Proof.
  split.
  - exists 8, 64. vm_compute. repeat split.
  - exists 16, 56. vm_compute. repeat split.
Qed.

(** We can check a small concrete object's contents byte by byte.
    The same argument supplies all the bounds on the IR's bytes. *)
Local Lemma mapped_bytes s m base count :
  all_mapped count (fun x => mapped s x && (bytes s x =? m_bytes m x) &&
                          (0 <=? m_bytes m x) && (m_bytes m x <? 256)) base = true ->
  forall x, base <= x < base + Z.of_nat count ->
    mapped s x = true /\ bytes s x = m_bytes m x /\ 0 <= m_bytes m x < 256.
Proof.
  intros H x X. rewrite all_mapped_spec in H.
  specialize (H (x - base) ltac:(lia)). replace (base + (x - base)) with x in H by lia.
  rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in H. tauto.
Qed.

Lemma sample_payload present mark :
  payload pointer_frame (sample_state present mark) (sample_memory present) 8192 sample_region.
Proof.
  split; [right; change (4096 <= 8192); lia|].
  apply (mapped_bytes _ _ 8192 16). vm_compute. reflexivity.
Qed.

Lemma sample_header present mark :
  header_at (set_reg S64 RCX 8192 (sample_state present mark)) 8192 sample_region false.
Proof.
  constructor; try reflexivity.
  - change (16 <= 8192 < 2 ^ 48). lia.
  - destruct present; reflexivity.
  - destruct present; reflexivity.
  - discriminate.
  - destruct present; discriminate.
Qed.

(** The object can be checked before either runtime call. In
    particular the successful check needs no installed array. *)
Lemma sample_operand present mark :
  heap_operand pointer_frame (sample_state present mark) (sample_memory present)
               8200 8 8192 (Obj (Oid 8192 O)) None.
Proof.
  apply (ObjectOperand _ _ _ _ _ (Oid 8192 O) sample_region false).
  - apply sample_header.
  - reflexivity.
  - apply sample_payload.
  - exact I.
Qed.

(** ## Meeting the helper contracts

    The model allocator installs an array at address 12288. Both
    helpers overwrite their scratch registers, so their contracts
    must use the frame to preserve the two live pointers. *)

(** The model barrier changes no memory, including the freshly
    saved array address. It satisfies the contract for any marking
    flag and any slot contents that already represent this object. *)
Local Lemma sample_barrier present s :
  frame_placed pointer_frame s -> regs s RBP = 4096 ->
  accessible S32 20480 s = true ->
  publish_space pointer_frame s (sample_memory present) 8192 sample_region false 8200 12288 ->
  barrier_contract pointer_runtime pointer_frame s (sample_memory present)
    8192 sample_region false 8200 12288 24576 32768 40 20480 (fun _ _ => True).
Proof.
  intros F R M Space. constructor.
  - exact Space.
  - intro. split; [reflexivity|]. split; [change (0 <= 20480 < 2 ^ 64); lia|].
    split; [exact M|]. right. unfold slot_address. rewrite R. lia.
  - intros. exact I.
  - intros _ call B Map BP _ _. exists (clobber_scratch call).
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [|intros; reflexivity].
      exact (frame_placed_preserved pointer_frame s (clobber_scratch call) F BP Map).
    + split; [|exact I].
      eapply (publish_space_save pointer_frame s _ _ _ _ _ _ _ 40).
      * left. unfold slot_address. rewrite R. lia.
      * exact BP.
      * exact Map.
      * exact B.
      * exact Space.
Qed.

(** The two possible initial states use the same object and
    mappings. Once the header names the array, the shadow word
    lies inside that array at offset eight. *)
Local Lemma sample_space present s :
  header_at (set_reg S64 RCX 8192 s) 8192 sample_region false ->
  payload pointer_frame s (sample_memory present) 8192 sample_region ->
  regs s RBP = 4096 -> accessible S64 8184 s = true ->
  aux_address (bytes s) 8192 = 12288 -> accessible S64 12296 s = true ->
  publish_space pointer_frame s (sample_memory present) 8192 sample_region false 8200 12288.
Proof.
  intros H Data R M Aux Shadow. constructor; try assumption.
  - change (8192 <= 8200 /\ 8200 + 8 <= 8208). lia.
  - discriminate.
  - change (0 <= 12296 < 2 ^ 64). lia.
  - right. change (8208 <= 12296). lia.
  - right. rewrite R. lia.
Qed.

(** The allocator writes six bytes in the header and returns
    the array address in `%rax`. The update touches no frame
    or data byte. *)
Local Lemma sample_allocate mark call :
  let s := sample_state false mark in
  ensure_arguments s call 32768 8192 ->
  exists t, call_helper pointer_runtime ensure_helper call = Some t /\
    helper_frame pointer_frame s t /\
    barrier_contract pointer_runtime pointer_frame t (sample_memory false)
      8192 sample_region false 8200 (get_reg S64 RAX t) 24576 32768 40 20480 (fun _ _ => True).
Proof.
  intros s [B [M [BP [_ Arg]]]].
  set (t := set_reg S64 RAX 12288 (set_bytes (install_aux (bytes s) 8192 12288)
                                               (clobber_scratch call))).
  assert (R : regs t RBP = 4096) by exact BP.
  assert (F : frame_placed pointer_frame t).
  { exact (frame_placed_preserved pointer_frame s t (sample_frame false mark) BP M). }
  assert (D : bytes t = install_aux (bytes s) 8192 12288) by reflexivity.
  exists t. split.
  - change (Some (set_reg S64 RAX 12288 (set_bytes
       (install_aux (bytes call) (get_reg S64 RSI call + 16) 12288)
       (clobber_scratch call))) = Some t).
    now rewrite B, Arg.
  - split.
    + split; [exact BP|]. split; [exact F|].
      intros x H. change (4096 - 80 <= x < 4096) in H.
      rewrite D. apply install_aux_outside. lia.
    + change (get_reg S64 RAX t) with 12288. apply sample_barrier; try assumption.
      * unfold accessible. change (mapped t) with (mapped call). rewrite M. reflexivity.
      * apply sample_space; try assumption.
        -- assert (H := install_aux_header _ _ _ _ 12288 (sample_header false mark)).
           destruct H. constructor; try assumption;
             unfold accessible; rewrite mapped_set_reg; change (mapped t) with (mapped call);
             rewrite M; reflexivity.
        -- split; [right; rewrite R; lia|]. intros x X.
           destruct (proj2 (sample_payload false mark) x X) as [Mapped [Byte Range]].
           split; [change (mapped t) with (mapped call); rewrite M; exact Mapped|]. split; [|exact Range].
           rewrite D, install_aux_outside by lia. exact Byte.
        -- unfold accessible. change (mapped t) with (mapped call). rewrite M. reflexivity.
        -- rewrite D. apply installed_address. lia.
        -- unfold accessible. change (mapped t) with (mapped call). rewrite M. reflexivity.
Qed.

(** These are all the runtime premises for the store. A preexisting
    array bypasses the allocator even when the barrier will run. *)
Theorem sample_requirements present mark :
  store_requirements pointer_runtime pointer_frame (sample_state present mark)
    (sample_memory present) (TAtom "p") 8200 8192 sample_region false
    (Tmp (TAtom "v")) 24576 32768 40 20480.
Proof.
  constructor.
  - vm_compute. reflexivity.
  - exists 32. vm_compute. split; reflexivity.
  - vm_compute. discriminate.
  - split; vm_compute; discriminate.
  - split; vm_compute; discriminate.
  - left. change (4096 - 40 + 8 <= 8192 - 16). lia.
  - reflexivity.
  - destruct present; [|intros N; exfalso; apply N; reflexivity].
    intros _. change (aux_address (bytes (sample_state true mark)) 8192) with 12288.
    apply sample_barrier; [apply sample_frame|reflexivity|reflexivity|].
    apply sample_space; [apply sample_header|apply sample_payload| | | |]; reflexivity.
  - destruct present; [intro H; change (12288 = 0) in H; discriminate|].
    intros _ call. apply sample_allocate.
Qed.

(** ## Observing the store

    The examples inspect the two arguments of each helper in order.
    We predict those calls from the initial state because this
    particular allocator changes only the header, leaving the marking
    flag alone. *)

Definition sample_calls (present : bool) (mark : Z) :=
  (if present then [] else [(ensure_helper, 32768, 8176)]) ++
  (if wrap S32 mark =? 0 then [] else [(barrier_helper, 32768, 24576)]).

Definition observe_calls (trace : calls) :=
  map (fun '(name, call) => (name, get_reg S64 RDI call, get_reg S64 RSI call)) trace.

(** The allocator installs the array in a different word from
    the marking flag. The barrier thus tests the original flag. *)
Local Lemma sample_marking present mark call ret :
  let s := sample_state present mark in
  ensure_arguments s call 32768 8192 ->
  call_helper pointer_runtime ensure_helper call = Some ret ->
  read_at S32 (bytes ret) 20480 = wrap S32 mark.
Proof.
  intros s [B [_ [_ [_ Arg]]]] H.
  change (Some (set_reg S64 RAX 12288 (set_bytes
       (install_aux (bytes call) (get_reg S64 RSI call + 16) 12288)
       (clobber_scratch call))) = Some ret) in H.
  injection H as <-. rewrite bytes_set_reg, bytes_set_bytes, B, Arg.
  transitivity (read_at S32 (bytes s) 20480).
  - apply read_at_agree. intros i I. apply install_aux_outside. lia.
  - unfold s, sample_state, pointer_state. cbn [bytes mkMachine]. apply read_write_at_same.
Qed.

Lemma sample_trace present mark trace :
  store_trace pointer_runtime (sample_state present mark) 8192 32768 24576 20480 trace ->
  observe_calls trace = sample_calls present mark.
Proof.
  intros [observed [first [second [-> [Before After]]]]].
  assert (Observe : observe_calls first =
        (if present then [] else [(ensure_helper, 32768, 8176)]) /\
        read_at S32 observed 20480 = wrap S32 mark).
  { destruct present.
    - change (first = [] /\ observed = bytes (sample_state true mark)) in Before.
      destruct Before as [-> ->]. split; [reflexivity|].
      unfold sample_state, pointer_state. cbn [bytes mkMachine]. apply read_write_at_same.
    - change (exists call ret, first = [(ensure_helper, call)] /\
                 ensure_arguments (sample_state false mark) call 32768 8192 /\
                 call_helper pointer_runtime ensure_helper call = Some ret /\
                 observed = bytes ret) in Before.
      destruct Before as [call [ret [-> [Args [Run ->]]]]]. split.
      + destruct Args as [_ [_ [_ [Thread Header]]]]. cbn [observe_calls map].
        now rewrite Thread, Header.
      + exact (sample_marking _ _ _ _ Args Run). }
  destruct Observe as [Calls Flag].
  unfold observe_calls, sample_calls in *. rewrite map_app, Calls. f_equal.
  unfold barrier_needed in After. rewrite Flag in After.
  destruct (wrap S32 mark =? 0).
  - change (second = []) in After. now rewrite After.
  - destruct After as [call [-> [Thread Lower]]].
    cbn [map]. now rewrite Thread, Lower.
Qed.

(** This instantiates the fused instruction theorem for arbitrary
    choices of undefined flags. It relates the new machine state
    to the IR memory as well as identifying the calls and arguments. *)
Theorem sample_store present mark hs :
  let s := sample_state present mark in
  let m := sample_memory present in
  let x := mkPtr 24584 (Obj (Oid 24576 O)) in
  exists t trace,
    run_flow pointer_runtime hs
      (fused_pointer_store pointer_frame (TAtom "start") 0 (TAtom "p") None
        (Tmp (TAtom "v"))) s = Some (None, t, trace) /\
    Ops.pointer_store_effects 8200 x m Validate.store_effects = Some (stored_mem m 8200 x) /\
    observe_calls trace = sample_calls present mark /\
    store_result pointer_frame s t m 8200 8192 sample_region false 24584
      (fun _ => 0) (Obj (Oid 24576 O)) 40.
Proof.
  intros s m x.
  destruct (sample_operands present mark) as [Dest Value].
  assert (Enc : frame_encodable pointer_frame) by (change (80 <= 2147483648); lia).
  assert (Input : store_inputs pointer_runtime pointer_frame s m (TAtom "p") 8200
    8192 (Tmp (TAtom "v")) x (fun _ => 0) 32768 40 20480).
  { split; [exact Value|]. split.
    - change (0 <= 24576 < 2 ^ 48 /\ 24576 mod 2 = 0 /\
                (24576 = 0 -> Obj (Oid 24576 O) = CNone)).
      split; [lia|]. split; [reflexivity|discriminate].
    - intros [i g] r Lower Region. cbn in Lower; subst i. destruct g; [|discriminate].
      change (Some sample_region = Some r) in Region.
      injection Region as <-. apply sample_requirements. }
  destruct (fused_pointer_store_correct pointer_runtime hs pointer_frame (TAtom "start")
      0 s m (TAtom "p") 8200 8192 (Obj (Oid 8192 O)) None (Tmp (TAtom "v")) x (fun _ => 0)
      32768 40 20480 pointer_frame_layout Enc (sample_frame present mark)
      Dest (sample_operand present mark) (fun _ => Input))
    as [t [trace Result]].
  change (access_res m 8200 (Obj (Oid 8192 O)) 8 Write 8) with (Some ok) in Result.
  destruct Result as (Run & IR & Calls & id & r & _ & Cap & Region & Post). injection Cap as <-.
  change (Some sample_region = Some r) in Region. injection Region as <-.
  exists t, trace. split; [exact Run|]. split; [exact IR|].
  split; [now apply sample_trace|exact Post].
Qed.
