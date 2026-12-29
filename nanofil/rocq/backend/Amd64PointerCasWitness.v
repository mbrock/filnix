(** The exchange example runs a model helper over an existing
    [[box]]. We prove that it meets the helper contract for every
    admissible call from the example's frame. We then apply the
    checked exchange theorem to both outcomes of the comparison. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Checks Amd64Compiled Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Access
  Amd64Flow Amd64IR Amd64Aux Amd64Origin Amd64Shadow Amd64PointerLoad
  Amd64PointerExamples Amd64StoreWitness Amd64AtomicSlot Amd64AllocatedHome
  Amd64Callee Amd64AllocatedPair Amd64AllocatedPointerLoad Amd64Procedure
  Amd64ProcedureTripIR Amd64PointerCas Amd64PointerCasPair Amd64PointerCasExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The state after the prologue

    The first twenty-four instructions save the caller's registers,
    publish the frame and move the three incoming pointers to their
    homes. The next line is the label for the entry block. *)

Local Fixpoint straight_line hs ls s :=
  match ls with
  | [] => Some s
  | l :: rest =>
      match procedure_step exchange_runtime (hs O) l s with
      | Some (Continue None,t) => straight_line (fun i => hs (S i)) rest t
      | _ => None
      end
  end.

Definition wanted (hit : bool) := if hit then 28680 else 28672.
Definition exchange_prologue hs hit :=
  straight_line hs (firstn 24 (skipn 5 exchange_code)) (exchange_machine 8200 (wanted hit)).
Definition exchange_state hs hit :=
  match exchange_prologue hs hit with
  | Some t => t
  | None => exchange_machine 8200 (wanted hit)
  end.

Example exchange_prologue_runs hs hit :
  exchange_prologue hs hit = Some (exchange_state hs hit) /\
  nth_error exchange_code 29 = Some (label ".Lexchange.entry").
Proof.
  assert (Done : match exchange_prologue hs hit with Some _ => True | _ => False end).
  { destruct hit; vm_compute; exact I. }
  split; [unfold exchange_state; destruct (exchange_prologue hs hit); tauto|vm_compute; reflexivity].
Qed.

Local Definition cx := rc_cx exchange_context.

Local Lemma exchange_layout : slots_laid_out cx /\ origin_layout cx.
Proof.
  assert (Table : bounded_by (cx_slots cx) 72).
  { unfold cx, exchange_context. cbn [rc_cx cx_slots nm_of_list fold_left fst snd].
    repeat (apply bounded_by_add; [lia|reflexivity|]).
    intros n off H. rewrite nm_find_empty in H. discriminate. }
  split.
  - intros k off K. destruct (Table _ _ K). change (8 <= off <= 96 /\ off mod 8 = 0). lia.
  - split; [change (16 <= 88 <= 96); lia|]. intros k off K.
    exact (proj2 (proj1 (Table _ _ K))).
Qed.

Local Lemma exchange_bp hs hit : regs (exchange_state hs hit) RBP = 4096.
Proof. destruct hit; vm_compute; reflexivity. Qed.

Local Lemma exchange_frame hs hit : frame_placed cx (exchange_state hs hit).
Proof.
  unfold frame_placed. rewrite exchange_bp. change (cx_size cx) with 96.
  split; [change (96 <= 4096 < 2 ^ 64); lia|].
  assert (Map : all_mapped 96 (mapped (exchange_state hs hit)) 4000 = true)
    by (destruct hit; vm_compute; reflexivity).
  rewrite all_mapped_spec in Map. intros x X.
  specialize (Map (x - 4000) ltac:(change (0 <= x - 4000 < 96); lia)).
  replace (4000 + (x - 4000)) with x in Map by lia. exact Map.
Qed.

Local Lemma exchange_operand hs hit :
  heap_operand cx (exchange_state hs hit) (trip_memory 12288) 8200 8 8192 (Obj (global_id 8192)) None.
Proof.
  apply (ObjectOperand _ _ _ _ _ (global_id 8192) sample_region false).
  - constructor; destruct hit; vm_compute; repeat split; discriminate.
  - reflexivity.
  - split; [right; rewrite exchange_bp; cbn [addr global_id]; lia|].
    apply (Amd64StoreWitness.mapped_bytes _ _ 8192 16). destruct hit; vm_compute; reflexivity.
  - exact I.
Qed.

(** ## The helper reads the arguments

    The tag in the shadow locates the box. We recover the replacement
    words from the outgoing arguments, so the helper proof never
    assumes that the two incoming stack words survived. *)

Definition original := mkPtr 28680 (Obj (global_id 28672)).
Definition replacement := mkPtr 24584 (Obj (global_id 24576)).
Definition expected hit := mkPtr (wanted hit) CNone.

Local Definition exchanged_bytes (hit : bool) b :=
  if hit then write_at S64 (write_at S64 (write_at S64 b 36872 24576) 36864 24584) 8200 24584
  else b.

Local Lemma boxed_result hs hit call :
  cas_entry cx 8200 8192 49152 32768 (wanted hit) 0 24584 24576 call ->
  cas_saved cx (exchange_state hs hit) 49152 24584 24576 call ->
  boxed_exchange call =
  set_reg S64 RDX 28672 (set_reg S64 RAX 28680
    (set_bytes (exchanged_bytes hit (bytes call)) (clobber_scratch call))).
Proof.
  intros [_ [A [B [_ [W [_ [_ [_ [_ [N [L _]]]]]]]]]]] [_ [_ [_ [_ Bytes]]]].
  unfold boxed_exchange. rewrite A, B, W, N, L.
  assert (Box : read_at S64 (bytes call) (aux_address (bytes call) 8192 + (8200 - 8192)) - 1
                = 36864) by (rewrite Bytes; destruct hit; vm_compute; reflexivity).
  assert (Old : read_at S64 (bytes call) 36864 = 28680)
    by (rewrite Bytes; destruct hit; vm_compute; reflexivity).
  assert (Low : read_at S64 (bytes call) (36864 + 8) = 28672)
    by (rewrite Bytes; destruct hit; vm_compute; reflexivity).
  rewrite Box, Old, Low. destruct hit; reflexivity.
Qed.

Lemma exchange_contract hs hit :
  cas_contract exchange_runtime cx (exchange_state hs hit) 8200 8192 49152 32768
    original (expected hit) replacement (fun _ => 0).
Proof.
  intros call Args Saved _ _ _ _.
  exists (boxed_exchange call). split; [reflexivity|].
  rewrite (boxed_result hs hit call Args Saved).
  destruct Saved as [BP [M [_ [_ B]]]]. split.
  - split; [reflexivity|]. split.
    + exact (frame_placed_preserved _ _ _ (exchange_frame hs hit) BP M).
    + intros x X. rewrite BP, exchange_bp in X. change (4000 <= x < 4096) in X.
      change (exchanged_bytes hit (bytes call) x = bytes call x).
      destruct hit; [|reflexivity]. unfold exchanged_bytes, write_at.
      rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; lia).
      reflexivity.
  - split; [intros r H; destruct r; try discriminate H; reflexivity|].
    do 3 (split; [reflexivity|]).
    unfold atomic_pair, atomic_shadow, outside_word, accessible.
    rewrite !mapped_set_reg, !mapped_set_bytes, !regs_set_reg_other, !regs_set_bytes,
      !bytes_set_reg, !bytes_set_bytes by discriminate.
    cbn [clobber_scratch mkMachine regs mapped]. rewrite BP, M, B.
    clear BP M B Args. destruct hit; vm_compute; repeat split; try discriminate; right; discriminate.
Qed.

(** ## Instantiating the checked pair

    Pizlonation inserts one check in front of the exchange. Its
    proof temporary disappears during fusion. Both inputs pass the
    check, so the contract above must supply the actual return. *)

Definition exchange_guard :=
  aligned_test (TAtom "dst") (TAtom "chk0") (TAtom "dst") None 8 Write 8.

Definition exchange_raw :=
  Let (TAtom "old") P (RawCas CasP 0)
    [Tmp (TAtom "chk0"); Tmp (TAtom "expected"); Tmp (TAtom "replacement")].

Definition checked_exchange :=
  mkFunc (TAtom "exchange") (TAtom "export") (RClass P)
    [(P,TAtom "dst"); (P,TAtom "expected"); (P,TAtom "replacement")]
    [mkBlock (TAtom "entry") [] [exchange_guard; exchange_raw] (JRet (Tmp (TAtom "old")))].

Example exchange_module :
  final_module CMCombined unchecked_exchange = Some [IFunc checked_exchange] /\
  access_res (trip_memory 12288) 8200 (Obj (global_id 8192)) 8 Write 8 = Some ok.
Proof. vm_compute. split; reflexivity. Qed.

Definition exchange_env hit :=
  [(TAtom "dst",WPtr (mkPtr 8200 (Obj (global_id 8192))));
   (TAtom "expected",WPtr (expected hit));
   (TAtom "replacement",WPtr replacement)].

Local Lemma exchange_old : loaded_ptr (trip_memory 12288) 8200 = original.
Proof. vm_compute. reflexivity. Qed.

Local Lemma exchange_inputs hs hit :
  allocated_pointer exchange_context (exchange_state hs hit) (TAtom "dst") 8200 8192 /\
  allocated_pointer exchange_context (exchange_state hs hit) (TAtom "expected") (wanted hit) 0 /\
  allocated_pointer exchange_context (exchange_state hs hit) (TAtom "replacement") 24584 24576.
Proof.
  split.
  - split; [exists (PmReg HRbx)|exists 72]; destruct hit; vm_compute; split; reflexivity.
  - split.
    + split; [exists (PmReg HR12)|exists 64]; destruct hit; vm_compute; split; reflexivity.
    + split; [exists (PmReg HR13)|exists 56]; destruct hit; vm_compute; split; reflexivity.
Qed.

Theorem exchange_pair ge cfg hs hit :
  let m := trip_memory 12288 in
  let env := exchange_env hit in
  let s := exchange_state hs hit in
  let env' := put (TAtom "chk0") (WPtr (mkPtr 8200 (Obj (global_id 8192)))) env in
  allocated_pair_agrees ge cfg (TAtom "entry") [] (JRet (Tmp (TAtom "old")))
    env m exchange_guard exchange_raw exchange_runtime hs exchange_context 0 s
    (Some ok) (failure_label_aligned cx 8 Write 8)
    (put (TAtom "old") (WPtr original) env') (cas_memory m 8200 (expected hit) replacement)
    (cas_post exchange_runtime exchange_context s (TAtom "old") (PmReg HR10) 48 m
      8200 8192 49152 32768 original (expected hit) replacement (fun _ => 0)).
Proof.
  intros m env s env'. destruct exchange_layout as [Layout Origin].
  destruct (exchange_inputs hs hit) as [Ptr [X Y]].
  rewrite <- exchange_old, <- (proj2 exchange_module).
  refine (allocated_pointer_cas_pair ge cfg _ [] _ env m
    (TAtom "dst") (TAtom "chk0") (TAtom "dst") None (TAtom "old")
    (Tmp (TAtom "expected")) (Tmp (TAtom "replacement")) exchange_runtime hs
    exchange_context 0 s 8200 8192 (Obj (global_id 8192)) (fun _ => 0) 49152 32768
    (PmReg HR10) 48 (expected hit) replacement 8 Write 8
    _ _ _ Layout _ (exchange_frame hs hit) Ptr (exchange_operand hs hit) _).
  - unfold supported_check. lia.
  - vm_compute. repeat split; discriminate.
  - split; [reflexivity|exact I].
  - change (96 <= 2147483648). lia.
  - intro Pass. split; [reflexivity|]. split; [reflexivity|].
    split; [exact X|]. split; [exact Y|]. split.
    + vm_compute. repeat split; discriminate.
    + split; [exact Origin|]. split; [vm_compute; repeat split; discriminate|].
      split; [exists 8; destruct hit; vm_compute; split; reflexivity|].
      split; [destruct hit; vm_compute; repeat split; discriminate|].
      split; [right; destruct hit; vm_compute; discriminate|].
      unfold m. rewrite exchange_old. split; [|exact (exchange_contract hs hit)].
      clear X Y Ptr. destruct hit; vm_compute; repeat split; try discriminate; right; discriminate.
Qed.
