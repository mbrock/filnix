(** We prove that an authorized address in RAX
    suffices for the allocated word loads and stores.
    A load may take the pointer register at its last use.
    A spilled destination instead needs a second store
    into the [[frame]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof
  Amd64EmitHomes Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64EmitLiteral Amd64EmitWordStep Amd64WordAddress Amd64ByteFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Writing a scalar result

    The live set determines which register origins the
    next instruction needs. We check the destination
    against that smaller set, so a last use may overwrite
    the register that supplied its address. *)

Lemma load_releases k post r :
  weaker k post = true -> known_reg (words post) r = None ->
  weaker (propagate (Ordinary (ILoad S64 (mkAddress RAX 0) r)) None k) post = true.
Proof.
  intros Before Unknown. rewrite knowledge_order in *.
  destruct Before as [[Regs Slots] Claims].
  split; [split|exact Claims]; [|exact Slots].
  intros q o Have. change (known_reg (remember_reg (words k) r
    (load_origin (words k) (mkAddress RAX 0))) q = Some o).
  rewrite remember_other; [now apply Regs|]. intros ->. congruence.
Qed.

Lemma into_rax a code cx table pc k post :
  authorized_rax k 8 Read -> weaker k post = true ->
  known_reg (words post) RAX = None ->
  segment a code cx table pc k [ins "mov" "q" [mem 0 "rax";reg "rax"]]
    [Some k] (Some post).
Proof.
  intros Access Less Unknown.
  set (op := Ordinary (ILoad S64 (mkAddress RAX 0) RAX)).
  assert (Permit : permission a k op = Some None).
  { exact (rax_permission _ _ op _ _ eq_refl eq_refl eq_refl Access). }
  eapply segment_weaken; [|exact (load_releases _ _ _ Less Unknown)].
  apply segment_next.
  eapply (explain_instruction _ _ _ _ _ k _ op); [reflexivity|apply learned_extends|].
  unfold local_transfer. now rewrite Permit.
Qed.

Definition load_rows rc d (k post : knowledge) :=
  match nm_find d (rc_reg rc) with
  | Some _ => [Some k]
  | None => [Some k;Some post]
  end.

Lemma allocated_load a rc n f p code table pc cs keep off d :
  placed_words a rc n f p -> scalar f d ->
  (keep = true -> apart rc p d) ->
  authorized_rax (at_address rc p cs off) 8 Read ->
  let k := at_address rc p cs off in
  let post := word_state rc p keep cs in
  segment a code (rc_cx rc) table pc k (rraw_load rc LdL L d)
    (load_rows rc d k post) (Some post).
Proof.
  intros [Active Layout] Scalar Separate Access k post.
  destruct (scalar_home _ _ _ Layout d Scalar) as [Home _].
  assert (Less : weaker k post = true).
  { eapply weaken_again; [apply release_address|].
    apply (smaller_state f); [exact Layout|reflexivity|apply incl_refl]. }
  unfold load_rows, usable_home in *.
  cbn [rraw_load load_op]. destruct (nm_find d (rc_reg rc)) as [h|] eqn:Place.
  - assert (Unknown : known_reg (words post) (home_register h) = None).
    { apply written_scalar; [exact Home|]. intro Live. exact (Separate Live _ Place). }
    eapply segment_weaken; [|exact (load_releases _ _ _ Less Unknown)].
    apply segment_next. exact (data_explained _ _ _ _ _ Read h Access).
  - destruct Home as (slot_d & At & Valid). unfold slot_store, with_slot. rewrite At.
    eapply (segment_join _ _ _ _ _ _ _ [Some k] post _ [Some post]).
    + apply into_rax; [exact Access|exact Less|].
      apply scratch_register; [reflexivity|now left].
    + apply (scratch_write _ _ _ _ _ _ _ _ RAX); [apply in_frame| |reflexivity|].
      * exact (active_range _ _ _ _ Active (proj1 Valid)).
      * exact (scalar_clear _ _ _ _ _ _ _ _ Layout (active_ready _ _ _ Active) Scalar At Valid).
Qed.


(** ## Storing a register, a spill or a constant

    A spilled value first moves through RDX. A constant
    can need the same scratch register when it does not
    fit in a store immediate. In both cases the store
    still uses the address in RAX. *)

Definition store_rows rc (k : knowledge) v :=
  match v with
  | Tmp d =>
      match nm_find d (rc_reg rc) with
      | Some _ => [Some k]
      | None => [Some k;Some k]
      end
  | Const x => literal_rows k k (choose_store x)
  | Global _ => []
  end.

Lemma literal_lines rc x :
  rraw_store rc Wl (Const x) = store_lines (choose_store x).
Proof.
  cbn [rraw_store width_value_class width_suffix]. unfold choose_store.
  destruct (Emit.integer_immediate false x) as [short|] eqn:Size; [reflexivity|].
  change (load_const_reg x false "rdx" "edx" ++ store_insn Wl "d" =
    store_lines (WideStore (signed_literal x))).
  now rewrite (materialize_wide _ Size).
Qed.

Lemma store_register a code cx table pc k h :
  authorized_rax k 8 Write ->
  segment a code cx table pc k [data_line Write h] [Some k] (Some k).
Proof.
  intro Allow.
  exact (register_store_segment _ _ _ _ _ _ _ _ _ _ (decode_data Write h)
    (learned_extends _ _ _ _ _) Allow).
Qed.

Lemma allocated_store a rc n f p code table pc cs off v :
  placed_words a rc n f p -> scalar_operand f v ->
  authorized_rax (at_address rc p cs off) 8 Write ->
  let k := at_address rc p cs off in
  segment a code (rc_cx rc) table pc k (rraw_store rc Wl v)
    (store_rows rc k v) (Some k).
Proof.
  intros [Active Layout] Scalar Allow k. destruct v as [d|x|g]; try contradiction.
  - destruct (scalar_home _ _ _ Layout d Scalar) as [Home _].
    unfold usable_home in Home.
    cbn [store_rows rraw_store width_value_class width_suffix].
    destruct (nm_find d (rc_reg rc)) as [h|] eqn:Place.
    + exact (store_register _ _ _ _ _ _ h Allow).
    + destruct Home as (slot_d & At & Valid). cbn [rload class_half].
      rewrite Place. unfold with_slot. rewrite At.
      eapply (segment_join _ _ _ _ _ _ _ [Some k] k _ [Some k]).
      * apply (scratch_read _ _ _ _ _ _ _ _ RDX).
        -- apply address_base_known.
        -- exact (active_range _ _ _ _ Active (proj1 Valid)).
        -- reflexivity.
        -- apply address_rdx.
      * eapply (register_store_segment _ _ _ _ _ _ _ _ S64 RDX);
          [reflexivity|apply learned_extends|exact Allow].
  - rewrite literal_lines.
    apply literal_segment; [apply store_fits|apply learned_extends|apply address_rdx|exact Allow].
Qed.


(** ## Accesses in the selected code

    The IR proof supplies the permissions at the computed
    address. The register validator supplies the condition
    on a load destination. A store can release its address
    immediately after the memory operation. *)

Definition data_rows rc p keep cs ac :=
  let k := at_address rc p cs (Fuse.access_offset ac) in
  match ac with
  | ALoad d _ _ _ _ => load_rows rc d k (word_state rc p keep cs)
  | AStore _ _ v _ => store_rows rc k v
  | _ => []
  end.

Definition keeps_address rc p keep ac :=
  forall d, In d (map fst (access_defs ac)) -> keep = true -> apart rc p d.

Theorem raw_access_rows a rc n f p code table pc b index cs keep ac :
  placed_words a rc n f p -> word_data f p RDX cs ac ->
  keeps_address rc p keep ac ->
  segment a code (rc_cx rc) table pc (at_address rc p cs (Fuse.access_offset ac))
    (rraw_access rc b index ac) (data_rows rc p keep cs ac)
    (Some (word_state rc p keep cs)).
Proof.
  intros Placed Data Separate. destruct Data as [d off Def Allow|v off Val Allow].
  - apply (allocated_load _ _ _ _ _ _ _ _ _ _ _ _ Placed Def).
    + exact (Separate d (or_introl eq_refl)).
    + exists (Origin RDX off). split; [apply address_rax|exact Allow].
  - eapply segment_weaken.
    + eapply (allocated_store _ _ _ _ _ _ _ _ _ _ _ Placed Val).
      exists (Origin RDX off). split; [apply address_rax|exact Allow].
    + eapply weaken_again; [apply release_address|].
      apply (smaller_state f); [exact (placed_homes _ _ _ _ _ Placed)|reflexivity|apply incl_refl].
Qed.

Theorem after_check a rc n f p code table pc b index cs keep ac :
  placed_words a rc n f p -> Fuse.access_offset ac = 0 ->
  (ac = ATouch (at_pointer p) \/ word_data f p RDX cs ac) ->
  keeps_address rc p keep ac ->
  segment a code (rc_cx rc) table pc (at_address rc p cs 0)
    (rraw_access rc b index ac) (data_rows rc p keep cs ac)
    (Some (word_state rc p keep cs)).
Proof.
  intros Placed Zero [Touch|Data] Separate.
  - subst ac. eapply segment_weaken; [apply segment_nil|].
    eapply weaken_again; [apply release_address|].
    apply (smaller_state f); [exact (placed_homes _ _ _ _ _ Placed)|reflexivity|apply incl_refl].
  - rewrite <- Zero. exact (raw_access_rows _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Data Separate).
Qed.
