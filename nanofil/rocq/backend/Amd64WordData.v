(** We prove that an authorized address in RAX
    suffices for integer loads and stores of every width.
    A load may take the pointer register at its last use.
    A spilled destination instead needs a second store
    into the [[frame]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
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
  Amd64EmitLiteral Amd64EmitWordStep Amd64WordAddress Amd64EmitIntegerStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Writing a scalar result

    The live set determines which register origins the
    next instruction needs. We check the destination
    against that smaller set, so a last use may overwrite
    the register that supplied its address. *)

Definition load_rows rc d (k post : knowledge) :=
  match nm_find d (rc_reg rc) with
  | Some _ => [Some k]
  | None => [Some k;Some post]
  end.

Lemma allocated_load a rc n f p code table pc cs keep off d t kind :
  placed_words a rc n f p -> reads_integer t kind = true -> scalar f d ->
  (keep = true -> apart rc p d) ->
  authorized_rax (at_address rc p cs off) (access_bytes (XLoad t)) Read ->
  let k := at_address rc p cs off in
  let post := word_state rc p keep cs in
  segment a code (rc_cx rc) table pc k (rraw_load rc t kind d)
    (load_rows rc d k post) (Some post).
Proof.
  intros [Active Layout] Int Scalar Separate Access k post.
  pose proof (scalar_home _ _ _ Layout d Scalar) as Home.
  assert (Less : weaker k post = true).
  { eapply weaken_again; [apply release_address|].
    apply (smaller_state f); [exact Layout|reflexivity|apply incl_refl]. }
  rewrite (allocated_load_lines _ _ _ _ Int).
  unfold load_rows, usable_home in *. destruct (nm_find d (rc_reg rc)) as [h|] eqn:Place.
  - assert (Unknown : known_reg (words post) (home_register h) = None).
    { apply written_scalar; [exact Home|]. intro Live. exact (Separate Live _ Place). }
    rewrite app_nil_r. exact (load_segment _ _ _ _ _ _ _ (Some h) _ _ Int Access Less Unknown).
  - destruct Home as (slot_d & At & Valid). unfold slot_store, with_slot. rewrite At.
    eapply (segment_join _ _ _ _ _ _ _ [Some k] post _ [Some post]).
    + apply load_segment; [exact Int|exact Access|exact Less|].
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

Lemma store_placed a rc n f p v :
  placed_words a rc n f p -> scalar_operand f v -> store_ready a rc v.
Proof.
  intros [Active Layout] Scalar. destruct v as [d|x|g]; try contradiction; [|exact I].
  pose proof (scalar_home _ _ _ Layout d Scalar) as Home.
  unfold usable_home in Home. cbn [store_ready].
  destruct (nm_find d (rc_reg rc)); [exact I|].
  destruct Home as (slot_d & At & Valid). exists slot_d.
  split; [exact At|exact (active_range _ _ _ _ Active (proj1 Valid))].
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
  | AStore w _ v _ => store_rows rc k w v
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
  intros Placed Data Separate. destruct Data as [d kind t off Int Def Allow|w v off Int Val Allow].
  - apply (allocated_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Int Def).
    + exact (Separate d (or_introl eq_refl)).
    + exists (Origin RDX off). split; [apply address_rax|exact Allow].
  - eapply segment_weaken.
    + eapply store_segment;
        [exact Int|exact (store_placed _ _ _ _ _ _ Placed Val)|apply address_base_known|apply address_rdx|].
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
