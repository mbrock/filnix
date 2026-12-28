(** A word load may overwrite the register that holds
    its own address when the program has finished with
    the pointer. The emitter needs to know where that
    happens. We derive the answer and the relevant
    [[frame]] offsets from the register validator and
    the source function. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate
  Evidence Walk Sites Single Invariant.
From Nanofil Require Dominance.
From Backend Require Import Plan Abi Regs RegsProof Amd64ProofSources Amd64ProofPrefix
  Amd64Lowering Amd64AllocatedClasses Amd64EmitAllocation Amd64EmitLiveness Amd64WordSubset
  Amd64Machine Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditAccess
  Amd64AuditWriteAccess Amd64NativeReusePolicy Amd64ReusedEvidence Amd64ProofMaps Amd64Checks
  Asm Layout EmitInst Emit Amd64Survives Amd64AllocatedCollision Amd64WordEvidence
  Amd64WordSelection Amd64EmitPools Amd64EmitFrame Amd64EmitEdges Amd64AllocatedState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Placement of values

    The incoming pointer has two words. One names the
    address and the other names the lower bound. We
    always keep the lower bound in its own slot. A
    scalar can share the address register only when
    [[live|liveness]] allows that choice. *)

Definition apart rc p n :=
  forall r, nm_find n (rc_reg rc) = Some r -> nm_find p (rc_reg rc) <> Some r.

Definition full_home rc n := usable_home rc n /\ temp_is_w rc n = false.

Definition lower_offset rc p :=
  match slot (rc_cx rc) (KLower (KTmp p)) with Some d => d | None => 0 end.

Record word_layout f p rc : Prop := {
  address_home : full_home rc p;
  lower_at : slot (rc_cx rc) (KLower (KTmp p)) = Some (lower_offset rc p);
  lower_valid : temporary_slot rc (lower_offset rc p);
  lower_only : forall n, slot (rc_cx rc) (KTmp n) <> Some (lower_offset rc p);
  scalar_home : forall n, scalar f n -> usable_home rc n;
  scalar_input : forall n, In (L,n) (fn_params f) -> temp_is_w rc n = false;
  scalar_slot : forall n d, scalar f n ->
    slot (rc_cx rc) (KTmp n) = Some d -> slot (rc_cx rc) (KTmp p) <> Some d;
  input_register : forall n, In (L,n) (fn_params f) -> apart rc p n
}.

Definition pointer_number tm p :=
  match nm_find p tm with Some i => i | None => O end.

Record word_assignment f p pl rc tm rm : Prop := {
  ready_layout : word_layout f p rc;
  ready_frame : frame_ready rc (root_count (entry_plan f pl));
  link_register : forall n i, nm_find n tm = Some i ->
    nm_find n (rc_reg rc) = zmap_find_nat i rm;
  address_number : nm_find p tm = Some (pointer_number tm p);
  scalar_number : forall n, scalar f n -> exists i,
    nm_find n tm = Some i /\ i <> pointer_number tm p;
  flow_rules : forall eb, In eb (allocated_blocks pl) -> named_rules pl tm rm eb;
  table_blocks : cx_blocks (rc_cx rc) = block_table (pl_blocks pl) 0 nm_empty;
  table_name : cx_name (rc_cx rc) = name_text (pl_name pl)
}.

Lemma assigned_labels sy f pl names cm rm framed :
  let rc := assigned_context sy f pl names cm rm framed in
  cx_blocks (rc_cx rc) = block_table (pl_blocks pl) 0 nm_empty /\
  cx_name (rc_cx rc) = name_text (pl_name pl).
Proof.
  unfold assigned_context, build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] bytes].
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [slots' endpos].
  unfold entry_plan, share_param_lowers. destruct (shared_flights f); split; reflexivity.
Qed.


Lemma pointer_parameter p f :
  supported_function p f -> In (P,p) (fn_params f).
Proof.
  intros [[Only|[n More]] _]; [rewrite Only|rewrite More]; now left.
Qed.

(** ## The contract for an accepted allocation

    We quantify over the register map before asking the
    validator to check it. In particular, we use the
    validator's trace theorem for the parameters, since
    even the initial moves can destroy a live input. *)

Theorem accepted_words md f p sy pl tm cm ns count rm framed :
  valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  word_assignment f p pl (assigned_context sy f pl (rev' ns) cm rm framed) tm rm.
Proof.
  intros Valid Fn Sub Lower Numbers Pass.
  set (rc := assigned_context sy f pl (rev' ns) cm rm framed).
  pose proof (any_assignment _ _ _ _ _ _ _ _ _ framed Valid Fn Lower Numbers Pass) as Facts.
  pose proof (pointer_def _ _ Sub) as Pointer.
  pose proof (assigned_frame _ _ _ _ (rev' ns) cm rm framed Valid Fn Lower) as Frame.
  assert (Home : forall n k, In (n,k) (temp_defs f) -> proof_class k = false ->
      nm_find n (rc_class rc) = Some k /\ usable_home rc n).
  { intros n k. exact (assigned_home _ _ _ _ _ _ _ _ _ framed n k Valid Fn Lower Numbers Pass). }
  pose proof (checked_home _ _ _ _ _ _ _ Facts) as Located.
  pose proof (assigned_registers f sy pl tm cm ns count rm framed) as Reg.
  fold rc in Frame, Located, Reg.
  destruct (Located p P Pointer eq_refl) as (ip & Offset & Name & _).
  assert (Index : pointer_number tm p = ip) by (unfold pointer_number; now rewrite Offset).
  destruct (assigned_labels sy f pl (rev' ns) cm rm framed) as [Table Label].
  constructor.
  - destruct (pointer_slots _ _ _ _ (rev' ns) cm rm _ Valid Fn Lower Pointer)
      as (root & Slot & Other & Sep).
    assert (At : slot (rc_cx rc) (KLower (KTmp p)) = Some root) by exact Slot.
    assert (Off : lower_offset rc p = root) by (unfold lower_offset; now rewrite At).
    constructor.
    + destruct (Home p P Pointer eq_refl) as [Class Ready]. split; [exact Ready|].
      unfold temp_is_w. now rewrite Class.
    + now rewrite Off.
    + rewrite Off. eapply (slot_usable rc _ (KLower (KTmp p))); [exact Frame|discriminate|exact At].
    + rewrite Off. exact Other.
    + intros n [Long|Short].
      * exact (proj2 (Home n L Long eq_refl)).
      * exact (proj2 (Home n W Short eq_refl)).
    + intros n Param. destruct (Home n L (parameter_def _ _ _ Param) eq_refl) as [Class Ready].
      unfold temp_is_w. now rewrite Class.
    + intros n d [Long|Short].
      * exact (Sep n d Long).
      * exact (different_pools _ _ _ _ (rev' ns) cm rm _ _ _ _ d Valid Fn Lower
          Short Pointer ltac:(discriminate)).
    + intros n Input r. pose proof (parameter_def _ _ _ Input) as Scalar.
      destruct (Located n L Scalar eq_refl) as (i & Id & _).
      rewrite (Reg _ _ Numbers Id), (Reg _ _ Numbers Offset).
      eapply (parameter_registers _ _ _ _ _ _ _ _ _ Valid Fn Lower Numbers Pass n p i ip r).
      * rewrite (proj2 (proj2 (supported_convention _ _ Sub))).
        apply in_map_iff. exists (L,n). auto.
      * rewrite (proj2 (proj2 (supported_convention _ _ Sub))).
        apply in_map_iff. exists (P,p). split; [reflexivity|now apply pointer_parameter].
      * exact Id.
      * exact Offset.
      * exact (scalar_different _ _ _ _ Valid Fn Sub (or_introl Scalar)).
  - exact Frame.
  - intros n i Found. exact (Reg n i Numbers Found).
  - now rewrite Index.
  - intros n Scalar. pose proof (scalar_different _ _ _ _ Valid Fn Sub Scalar) as Ne.
    destruct Scalar as [Long|Short].
    + destruct (Located n L Long eq_refl) as (i & Id & At & _).
      exists i. split; [exact Id|]. rewrite Index. congruence.
    + destruct (Located n W Short eq_refl) as (i & Id & At & _).
      exists i. split; [exact Id|]. rewrite Index. congruence.
  - intros eb Member. destruct (word_labels _ _ _ _ _ Valid Fn Sub Lower) as (_ & _ & Unique & _).
    destruct (paired_source _ _ _ _ (word_selection _ _ _ _ _ Valid Fn Sub Lower) Member)
      as (b & _ & _ & Empty & _).
    exact (named_block_rules _ _ _ _ _ _ Unique
      (validated_numbering _ _ _ _ _ Valid Fn Lower) Pass Member Empty).
  - exact Table.
  - exact Label.
Qed.


(** ## The last use of a pointer

    Every word instruction uses the pointer. The next
    instruction or jump tells us whether it still needs
    the address. If it does, the validator keeps every
    destination away from the address register. *)

Definition needs_pointer tm rm p last es :=
  retain rm (pointer_number tm p) (body_live tm last es).

Definition preserves_address rc p keep fi :=
  forall d, In d (map fst (finst_defs fi)) -> keep = true -> apart rc p d.

Lemma word_operands f p root addr cs fi :
  word_rule f p root addr cs fi ->
  In p (finst_uses fi) /\ Forall (scalar f) (map fst (finst_defs fi)).
Proof.
  intro Rule. destruct Rule as [side n r al a Size Zero [Touch|Data] Prior|a Data Range|d lo hi Def].
  - subst a. split; [now left|constructor].
  - destruct Data as [d k t off Int Def Allow|w v off Int Val Allow].
    + split; [now left|]. constructor; [exact Def|constructor].
    + split; [apply in_or_app; right; now left|constructor].
  - destruct Data as [d k t off Int Def Allow|w v off Int Val Allow].
    + split; [now left|]. constructor; [exact Def|constructor].
    + split; [apply in_or_app; right; now left|constructor].
  - split; [now left|]. constructor; [exact Def|constructor].
Qed.

Theorem word_liveness f p pl rc tm rm root addr cs fi i last es :
  word_assignment f p pl rc tm rm ->
  word_rule f p root addr cs fi ->
  let all := EPlain i (PInst fi) :: es in
  separate_writes rm (map (number_site tm) all) last ->
  needs_pointer tm rm p last all = true /\
  preserves_address rc p (needs_pointer tm rm p last es) fi /\
  separate_writes rm (map (number_site tm) es) last.
Proof.
  intros Assigned Rule all Writes.
  destruct (word_operands _ _ _ _ _ _ Rule) as [Use Defs].
  rewrite Forall_forall in Defs.
  pose proof (address_number _ _ _ _ _ _ Assigned) as Id.
  assert (Away : ~ In (pointer_number tm p)
    (names_to_tids tm (einst_defs (EPlain i (PInst fi))))).
  { rewrite numbered_names. intros (d & Def & Same).
    destruct (scalar_number _ _ _ _ _ _ Assigned d (Defs d Def)) as (j & Found & Diff).
    congruence. }
  destruct (body_rule _ _ _ _ _ _ Writes Away) as [Before [After Rest]].
  split.
  - apply Before. rewrite numbered_names. exists p. now split.
  - split; [|exact Rest]. intros d Def Keep r Reg.
    destruct (scalar_number _ _ _ _ _ _ Assigned d (Defs d Def)) as (j & Found & _).
    rewrite (link_register _ _ _ _ _ _ Assigned _ _ Found) in Reg.
    rewrite (link_register _ _ _ _ _ _ Assigned _ _ Id).
    intro Hit. refine (proj2 (After Keep) j r _ Hit Reg).
    change (In j (names_to_tids tm (map fst (finst_defs fi)))).
    rewrite numbered_names. exists d. now split.
Qed.
