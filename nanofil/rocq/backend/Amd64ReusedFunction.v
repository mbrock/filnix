(** The [[validator]] can justify a load or store with an earlier
    check in the same function. We locate the instructions that
    implement this access in the emitted function and compare
    their execution with the IR step. Their input address comes
    from the temporary in the validator's live fact. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate Runtime.
From Backend Require Fuse RegsProof.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow
  Amd64Flight Amd64RawLoad Amd64RawStore Amd64Shadow Amd64PointerLoad
  Amd64ReusedEvidence Amd64Reused Amd64AllocatedHome Amd64AllocatedState
  Amd64Survives Amd64AllocatedSpill Amd64AllocatedChoice Amd64AllocatedAgreement Amd64AllocatedSlice
  Amd64AllocatedPointerLoad Amd64AllocatedReused Amd64ReusedPlan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The selected instructions

    These lines belong to the same block as the source access.
    The code and the register map stay fixed as we vary the
    native machine state. *)

Definition at_reuse pl code fr b q p ac
    (spec : ptr -> rctx -> list name -> ZMap.t class -> ZMap.t hreg -> list line -> Prop) :=
  let ei := fun i => EPlain i (PInst (FReused ac)) in
  exists eb i pp, In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\
    In (ei i) (eb_insts eb) /\
    lookup p (fr_env fr) = Some (WPtr pp) /\ lookup q (fr_env fr) = Some (WPtr pp) /\
    at_selected (fr_fn fr) pl code eb (ei i) (spec pp).

Lemma reuse_slice sy pl code ge md fr m b raw q p x off need ac
    (spec : ptr -> rctx -> list name -> ZMap.t class -> ZMap.t hreg -> list line -> Prop) :
  let f := fr_fn fr in
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  locals_sized pl -> reuse_site ge md fr m b raw q p ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  (forall pp eb i rc names cm rm, slots_laid_out (rc_cx rc) ->
    value_homes rc names cm rm -> reused_source fr m raw q p pp ac ->
    spec pp rc names cm rm (reinst_lines rc (eb_label eb) (EPlain i (PInst (FReused ac))))) ->
  at_reuse pl code fr b q p ac spec.
Proof.
  intros f Lower Compiled Locals Site Raw Access Prove.
  destruct (selected_reuse _ _ _ _ _ _ _ _ _ _ _ _ _ Lower Site Raw)
    as [eb [i [pp [other [Block [Label [Here Source]]]]]]].
  destruct Source as [P [Q [Evidence [Selected Step]]]].
  rewrite Access in Selected. injection Selected as <-.
  exists eb, i, pp. split; [exact Block|]. split; [exact Label|].
  split; [exact Here|]. split; [exact P|]. split; [exact Q|].
  apply (selected_slice _ _ _ _ _ _ _ Lower Compiled Locals Block Here).
  intros rc names cm rm Layout Homes.
  exact (Prove pp eb i rc names cm rm Layout Homes
    (conj P (conj Q (conj Evidence (conj Access Step))))).
Qed.

(** ## Reused integer accesses

    The live temporary supplies the address word. An integer
    access has no need to read the lower bound again. The
    allocator can reuse a dying input's home for the result. *)

Definition live_address names live (tenv : nat -> Z) (p : name) a :=
  exists i, In i live /\ nth_error names i = Some p /\ tenv i = a.

Local Arguments live_represents {rc names cm rm live tenv e s} _ _.
Local Arguments live_written {rc names cm rm before after tenv e s u d index l v} _ _ _ _ _ _ _ _.

Theorem compiled_reused_integer_load sy pl code ge md fr m b q p d t k delta z :
  let f := fr_fn fr in
  let e := fr_env fr in
  let raw := Let d k (RawLoad t delta) [Tmp q] in
  let ac := ALoad d k t delta (AtValue (Tmp p)) in
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  locals_sized pl -> reuse_site ge md fr m b raw q p ->
  integer_load t k = Some z -> Runtime.objects_fit (m_regions m) ->
  at_reuse pl code fr b q p ac (fun pp rc names cm rm lines =>
    let cx := rc_cx rc in
    let offsets := computed_slot_of rc names in
    let a := raw_address (ptr_addr pp) delta in
    let v := loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z))) in
    let out := put d (WInt v) e in
    forall rt hs s base before after tenv index,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    live_state rc names cm rm before tenv e s ->
    live_address names before tenv p (ptr_addr pp) ->
    value_index cm index -> nth_error names index = Some d ->
    incl (RegsProof.live_without index after) before ->
    RegsProof.dest_no_collision rm offsets index after ->
    inst_step ge fr m raw = Some (IContinue out (fr_locals fr) m) /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\ mapped u = mapped s /\
      home_written rc s u d (numbered_location rm offsets index) v /\
      live_state rc names cm rm after (RegsProof.tenv_set tenv index v) out u).
Proof.
  intros f e raw ac Lower Compiled Locals Site Width Fit.
  refine (reuse_slice sy pl code ge md fr m b raw q p (Validate.XLoad t) delta Read ac _
    Lower Compiled Locals Site _ _ _).
  - destruct k; reflexivity.
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl.
    destruct k; reflexivity.
  - intros pp eb i rc names cm rm Layout Homes [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      cx offsets a v out rt hs s base before after tenv index E F Obj Initial Ptr
      Typed Name Kept Apart.
    pose proof (value_home _ _ _ _ _ _ Homes Typed Name) as Dest.
    pose proof (live_word _ _ _ _ _ _ _ _ _ Homes (proj1 Initial) (proj1 (proj2 Initial)) Ptr)
      as Address.
    destruct (allocated_reused_load_correct rt hs rc (eb_label eb) i _ pr rest ge fr
      (live_names names before) s m p pp base q d k t delta z (numbered_location rm offsets index)
      Step Width Q Evidence Fit Obj Layout E F (live_represents Homes Initial) Dest Address)
      as [IR [u [Run [Write [Map _]]]]].
    split; [exact IR|]. exists u. split; [exact Run|]. split; [exact Map|].
    split; [exact Write|]. exact (live_written Layout Homes Typed Name Kept Apart Initial Write).
Qed.

(** The live proof also puts the entire write outside the
    frame. Every register home and spill slot in the live set
    therefore still agrees with the IR after the store. *)
Theorem compiled_reused_integer_store sy pl code ge md fr m b q p w delta v k z :
  let f := fr_fn fr in
  let e := fr_env fr in
  let raw := RawStore w delta v (Tmp q) in
  let ac := AStore w delta v (AtValue (Tmp p)) in
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  locals_sized pl -> reuse_site ge md fr m b raw q p ->
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  Runtime.objects_fit (m_regions m) ->
  at_reuse pl code fr b q p ac (fun pp rc names cm rm lines =>
    let cx := rc_cx rc in
    let a := raw_address (ptr_addr pp) delta in
    forall rt hs s base live tenv val,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    live_state rc names cm rm live tenv e s ->
    live_address names live tenv p (ptr_addr pp) ->
    operand_live (live_names names live) v -> value_x ge e k v = Some (WInt val) ->
    let m' := store_bytes m a (Z.of_nat (size_bytes z)) val in
    inst_step ge fr m raw = Some (IContinue e (fr_locals fr) m') /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\ scratch_only s u /\
      live_state rc names cm rm live tenv e u /\
      (forall x, bytes u x = write_at z (bytes s) a val x) /\
      (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x)).
Proof.
  intros f e raw ac Lower Compiled Locals Site Width K Fit.
  refine (reuse_slice sy pl code ge md fr m b raw q p (Validate.XWidth w) delta Write ac _
    Lower Compiled Locals Site eq_refl _ _).
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - intros pp eb i rc names cm rm Layout Homes [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      cx a rt hs s base live tenv val E F Obj Initial Ptr Live Value m'.
    pose proof (live_word _ _ _ _ _ _ _ _ _ Homes (proj1 Initial) (proj1 (proj2 Initial)) Ptr)
      as Address.
    destruct (allocated_reused_store_correct rt hs rc (eb_label eb) i _ pr rest ge fr
      (live_names names live) s m p pp base q w delta v val k z
      Step Width K Q Evidence Fit Obj Layout E F (live_represents Homes Initial) Live Value Address)
      as [IR [u [Run [Scratch [_ [Changes Bytes]]]]]].
    split; [exact IR|]. exists u. split; [exact Run|]. split; [exact Scratch|].
    split; [|exact (conj Bytes Changes)].
    destruct Initial as [Typed [Agree Values]]. split; [exact Typed|]. split; [|exact Values].
    refine (allocator_store_agrees _ _ _ _ _ _ _ _ Layout (Homes live Typed) Scratch _ Agree).
    intros x Frame. rewrite Bytes.
    pose proof (proj1 (reused_store_step ge fr m pp q w delta v val k z
      Width K Value Q Evidence Fit)) as Access.
    assert (Same : scratch_only s s) by (split; auto).
    destruct (reused_ready cx s s m pp base a z Write 1 Obj Same eq_refl Access)
      as [_ [Apart _]].
    apply write_bytes_outside. unfold a, cx in Apart. lia.
Qed.

(** ## Reused pointer loads

    A pointer load uses the root of the input pointer to find
    the [[aux]] entry. After the load the destination has an
    address in its allocated home and a [[lower]] bound in its
    own root. *)

Theorem compiled_reused_pointer_load sy pl code ge md fr m b q p d delta :
  let f := fr_fn fr in
  let e := fr_env fr in
  let raw := Let d P (RawLoadPointer delta load_effects) [Tmp q] in
  let ac := ALoadPointer d delta load_effects (AtValue (Tmp p)) in
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  locals_sized pl -> reuse_site ge md fr m b raw q p ->
  Runtime.objects_fit (m_regions m) ->
  at_reuse pl code fr b q p ac (fun pp rc names cm rm lines =>
    let cx := rc_cx rc in
    let a := raw_address (ptr_addr pp) delta in
    let out := put d (WPtr (loaded_ptr m a)) e in
    forall rt hs s base live tenv l root symbols,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    live_state rc names cm rm live tenv e s ->
    live_pointer rc names live tenv s p (ptr_addr pp) (addr base) ->
    pointer_destination rc d l root -> 16 <= addr base < 2 ^ 48 ->
    shadow_at s (addr base) a (native_lower symbols (aux_at m a)) ->
    inst_step ge fr m raw = Some (IContinue out (fr_locals fr) m) /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\
      allocated_load_result rc s u d l root (load_bytes m a 8) (native_lower symbols (aux_at m a))).
Proof.
  intros f e raw ac Lower Compiled Locals Site Fit.
  refine (reuse_slice sy pl code ge md fr m b raw q p Validate.XPtr delta Read ac _
    Lower Compiled Locals Site eq_refl _ _).
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - intros pp eb i rc names cm rm Layout Homes [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      cx a out rt hs s base live tenv l root symbols E F Obj Initial Ptr Dest Range Shadow.
    pose proof (live_pointer_home _ _ _ _ _ _ _ _ _ _ _ Homes Initial Ptr) as Address.
    exact (allocated_reused_pointer_load_correct rt hs rc (eb_label eb) i _ pr rest ge fr
      s m p pp base q d delta l root symbols
      Step Q Evidence Fit Obj Layout E F Dest Address Range Shadow).
Qed.
