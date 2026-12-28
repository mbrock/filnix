(** A function can spill both a pointer and a long
    integer. Even if the register allocator spills every
    value, a store to the integer's slot must leave the
    pointer intact. We prove that the pool of each spilled
    value follows from its validated class. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Order Fuse FrameSlots Abi Layout Regs RegsProof
  Amd64Lowering Amd64AllocatedState Amd64AllocatedPool Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedDefs Amd64AllocatedOffsets Amd64AllocatedClasses
  Amd64AllocatedChoice Amd64Survives Amd64AllocatedDestination Amd64AllocatedOverlap
  Amd64Frame Amd64Layout Amd64AllocatedLayout Amd64EmitAllocation.
From Backend Require CheckGuardProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Classes in the slot allocator

    The slot allocator sees a sorted list of definitions
    after fusion. The proof follows an alias back through
    its range and its definition to the original IR. *)

Lemma range_class ps bs temps rs r :
  temp_ranges ps bs temps = Some rs -> In r rs ->
  exists k, In (rg_name r,k) temps /\ class_pool k = Some (rg_pool r).
Proof.
  unfold temp_ranges. intros Done Here.
  destruct (Liveness.temp_liveness bs) as [live|]; [|discriminate].
  destruct (all_some _ _) as [raw|] eqn:Ranges; [|discriminate].
  injection Done as <-. apply CheckGuardProof.sort_members in Here.
  destruct (all_some_out _ _ _ _ Ranges Here) as [[m k] [At Found]].
  destruct (nm_find _ _) in Found; [|discriminate].
  destruct (nm_find _ _) in Found; [|discriminate].
  cbn [fst snd] in Found.
  destruct (class_pool k) as [p|] eqn:Pool in Found; [|discriminate].
  injection Found as <-. exists k. now split.
Qed.

Lemma validated_pool md f bs rs r n k :
  Validate.valid md = Some true -> In (IFunc f) md ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  temp_ranges (body_params f) bs
    (sort temp_compare (frame_temps (body_params f) bs)) = Some rs ->
  In r rs -> rg_name r = n -> In (n,k) (Validate.temp_defs f) ->
  class_pool k = Some (rg_pool r).
Proof.
  intros Valid Fn Fused Ranges Member Name Def.
  destruct (range_class _ _ _ _ _ Ranges Member) as (c & InSort & Pool).
  rewrite Name in InSort. apply CheckGuardProof.sort_members in InSort.
  assert (Kept : In (n,c) (values_of (frame_temps (body_params f) bs))).
  { apply filter_In. split; [exact InSort|]. destruct c; try discriminate; reflexivity. }
  rewrite <- (fused_results_preserved _ (body_params f) _ _ Fused) in Kept.
  apply filter_In in Kept as [Original _].
  apply Amd64AllocatedClasses.original_classes in Original as [Source|[_ [-> _]]].
  - rewrite (Amd64AllocatedClasses.unique_class _ _ _ _
      (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) Def Source) in Pool. exact Pool.
  - pose proof (validated_name _ _ _ _ Valid Fn Def). discriminate.
Qed.

Definition typed_aliases f aliases :=
  forall n k src, In (n,k) (Validate.temp_defs f) ->
  In (KTmp n,src) aliases ->
  exists pool index, class_pool k = Some pool /\ src = KStorage pool index.

Lemma storage_typed md f bs sites keys roots als :
  Validate.valid md = Some true -> In (IFunc f) md ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  temp_storage sites (body_params f) bs (sort temp_compare (frame_temps (body_params f) bs)) =
    Some (keys,roots,als) ->
  typed_aliases f als.
Proof.
  intros Valid Fn Fused Built. unfold temp_storage in Built.
  destruct sites as [|site sites].
  - unfold temp_slots in Built.
    destruct (temp_ranges _ _ _) as [rs|] eqn:Ranges; [|discriminate].
    injection Built as <- <- <-. intros n k src Def Alias.
    apply in_flat_map in Alias as [[m [pool idx]] [InPool Pair]].
    destruct (proj2 (allocated_pool_spec rs) _ _ _ InPool) as [_ (r & Member & Name & Pool)].
    assert (Same : m = n /\ src = KStorage pool idx).
    { destruct pool; cbn [fst snd In] in Pair; intuition congruence. }
    destruct Same as [-> ->]. exists pool,idx. split; [|reflexivity].
    rewrite <- Pool. exact (validated_pool _ _ _ _ _ _ _ Valid Fn Fused Ranges Member Name Def).
  - destruct (_ || _) in Built; [discriminate|].
    injection Built as <- <- <-. intros n k src Def [].
Qed.


Lemma lowered_aliases md f sy pl :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> typed_aliases f (fr_aliases (pl_frame pl)).
Proof.
  unfold lower_function. intros Valid Fn Lower.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. injection Lower as <-.
  unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys roots] aliases]|] eqn:Storage in Frame;
    [|discriminate]. injection Frame as <- <- <-.
  exact (storage_typed _ _ _ _ _ _ _ Valid Fn Fused Storage).
Qed.

(** ## The physical frame

    A shared lower bound does not change the slot for
    an address. If two temporaries have the same offset,
    the layout theorem gives a common source key. The
    pools must then agree. *)

Lemma original_offset f pl n src :
  offset_source (fr_aliases (pl_frame (entry_plan f pl))) (KTmp n) src ->
  offset_source (fr_aliases (pl_frame pl)) (KTmp n) src.
Proof.
  unfold entry_plan, share_param_lowers. destruct (shared_flights f) as [|fp fps].
  - exact (fun H => H).
  - apply Amd64AllocatedOverlap.shared_source.
Qed.

Lemma entry_locals md f sy pl :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  locals_sized (entry_plan f pl).
Proof.
  intros Valid Fn Lower. pose proof (validated_locals _ _ _ _ Valid Fn Lower) as Sized.
  unfold entry_plan, share_param_lowers. destruct (shared_flights _); exact Sized.
Qed.

Theorem different_pools md f sy pl names cm rm n k m c off :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  In (n,k) (Validate.temp_defs f) -> In (m,c) (Validate.temp_defs f) ->
  class_pool k <> class_pool c ->
  let cx := rc_cx (build_rctx (entry_plan f pl) names cm rm) in
  slot cx (KTmp n) = Some off -> slot cx (KTmp m) <> Some off.
Proof.
  intros Valid Fn Lower N M Diff cx First Second.
  pose proof (lowered_aliases _ _ _ _ Valid Fn Lower) as Typed.
  pose proof (entry_locals _ _ _ _ Valid Fn Lower) as Sized.
  destruct (allocated_offset_source _ _ _ _ _ _ _ Sized First Second) as (src & A & B).
  apply original_offset in A as [Same|Left], B as [Equal|Right].
  - assert (Name : n = m) by congruence. subst m.
    pose proof (Amd64AllocatedClasses.unique_class _ _ _ _
      (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) N M) as Class. congruence.
  - destruct (Typed _ _ _ M Right) as (pool & i & _ & Key). congruence.
  - destruct (Typed _ _ _ N Left) as (pool & i & _ & Key). congruence.
  - destruct (Typed _ _ _ N Left) as (a & i & PA & KeyA).
    destruct (Typed _ _ _ M Right) as (b & j & PB & KeyB). congruence.
Qed.

Theorem pointer_slots md f sy pl names cm rm p :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  In (p,P) (Validate.temp_defs f) ->
  let cx := rc_cx (build_rctx (entry_plan f pl) names cm rm) in
  exists root,
    slot cx (KLower (KTmp p)) = Some root /\
    (forall n, slot cx (KTmp n) <> Some root) /\
    (forall n off, In (n,L) (Validate.temp_defs f) ->
      slot cx (KTmp n) = Some off -> slot cx (KTmp p) <> Some off).
Proof.
  intros Valid Fn Lower Def cx.
  pose proof (Amd64AllocatedDestination.selected_root _ _ _ _ _ Valid Fn Lower Def) as Rooted.
  destruct (Amd64AllocatedDestination.allocated_root _ names cm rm _ Rooted) as (root & Slot).
  exists root. split; [exact Slot|]. split.
  - intros n Here. exact (Amd64AllocatedDestination.address_apart _ _ _ _ _ _ _
      (entry_locals _ _ _ _ Valid Fn Lower) Rooted Here Slot).
  - intros n off Value. eapply different_pools;
      [exact Valid|exact Fn|exact Lower|exact Value|exact Def|discriminate].
Qed.


(** ## The thread slot

    Every ordinary plan reserves one plain slot for the
    runtime's thread pointer. Neither the root allocator nor
    the alias pass can redirect this slot to a temporary. *)

Definition reserves_thread fr :=
  In KThread (fr_plain fr) /\ ~ In KThread (fr_roots fr) /\
  forall x y, In (x,y) (fr_aliases fr) -> x <> KThread /\ y <> KThread.

Lemma storage_thread sites ps bs ts keys roots aliases :
  temp_storage sites ps bs ts = Some (keys,roots,aliases) ->
  ~ In KThread roots /\
  forall x y, In (x,y) aliases -> x <> KThread /\ y <> KThread.
Proof.
  unfold temp_storage. intro Done. destruct sites as [|site sites].
  - destruct (temp_slots _ _ _); [|discriminate]. injection Done as <- <- <-.
    split.
    + intro Hit. apply in_map_iff in Hit as (k & Bad & _). discriminate.
    + intros x y Hit. apply in_flat_map in Hit as [[n [pool idx]] [_ Pair]].
      destruct pool; cbn [fst snd In] in Pair; intuition congruence.
  - destruct (_ || _) in Done; [discriminate|]. injection Done as <- <- <-.
    split; [|intros x y []].
    intro Hit. apply in_flat_map in Hit as ([n k] & _ & Pair).
    destruct k; cbn [fst snd In] in Pair; intuition discriminate.
Qed.

Lemma lowered_thread sy f pl :
  lower_function sy f = Some pl -> reserves_thread (pl_frame pl).
Proof.
  unfold lower_function. intro Lower.
  destruct (fused_blocks _ _); [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. injection Lower as <-.
  unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys roots] aliases]|] eqn:Storage in Frame;
    [|discriminate]. injection Frame as <- <- <-.
  destruct (storage_thread _ _ _ _ _ _ _ Storage) as [Safe Aliases].
  unfold reserves_thread. cbn [pl_frame fr_plain fr_roots fr_aliases].
  split; [apply in_or_app; right; apply in_or_app; right; now left|].
  split; [|exact Aliases].
  intro Hit. repeat rewrite in_app_iff in Hit.
  destruct Hit as [Bad|[Shadow|[Snapshot|[Local|Jump]]]]; [contradiction| | | |].
  - apply in_flat_map in Shadow as ([x k] & _ & Pair).
    destruct k; cbn [fst snd In] in Pair; intuition discriminate.
  - apply in_map_iff in Snapshot as (x & Bad & _). discriminate.
  - apply in_map_iff in Local as (x & Bad & _). discriminate.
  - apply in_map_iff in Jump as (x & Bad & _). discriminate.
Qed.

Theorem entry_thread sy f pl :
  lower_function sy f = Some pl -> reserves_thread (pl_frame (entry_plan f pl)).
Proof.
  intro Lower. pose proof (lowered_thread _ _ _ Lower) as Safe.
  unfold entry_plan, share_param_lowers. destruct (shared_flights f) as [|fp fps]; [exact Safe|].
  destruct Safe as (Here & Away & Aliases). split; [exact Here|]. split; [exact Away|].
  intros x y Mapped. apply in_map_iff in Mapped as [[src dst] [Update Member]].
  specialize (Aliases _ _ Member). destruct src; try (injection Update as <- <-; exact Aliases).
  destruct src; try (injection Update as <- <-; exact Aliases). cbn [fst] in Update.
  destruct (find _ _) as [[d q]|] in Update; [|injection Update as <- <-; exact Aliases].
  destruct (alias_of _ _) as [k|] eqn:Target in Update; [|injection Update as <- <-; exact Aliases].
  destruct (Nat.eqb _ _) in Update; [|injection Update as <- <-; exact Aliases].
  injection Update as <- <-. split; [discriminate|].
  unfold alias_of in Target. destruct (find _ _) as [[a b]|] eqn:Search in Target; [|discriminate].
  injection Target as <-. apply find_some in Search as [At _].
  exact (proj2 (proj2 (proj2 (lowered_thread _ _ _ Lower)) a b At)).
Qed.


Lemma thread_kept roots base slots i :
  ~ In KThread roots ->
  nm_find (key_term KThread) (fst (fold_left (lower_slot base) roots (slots,i))) =
  nm_find (key_term KThread) slots.
Proof.
  revert slots i. induction roots as [|k roots IH]; intros slots i Fresh; [reflexivity|].
  cbn [fold_left lower_slot]. rewrite IH by (intro H; apply Fresh; now right).
  rewrite nm_find_add. destruct (name_eqb _ _) eqn:Same; [|reflexivity].
  apply term_eqb_eq, key_term_inj in Same. subst k. exfalso. apply Fresh. now left.
Qed.

Lemma thread_unaliased aliases source slots :
  (forall x y, In (x,y) aliases -> x <> KThread /\ y <> KThread) ->
  nm_find (key_term KThread) (add_alias_slots aliases source slots) =
  nm_find (key_term KThread) slots.
Proof.
  revert slots. induction aliases as [|[k v] aliases IH]; intros slots Fresh; [reflexivity|].
  cbn [add_alias_slots]. rewrite IH by (intros x y H; apply Fresh; now right).
  destruct (nm_find (key_term v) source); [|reflexivity].
  rewrite nm_find_add. destruct (name_eqb _ _) eqn:Same; [|reflexivity].
  apply term_eqb_eq, key_term_inj in Same. exfalso.
  exact (proj1 (Fresh k v (or_introl eq_refl)) (eq_sym Same)).
Qed.

Theorem thread_distinct pl names cm rm off :
  locals_sized pl -> reserves_thread (pl_frame pl) ->
  let cx := rc_cx (build_rctx pl names cm rm) in
  slot cx KThread = Some off -> forall k, slot cx k = Some off -> k = KThread.
Proof.
  intros Sized (_ & _ & Safe) cx Thread k Other.
  destruct (allocated_offset_source _ _ _ _ _ _ _ Sized Other Thread)
    as (src & [Direct|Alias] & [ProofKey|ProofAlias]).
  - congruence.
  - contradiction (proj1 (Safe _ _ ProofAlias) eq_refl).
  - contradiction (proj2 (Safe _ _ Alias) (eq_sym ProofKey)).
  - contradiction (proj1 (Safe _ _ ProofAlias) eq_refl).
Qed.
