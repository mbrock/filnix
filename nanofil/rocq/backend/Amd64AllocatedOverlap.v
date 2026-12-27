(** The frame allocator can give the same slot to several names.
    We show that two live spills have different offsets whenever
    their ranges cover the same instruction. This discharges the
    slot condition in the register allocator's simulation. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Order Plan Fuse FrameSlots Abi Layout Regs RegsProof
  Amd64Layout Amd64AllocatedHome Amd64AllocatedState Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedDefs Amd64AllocatedChoice Amd64Survives
  Amd64AllocatedRanges Amd64AllocatedOffsets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Following the aliases in a lowered function

    Without setjmp the compiler assigns slots from shared pools.
    In that case we ask that the ranges are valid and that the
    names in question are live at the same point. With setjmp
    the compiler gives each temporary its own payload slot. *)

Definition overlap f x (live : name -> Prop) :=
  forall bs rs,
    fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
    setjmp_sites bs = [] ->
    temp_ranges (body_params f) bs
      (sort temp_compare (frame_temps (body_params f) bs)) = Some rs ->
    (forall r, In r rs -> rg_start r <= rg_stop r) /\
    (forall r, In r rs -> live (rg_name r) -> rg_start r <= x <= rg_stop r).

Local Definition separate_sources (live : name -> Prop) als :=
  forall n m src, live n -> live m ->
    offset_source als (KTmp n) src -> offset_source als (KTmp m) src -> n = m.

Local Lemma direct_sources live : separate_sources live [].
Proof. intros n m src _ _ [A|[]] [B|[]]. congruence. Qed.

Local Lemma storage_sources f x live bs keys roots als :
  overlap f x live ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  temp_storage (setjmp_sites bs) (body_params f) bs
    (sort temp_compare (frame_temps (body_params f) bs)) = Some (keys,roots,als) ->
  separate_sources live als.
Proof.
  intros Together Fused Storage. unfold temp_storage in Storage.
  destruct (setjmp_sites bs) as [|site sites] eqn:Sites.
  - unfold temp_slots in Storage.
    destruct (temp_ranges _ _ _) as [rs|] eqn:Ranges in Storage; [|discriminate].
    destruct (Together _ _ Fused Sites Ranges) as [Valid Active].
    pose proof (allocated_ranges_separate _ _ _ Valid Active) as Apart.
    assert (Alias : forall n src, In (KTmp n,src) als ->
      exists p i, src = KStorage p i /\ In (n,(p,i)) (sl_aliases (allocate rs))).
    { injection Storage as <- <- <-. intros n src Here.
      apply in_flat_map in Here as [[m [p i]] [InPool Pair]].
      exists p,i. destruct p; cbn [fst snd In] in Pair; intuition congruence. }
    intros n m src N M [A|A] [B|B].
    + congruence.
    + destruct (Alias _ _ B) as [p [i [Eq _]]]. congruence.
    + destruct (Alias _ _ A) as [p [i [Eq _]]]. congruence.
    + destruct (Alias _ _ A) as [p [i [-> InN]]].
      destruct (Alias _ _ B) as [q [j [Eq InM]]].
      injection Eq as <- <-. exact (Apart _ _ _ _ N M InN InM).
  - destruct (existsb _ _) in Storage; [discriminate|].
    injection Storage as <- <- <-. apply direct_sources.
Qed.

Local Lemma shared_source fps als n src :
  offset_source (share_aliases fps als) (KTmp n) src ->
  offset_source als (KTmp n) src.
Proof.
  intros [Direct|Alias]; [now left|]. right.
  apply in_map_iff in Alias as [[k target] [Same Seen]].
  destruct k as [a|a|p i| | | |a size|q|a|a]; try (now injection Same as <- <-);
    try discriminate.
  destruct q; try discriminate. cbn [fst] in Same.
  repeat match type of Same with
  | (match ?v with _ => _ end) = _ => destruct v
  end; discriminate.
Qed.

Lemma lowered_sources sy f plan x live :
  lower_function sy f = Some plan -> overlap f x live ->
  separate_sources live (fr_aliases (pl_frame (entry_plan f plan))).
Proof.
  intros Lower Together.
  assert (Base : separate_sources live (fr_aliases (pl_frame plan))).
  { unfold lower_function in Lower.
    destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
    destruct (signature _ _) in Lower; [|discriminate].
    destruct (return_protocol _) in Lower; [|discriminate].
    unfold frame_of in Lower.
    destruct (temp_storage _ _ _ _) as [[[keys roots] aliases]|] eqn:Storage in Lower;
      [|discriminate].
    destruct (all_some _ _) in Lower; [|discriminate].
    destruct (public_object _) in Lower; [|discriminate].
    injection Lower as <-. exact (storage_sources _ _ _ _ _ _ _ Together Fused Storage). }
  unfold entry_plan, share_param_lowers. destruct (fold_left _ _ _); [exact Base|].
  intros n m src N M A B. apply shared_source in A, B. exact (Base _ _ _ N M A B).
Qed.

(** ## Distinct offsets for live spills

    Only a spilled temporary needs a slot in this comparison.
    The class table supplies a name for every live index, and
    the numbering pass gives different names to different indices. *)

Local Lemma spill_location rc names rm live i :
  numbered_homes rc names rm (computed_slot_of rc names) live ->
  In i live -> zmap_find_nat i rm = None ->
  exists n, nth_error names i = Some n /\
            slot (rc_cx rc) (KTmp n) = Some (computed_slot_of rc names i).
Proof.
  intros Homes Here Spill. destruct (Homes i Here) as [n [At Home]].
  unfold numbered_home, numbered_location in Home. rewrite Spill in Home.
  apply home_cases in Home as [_ Slot]. exists n. auto.
Qed.

Theorem overlapping_spills sy f plan x rm ds after :
  lower_function sy f = Some plan -> locals_sized plan ->
  let '(_,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' ns in
  let rc := build_rctx (entry_plan f plan) names cm rm in
  let live := ds ++ after in
  (forall i, In i live -> value_index cm i) ->
  overlap f x (live_names names live) ->
  unmapped_slot_ok rm (computed_slot_of rc names) ds after.
Proof.
  intros Lower Locals.
  pose proof (function_numbered f) as Numbered.
  pose proof (live_homes sy f plan (map snd (body_params f)) rm (ds ++ after) Lower) as Homes.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [_ [_ [Lookup _]]].
  intros names rc live Values Together d i Def Here Other SpillD SpillI Same.
  assert (D : In d live) by (apply in_or_app; now left).
  assert (I : In i live) by (apply in_or_app; now right).
  destruct (spill_location _ _ _ _ _ (Homes Values) D SpillD) as [n [AtN SlotN]].
  destruct (spill_location _ _ _ _ _ (Homes Values) I SpillI) as [m [AtM SlotM]].
  assert (Sized : locals_sized (entry_plan f plan)).
  { unfold entry_plan, share_param_lowers. destruct (fold_left _ _ _); exact Locals. }
  fold names (entry_plan f plan) rc in SlotN, SlotM. rewrite Same in SlotN.
  destruct (allocated_offset_source _ names cm rm _ _ _ Sized SlotN SlotM) as [src [N M]].
  assert (Equal : n = m).
  { apply (lowered_sources _ _ _ _ _ Lower Together n m src); [| |exact N|exact M].
    - exists d. auto.
    - exists i. auto. }
  subst m. apply Lookup in AtN, AtM. rewrite AtN in AtM. injection AtM as E. now apply Other.
Qed.

(** The selected frame can be linked or unlinked. Both choices
    have the offsets computed above for every set of simultaneous
    writes and live values. *)
Theorem selected_spills sy f plan rc :
  lower_function sy f = Some plan -> locals_sized plan ->
  context_selection sy f plan rc ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' ns in
  exists rm, accepted_map f plan tm cm rm /\ value_homes rc names cm rm /\
    forall ds after x,
      (forall i, In i (ds ++ after) -> value_index cm i) ->
      overlap f x (live_names names (ds ++ after)) ->
      unmapped_slot_ok rm (computed_slot_of rc names) ds after.
Proof.
  intros Lower Locals Selected. unfold context_selection in Selected.
  pose proof (overlapping_spills sy f plan) as Spills.
  pose proof (live_homes sy f plan (map snd (body_params f))) as Homes.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Selected as [rm [Allocated Choice]].
  intros names. exists rm. split.
  - split; [exact Allocated|]. now apply allocate_regs_valid in Allocated.
  - rewrite Choice. split.
    + intros live Values. exact (Homes rm live Lower Values).
    + intros ds after x. exact (Spills x rm ds after Lower Locals).
Qed.
