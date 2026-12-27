(** The register allocator can keep the address of a pointer in a
    register or spill it to a stack slot. The [[lower]] bound always
    has a [[root]] of its own. We show that the two destinations
    of a pointer load are available and distinct. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Order FrameSlots Fuse Abi Layout Regs
  Amd64Lowering Amd64AllocatedState Amd64AllocatedPool Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedDefs Amd64AllocatedOffsets Amd64AllocatedClasses
  Amd64AllocatedChoice Amd64Survives Amd64AllocatedPointerLoad.
From Backend Require RegsProof CheckGuardProof OrderProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which class reaches the frame

    Fusion drops the [[proof]] that justified a load and keeps
    its result. Every value definition of that result has the
    same class, so all its ranges use the pointer pool. *)

Local Definition is_pointer temps (d : name) :=
  In (d,P) temps /\
  forall k, In (d,k) temps -> Validate.proof_class k = false -> k = P.

Local Lemma sorted_pointer temps d :
  is_pointer temps d -> is_pointer (sort temp_compare temps) d.
Proof.
  intros [Here Class]. split.
  - set (tag := fun t : name * class => TList [fst t; Validate.eclass (snd t)]).
    assert (Same : forall x y, temp_compare x y = Datatypes.Eq ->
                     term_compare (tag x) (tag y) = Datatypes.Eq).
    { intros x y. unfold temp_compare.
      destruct (term_compare _ _) eqn:Names; try discriminate.
      intro Classes. apply OrderProof.term_compare_eq in Classes, Names.
      unfold tag. rewrite Names, Classes. apply OrderProof.term_compare_refl. }
    pose proof (sort_names _ tag temps _ Same (in_map tag _ _ Here)) as Kept.
    apply in_map_iff in Kept as [[n k] [Eq Member]].
    unfold tag in Eq. cbn [fst snd] in Eq. injection Eq as -> ClassEq.
    destruct k; try discriminate. exact Member.
  - intros k InSort. apply Class. now apply CheckGuardProof.sort_members in InSort.
Qed.

Local Lemma fused_pointer md f bs d :
  Validate.valid md = Some true -> In (IFunc f) md ->
  In (d,P) (Validate.temp_defs f) ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  is_pointer (frame_temps (body_params f) bs) d.
Proof.
  intros Valid Fn Def Fused.
  pose proof (fused_results_preserved _ (body_params f) _ _ Fused) as Kept.
  split.
  - assert (In (d,P) (values_of (original_temps (body_params f) (fn_blocks f)))) as Here.
    { apply filter_In. split; [apply Amd64AllocatedClasses.original_classes; now left|reflexivity]. }
    rewrite Kept in Here. now apply filter_In in Here as [Here _].
  - intros k Here Value.
    assert (In (d,k) (values_of (frame_temps (body_params f) bs))) as Word.
    { apply filter_In. split; [exact Here|]. cbn [snd]. now rewrite Value. }
    rewrite <- Kept in Word. apply filter_In in Word as [Old _].
    apply Amd64AllocatedClasses.original_classes in Old as [Source|[_ [_ Class]]].
    + exact (Amd64AllocatedClasses.unique_class _ _ _ _
        (Amd64AllocatedClasses.classes_ok _ _ Valid Fn) Def Source).
    + exact Class.
Qed.

Local Lemma pointer_pool ps bs temps rs d r :
  is_pointer temps d -> temp_ranges ps bs temps = Some rs ->
  In r rs -> rg_name r = d -> rg_pool r = PoolPointer.
Proof.
  intros [_ Class] Done Here Name. unfold temp_ranges in Done.
  destruct (Liveness.temp_liveness bs) as [live|]; [|discriminate].
  destruct (all_some _ _) as [raw|] eqn:Ranges; [|discriminate].
  injection Done as <-. apply CheckGuardProof.sort_members in Here.
  destruct (all_some_out _ _ _ _ Ranges Here) as [[m k] [At Found]].
  destruct (nm_find _ _) in Found; [|discriminate].
  destruct (nm_find _ _) in Found; [|discriminate].
  cbn [fst snd] in Found.
  destruct (class_pool k) as [p|] eqn:Pool in Found; [|discriminate].
  injection Found as <-. cbn [rg_name] in Name. subst m.
  specialize (Class k At). destruct k; try discriminate;
    specialize (Class eq_refl); try discriminate. now injection Pool as <-.
Qed.

(** ## Roots and aliases

    A spilled address can alias only a payload slot. A lower
    bound can alias only a root. Sharing a lower with a
    parameter changes the target of an alias but preserves
    this distinction. *)

Local Definition valid_alias roots (a : key * key) :=
  match a with
  | (KTmp _, KStorage _ _) => True
  | (KLower (KTmp _), KLower x) => In (KLower x) roots
  | _ => False
  end.

Local Definition rooted roots aliases d :=
  (In (KLower (KTmp d)) roots \/ In (KLower (KTmp d)) (map fst aliases)) /\
  forall a, In a aliases -> valid_alias roots a.

Local Lemma storage_root sites ps bs temps keys roots aliases d :
  is_pointer temps d ->
  temp_storage sites ps bs temps = Some (keys,roots,aliases) ->
  rooted roots aliases d.
Proof.
  intros Typed Done. destruct sites as [|site sites].
  - unfold temp_storage, temp_slots in Done.
    destruct (temp_ranges ps bs temps) as [rs|] eqn:Ranges; [|discriminate].
    injection Done as <- <- <-. destruct (allocated_pool_spec rs) as [Kept Bounds].
    split.
    + right. pose proof (ranges_cover _ _ _ _ d (in_map fst _ _ (proj1 Typed)) Ranges) as Here.
      specialize (Kept _ Here). apply in_map_iff in Kept as [[m [p i]] [Eq Alias]].
      cbn [fst] in Eq. subst m.
      destruct (Bounds _ _ _ Alias) as [_ [r [Member [Name Pool]]]].
      rewrite (pointer_pool _ _ _ _ _ _ Typed Ranges Member Name) in Pool. subst p.
      apply in_map_iff. exists (KLower (KTmp d), KLower (KStorage PoolPointer i)).
      split; [reflexivity|]. apply in_flat_map. exists (d,(PoolPointer,i)).
      split; [exact Alias|right; now left].
    + intros a Here. apply in_flat_map in Here as [[m [p i]] [Alias Here]].
      destruct p; cbn [fst snd] in Here; destruct Here as [<-|Here]; try exact I;
        try contradiction.
      destruct Here as [<-|[]]. apply in_map. apply storage_key.
      exact (proj1 (Bounds _ _ _ Alias)).
  - cbn [temp_storage] in Done. destruct (_ || _); [discriminate|].
    injection Done as <- <- <-. split; [|intros a []].
    left. apply in_flat_map. exists (d,P). split; [exact (proj1 Typed)|now left].
Qed.

Local Lemma frame_root sites ps bs ret fr payload locals d :
  is_pointer (frame_temps ps bs) d ->
  frame_of sites ps bs ret = Some (fr,payload,locals) ->
  rooted (fr_roots fr) (fr_aliases fr) d.
Proof.
  intros Typed Done. unfold frame_of in Done.
  destruct (temp_storage _ _ _ _) as [[[keys roots] aliases]|] eqn:Storage;
    [|discriminate]. injection Done as <- <- <-.
  destruct (storage_root _ _ _ _ _ _ _ _ (sorted_pointer _ _ Typed) Storage)
    as [Here Valid].
  split.
  - destruct Here as [Here|Here]; [left; apply in_or_app; now left|now right].
  - intros a Member. specialize (Valid _ Member). cbn [fr_roots].
    destruct a as [x y]. destruct x; try contradiction.
    + destruct y; exact Valid.
    + destruct x; try contradiction. destruct y; try contradiction. apply in_or_app. now left.
Qed.

Local Lemma alias_target roots aliases q k :
  (forall a, In a aliases -> valid_alias roots a) ->
  alias_of aliases (KLower (KTmp q)) = Some k ->
  valid_alias roots (KLower (KTmp q),k).
Proof.
  intros Valid Found. unfold alias_of in Found.
  destruct (find _ _) as [[x y]|] eqn:Search; [|discriminate].
  injection Found as <-. apply find_some in Search as [At Eq].
  unfold key_eqb in Eq. apply term_eqb_eq, RegsProof.key_term_inj in Eq.
  cbn [fst] in Eq. subst x. now apply Valid.
Qed.

Local Lemma shared_root roots aliases d fps :
  rooted roots aliases d -> rooted roots (share_aliases fps aliases) d.
Proof.
  intros [Here Valid]. unfold share_aliases.
  match goal with
  | |- rooted _ (map ?update _) _ =>
    assert (Keep : forall a, In a aliases ->
              fst (update a) = fst a /\ valid_alias roots (update a))
  end.
  { intros [x y] Member.
    pose proof (Valid _ Member) as Old.
    destruct x; try solve [split; [reflexivity|exact Old]].
    destruct x; try solve [split; [reflexivity|exact Old]].
    cbn [fst]. destruct (find _ _) as [[m q]|]; [|auto].
    destruct (alias_of _ _) as [k|] eqn:Target; [|auto].
    destruct (Nat.eqb _ _); [|auto]. split; [reflexivity|].
    pose proof (alias_target _ _ _ _ Valid Target) as New.
    destruct k; exact New. }
  split.
  - rewrite map_map. replace (map _ aliases) with (map fst aliases); [exact Here|].
    apply map_ext_in. intros a Member. symmetry. exact (proj1 (Keep a Member)).
  - intros a Member. apply in_map_iff in Member as [old [<- At]].
    exact (proj2 (Keep old At)).
Qed.

Local Lemma selected_root md sy f plan d :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some plan -> In (d,P) (Validate.temp_defs f) ->
  let fr := pl_frame (entry_plan f plan) in
  rooted (fr_roots fr) (fr_aliases fr) d.
Proof.
  intros Valid Fn Lower Def.
  assert (Base : rooted (fr_roots (pl_frame plan)) (fr_aliases (pl_frame plan)) d).
  { unfold lower_function in Lower.
    destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
    destruct (signature _ _) in Lower; [|discriminate].
    destruct (return_protocol _) in Lower; [|discriminate].
    destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame in Lower;
      [|discriminate].
    destruct (all_some _ _) in Lower; [|discriminate].
    destruct (public_object _) in Lower; [|discriminate].
    injection Lower as <-. refine (frame_root _ _ _ _ _ _ _ _ _ Frame).
    exact (fused_pointer _ _ _ _ Valid Fn Def Fused). }
  unfold entry_plan, share_param_lowers. destruct (shared_flights _);
    [exact Base|apply shared_root; exact Base].
Qed.

(** ## Offsets in the chosen frame

    The allocator lays out all the roots before it resolves
    the aliases. A key shared by both words would have to be
    both a payload slot and a root. *)

Local Lemma root_present roots base slots i k :
  In k roots ->
  Amd64AllocatedSpill.present (fst (fold_left (lower_slot base) roots (slots,i))) k.
Proof.
  revert slots i. induction roots as [|x roots IH]; intros slots i Here; [contradiction|].
  cbn [fold_left lower_slot]. destruct Here as [<-|Here].
  - apply Amd64AllocatedSpill.roots_preserve, Amd64AllocatedSpill.added. now right.
  - now apply IH.
Qed.

Local Lemma allocated_root plan names cm rm d :
  let fr := pl_frame plan in
  rooted (fr_roots fr) (fr_aliases fr) d ->
  exists off, slot (rc_cx (build_rctx plan names cm rm)) (KLower (KTmp d)) = Some off.
Proof.
  intros fr [Here Valid]. unfold build_rctx. fold fr.
  destruct (fold_left plain_slot _ _) as [[plain locals] len].
  destruct (place_callee_saves _ _ _) as [saves bytes].
  set (base := bytes + _ + _).
  pose proof (root_present (fr_roots fr) base plain 0) as Present.
  destruct (fold_left (lower_slot _) _ _) as [roots count].
  apply Amd64AllocatedSpill.aliases_present. destruct Here as [Root|Alias].
  - left. exact (Present _ Root).
  - right. apply in_map_iff in Alias as [[x y] [Eq Member]].
    cbn [fst] in Eq. subst x. exists y. split; [exact Member|].
    specialize (Valid _ Member). destruct y; try contradiction. exact (Present _ Valid).
Qed.

Local Lemma address_apart plan names cm rm n d off :
  let fr := pl_frame plan in
  let cx := rc_cx (build_rctx plan names cm rm) in
  Amd64Layout.locals_sized plan ->
  rooted (fr_roots fr) (fr_aliases fr) d ->
  slot cx (KTmp n) = Some off ->
  slot cx (KLower (KTmp d)) <> Some off.
Proof.
  intros fr cx Sized [_ Valid] Address Root.
  destruct (allocated_offset_source _ _ _ _ _ _ _ Sized Address Root)
    as [src [[Direct|Alias] [Bound|Lower]]].
  - congruence.
  - subst src. exact (Valid _ Lower).
  - subst src. exact (Valid _ Alias).
  - specialize (Valid _ Alias) as Plain. specialize (Valid _ Lower) as IsRoot.
    destruct src; contradiction.
Qed.

(** The names appear once in the numbered table. Recording the
    class of a later name cannot change the entry for d. *)
Local Lemma assigned_class names start cm acc i d k :
  NoDup names -> nth_error names i = Some d -> zmap_find_nat (start + i)%nat cm = Some k ->
  nm_find d (build_name_class_map names start cm acc) = Some k.
Proof.
  assert (Keep : forall xs j init, ~ In d xs ->
      nm_find d (build_name_class_map xs j cm init) = nm_find d init).
  { induction xs as [|x xs IH]; intros j init Absent; [reflexivity|].
    cbn [build_name_class_map]. rewrite IH by (intro H; apply Absent; now right).
    destruct (zmap_find_nat _ _); [|reflexivity].
    rewrite nm_find_add. destruct (name_eqb _ _) eqn:Eq; [|reflexivity].
    apply term_eqb_eq in Eq. exfalso. apply Absent. now left. }
  revert start acc i. induction names as [|x xs IH]; intros start acc [|i] Unique Name Class;
    cbn [nth_error] in Name; try discriminate; inversion Unique as [|? ? Fresh Rest]; subst.
  - injection Name as ->. cbn [build_name_class_map]. rewrite Nat.add_0_r in Class.
    now rewrite Keep, Class, nm_find_add, term_eqb_refl by exact Fresh.
  - rewrite Nat.add_succ_r in Class. cbn [build_name_class_map]. now apply (IH _ _ i).
Qed.

Local Lemma chosen_class plan names cm rm d k i :
  NoDup names -> nth_error names i = Some d -> zmap_find_nat i cm = Some k ->
  nm_find d (rc_class (build_rctx plan names cm rm)) = Some k.
Proof.
  intros Unique Name Class. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] len].
  destruct (place_callee_saves _ _ _) as [saves bytes].
  destruct (fold_left (lower_slot _) _ _).
  exact (assigned_class _ O _ _ i _ _ Unique Name Class).
Qed.

(** ## A pointer definition in the selected function

    The validation and lowering results refer to the same
    function. The context records whether the function links
    its frame, but this choice leaves the class table and the
    offsets unchanged. *)

Theorem selected_pointer_root md sy f plan rc d :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some plan -> context_selection sy f plan rc ->
  In (d,P) (Validate.temp_defs f) ->
  nm_find d (rc_class rc) = Some P /\
  exists root, slot (rc_cx rc) (KLower (KTmp d)) = Some root /\
    forall n, slot (rc_cx rc) (KTmp n) <> Some root.
Proof.
  intros Valid Fn Lower Selected Def.
  pose proof (selected_root _ _ _ _ _ Valid Fn Lower Def) as Rooted.
  assert (Sized : Amd64Layout.locals_sized (entry_plan f plan)).
  { pose proof (validated_locals _ _ _ _ Valid Fn Lower) as Locals.
    unfold entry_plan, share_param_lowers. destruct (shared_flights _); exact Locals. }
  pose proof (function_numbered f) as Numbered.
  pose proof (validated_value_index _ _ _ _ Valid Fn Def eq_refl) as Value.
  unfold context_selection in Selected.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [_ [Unique _]].
  destruct Value as [i [_ [Name [_ Class]]]].
  destruct Selected as [rm [_ Choice]]. rewrite Choice. cbn [rc_cx rc_class].
  split; [exact (chosen_class _ _ _ _ _ _ _ Unique Name Class)|].
  destruct (allocated_root (entry_plan f plan) (rev' ns) cm rm d Rooted) as [root Slot].
  exists root. split; [exact Slot|]. intros n Address.
  exact (address_apart _ _ _ _ _ _ _ Sized Rooted Address Slot).
Qed.

(** The address can occupy a register or a spill slot. In both
    cases the emitter can write the pointer's two words without
    either write overwriting the other. *)
Theorem selected_pointer_destination md sy f plan rc d :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some plan -> context_selection sy f plan rc ->
  In (d,P) (Validate.temp_defs f) ->
  exists l root, pointer_destination rc d l root.
Proof.
  intros Valid Fn Lower Selected Def.
  destruct (selected_pointer_root _ _ _ _ _ _ Valid Fn Lower Selected Def)
    as [Class [root [Slot Apart]]].
  pose proof (selected_homes _ _ _ _ Lower Selected) as Homes.
  pose proof (validated_value_index _ _ _ _ Valid Fn Def eq_refl) as Value.
  unfold accepted_homes in Homes.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Value as [i [_ [Name [Typed _]]]]. destruct Homes as [rm [_ Words]].
  pose proof (value_home _ _ _ _ _ _ Words Typed Name) as Home.
  unfold numbered_home in Home.
  eexists _,root. split; [exact Home|]. split; [exact Slot|]. split.
  - intro Same. rewrite Same in Home.
    exact (Apart d (proj2 (Amd64AllocatedHome.home_cases _ _ _ Home))).
  - destruct (numbered_location _ _ _); try exact I. unfold temp_is_w. now rewrite Class.
Qed.

Corollary selected_let_destination md sy f plan rc b d op args :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some plan -> context_selection sy f plan rc ->
  In b (fn_blocks f) -> In (Let d P op args) (b_insts b) ->
  exists l root, pointer_destination rc d l root.
Proof.
  intros Valid Fn Lower Selected Block Inst.
  apply (selected_pointer_destination _ _ _ _ _ _ Valid Fn Lower Selected).
  apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
  apply in_or_app. right. apply in_flat_map. exists (Let d P op args).
  split; [exact Inst|now left].
Qed.
