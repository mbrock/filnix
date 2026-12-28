(** We prove the frame properties needed by the AMD64
    certificate producer. The register map determines both
    which spills survive and which callee-saved registers
    the prologue saves. The proof works for every map. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Order Fuse FrameSlots Abi Layout Regs RegsProof
  Amd64Lowering Amd64AllocatedState Amd64AllocatedPool Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedDefs Amd64AllocatedOffsets Amd64AllocatedClasses
  Amd64AllocatedChoice Amd64Survives Amd64AllocatedDestination Amd64AllocatedOverlap
  Amd64Frame Amd64Layout Amd64AllocatedLayout Amd64EmitAllocation Amd64EmitPools Amd64AllocatedCollision.
From Backend Require CheckGuardProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Space for the saved registers

    The save area follows the last plain slot and precedes
    the [[root|roots]]. All these offsets count bytes down
    from the frame pointer. *)

Definition frame_word cx off := 8 <= off <= cx_base cx - 16 /\ off mod 8 = 0.

Definition before_roots cx count off := off <= cx_base cx - 16 - 8 * count.

Definition thread_offset rc :=
  match slot (rc_cx rc) KThread with Some off => off | None => 0 end.

Definition saved_register rc r := In r (map fst (rc_saves rc)).

Record frame_ready rc count : Prop := {
  base_bounds : 0 <= count /\ 16 + 8 * count <= cx_base (rc_cx rc) <= cx_size (rc_cx rc);
  base_aligned : cx_base (rc_cx rc) mod 8 = 0;
  word_bounds : forall k d, slot (rc_cx rc) k = Some d -> frame_word (rc_cx rc) d;
  thread_at : slot (rc_cx rc) KThread = Some (thread_offset rc);
  thread_before : before_roots (rc_cx rc) count (thread_offset rc);
  thread_only : forall k, slot (rc_cx rc) k = Some (thread_offset rc) -> k = KThread;
  save_bounds : forall r d, In (r,d) (rc_saves rc) ->
    frame_word (rc_cx rc) d /\ before_roots (rc_cx rc) count d;
  save_only : forall r d, In (r,d) (rc_saves rc) -> forall k, slot (rc_cx rc) k <> Some d;
  save_unique : NoDup (map snd (rc_saves rc));
  saves_callee : forall r, saved_register rc r -> hreg_callee_saved r = true
}.

Lemma aligned_saves regs used :
  used mod 8 = 0 ->
  forall r d, In (r,d) (saves_from regs used) -> d mod 8 = 0.
Proof.
  revert used. induction regs as [|s regs IH]; intros used Aligned r d Here; [contradiction|].
  assert (Next : (used + eight) mod 8 = 0).
  { unfold eight. rewrite Z.add_mod, Aligned by lia. reflexivity. }
  destruct Here as [Eq|Later].
  - injection Eq as <- <-. exact Next.
  - exact (IH _ Next _ _ Later).
Qed.

Lemma unique_saves regs used :
  NoDup (map snd (saves_from regs used)).
Proof.
  revert used. induction regs as [|r regs IH]; intro used; [constructor|].
  cbn [saves_from map snd]. constructor; [|apply IH].
  intro Dup. apply in_map_iff in Dup as [[q d] [Eq Hit]].
  cbn [snd] in Eq. pose proof (saves_from_offs_gt _ _ _ _ Hit). lia.
Qed.

Lemma saves_names regs used : map fst (saves_from regs used) = regs.
Proof.
  revert used. induction regs as [|r regs IH]; intro used; [reflexivity|].
  cbn [saves_from map fst]. now rewrite IH.
Qed.

Lemma used_callee rm r :
  In r (collect_used_cs_acc callee_saved_hregs (ZMap.elements rm) []) ->
  hreg_callee_saved r = true.
Proof.
  rewrite collect_used_cs_acc_eq. cbn [rev app].
  intro Here. apply filter_In in Here as [Member _].
  unfold callee_saved_hregs in Member. cbn [In] in Member. intuition subst; reflexivity.
Qed.

Lemma sized_nonnegative pl : locals_sized pl -> frame_locals_nonneg (pl_frame pl).
Proof.
  intros Sized. apply Forall_forall. intros k Hit. destruct k; try exact I.
  eapply Sized. exact Hit.
Qed.


(** ## Computing the areas

    The layout protects the thread slot before it processes
    the root list. Alias resolution leaves that slot unchanged.
    We retain the total sizes needed to justify the stores
    that clear the roots at entry. *)

Definition root_count pl := Zlength (fr_roots (pl_frame pl)).

Definition used_regs rm := collect_used_cs_acc callee_saved_hregs (ZMap.elements rm) [].

Lemma placed_frame pl names cm rm :
  locals_sized pl -> reserves_thread (pl_frame pl) ->
  let rc := build_rctx pl names cm rm in
  exists used thread,
    0 <= used /\ used mod 8 = 0 /\
    slot (rc_cx rc) KThread = Some thread /\ thread <= used /\
    rc_saves rc = saves_from (used_regs rm) used /\
    cx_base (rc_cx rc) =
      used + 8 * Z.of_nat (List.length (used_regs rm)) + 16 + 8 * root_count pl.
Proof.
  intros Sized (Here & Fresh & Safe) rc.
  set (regs := build_name_reg_map names O rm nm_empty).
  set (plain := rplain_keys regs (pl_frame pl)).
  assert (Kept : In KThread plain).
  { unfold plain, rplain_keys. apply filter_In. split; [exact Here|reflexivity]. }
  assert (Empty : bounded_by nm_empty 0).
  { intros k d Hit. rewrite nm_find_empty in Hit. discriminate. }
  assert (Initial : 0 <= 0) by lia.
  pose proof (plain_slots_bounded plain nm_empty nm_empty 0
    (Amd64AllocatedLayout.allocated_locals _ regs Sized) Initial eq_refl Empty) as Bounds.
  assert (NotLocal : forall n size, KThread <> KLocal n size) by discriminate.
  pose proof (Amd64AllocatedSpill.plain_present plain nm_empty nm_empty 0 KThread
    NotLocal (or_intror Kept)) as Thread.
  unfold rc, build_rctx. fold regs plain.
  destruct (fold_left plain_slot plain (nm_empty,nm_empty,0))
    as [[slots locals] used] eqn:Place.
  destruct Bounds as (Nonneg & Aligned & Inside).
  destruct Thread as (thread & At). cbn [fst] in At.
  specialize (Inside _ _ At).
  rewrite place_callee_saves_spec. fold (used_regs rm). cbn [rev app].
  pose proof (thread_kept _ (used + eight * Z.of_nat (List.length (used_regs rm)) +
    sixteen + eight * root_count pl) slots 0 Fresh) as Roots.
  unfold root_count in Roots.
  destruct (fold_left (lower_slot _) _ _) as [all count] eqn:Layout.
  cbn [fst] in Roots.
  exists used,thread. split; [exact Nonneg|]. split; [exact Aligned|].
  split.
  - unfold slot. cbn [rc_cx cx_slots]. now rewrite thread_unaliased, Roots.
  - split; [lia|]. now split.
Qed.


Theorem allocated_frame_ready pl names cm rm :
  locals_sized pl -> reserves_thread (pl_frame pl) ->
  frame_ready (build_rctx pl names cm rm) (root_count pl).
Proof.
  intros Sized Reserved.
  pose proof (allocated_frame_layout pl names cm rm Sized) as [Slots [Limit Origins]].
  destruct (placed_frame pl names cm rm Sized Reserved)
    as (used & thread & Pos & Aligned & At & Above & Saves & Base).
  set (rc := build_rctx pl names cm rm) in *.
  assert (Thread : thread_offset rc = thread) by (unfold thread_offset; now rewrite At).
  assert (Count : 0 <= root_count pl).
  { unfold root_count. rewrite Zlength_correct. lia. }
  constructor.
  - split; [exact Count|lia].
  - rewrite Base. replace 16 with (8 * 2) by lia.
    replace (used + 8 * Z.of_nat (List.length (used_regs rm)) + 8 * 2 + 8 * root_count pl)
      with (used + (Z.of_nat (List.length (used_regs rm)) + 2 + root_count pl) * 8) by ring.
    now rewrite Z.mod_add by lia.
  - intros k d Slot. destruct (Slots _ _ Slot) as [Bounds Align].
    split; [specialize (Origins _ _ Slot); lia|exact Align].
  - now rewrite Thread.
  - unfold before_roots. rewrite Thread. lia.
  - apply thread_distinct; [exact Sized|exact Reserved|now rewrite Thread].
  - intros r d InSave. rewrite Saves in InSave.
    pose proof (saves_from_bounds _ _ _ _ InSave) as Bounds. unfold eight in Bounds.
    pose proof (aligned_saves _ _ Aligned _ _ InSave) as Align.
    assert (Enough : 8 <= d).
    { pose proof (Z.mod_pos_bound d 8). pose proof (Z.div_mod d 8). lia. }
    split; [split; [lia|exact Align]|unfold before_roots; lia].
  - intros r d InSave. exact (proj2 (build_rctx_save_slots_disjoint _ _ _ _ _ _
      (sized_nonnegative _ Sized) InSave)).
  - rewrite Saves. apply unique_saves.
  - intros r InSave. unfold saved_register in InSave. rewrite Saves, saves_names in InSave.
    now apply used_callee in InSave.
Qed.

Lemma ready_flags cx reg classes saves framed sy other more count :
  frame_ready (mkRCtx cx reg classes saves framed sy) count ->
  frame_ready (mkRCtx cx reg classes saves other more) count.
Proof.
  intros [Base Align Words Thread Above Only Bounds Sep Unique Callee].
  constructor; assumption.
Qed.

Theorem assigned_frame md f sy pl names cm rm framed :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  frame_ready (assigned_context sy f pl names cm rm framed) (root_count (entry_plan f pl)).
Proof.
  intros Valid Fn Lower.
  pose proof (allocated_frame_ready _ names cm rm
    (entry_locals _ _ _ _ Valid Fn Lower) (entry_thread _ _ _ Lower)) as Ready.
  unfold assigned_context. destruct (build_rctx _ _ _ _) as [cx reg classes saves flag more].
  exact (ready_flags _ _ _ _ _ _ _ _ _ Ready).
Qed.


(** ## Values and homes

    The incoming moves and the body use the same name
    table. A value in a callee-saved register has a save
    slot. A spill has an aligned offset away from every
    such slot and the thread pointer. *)

Definition writable_register rc r :=
  hreg_callee_saved r = true -> saved_register rc r.

Definition temporary_slot rc d :=
  frame_word (rc_cx rc) d /\ d <> thread_offset rc /\
  forall r, ~ In (r,d) (rc_saves rc).

Definition usable_home rc n :=
  match nm_find n (rc_reg rc) with
  | Some r => writable_register rc r
  | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\ temporary_slot rc d
  end.

Lemma slot_usable rc count k d :
  frame_ready rc count -> k <> KThread -> slot (rc_cx rc) k = Some d ->
  temporary_slot rc d.
Proof.
  intros Ready Other Hit. split; [exact (word_bounds _ _ Ready _ _ Hit)|]. split.
  - intro Eq. subst d. exact (Other (thread_only _ _ Ready _ Hit)).
  - intros r Saved. exact (save_only _ _ Ready _ _ Saved k Hit).
Qed.

Lemma assigned_registers f sy pl tm cm ns count rm framed n i :
  numbering f = (tm,cm,ns,count) -> nm_find n tm = Some i ->
  let rc := assigned_context sy f pl (rev' ns) cm rm framed in
  nm_find n (rc_reg rc) = zmap_find_nat i rm.
Proof.
  intros Numbers Id rc. pose proof (function_numbered f) as Numbered.
  unfold numbering in Numbers. rewrite Numbers in Numbered.
  destruct Numbered as [_ [Unique [Lookup _]]]. apply Lookup in Id.
  unfold rc, assigned_context. cbn [rc_reg]. rewrite build_rctx_regs.
  exact (register_assignment _ O _ nm_empty _ _ Unique Id (nm_find_empty _ _)).
Qed.

Theorem assigned_home md f sy pl tm cm ns count rm framed n k :
  Validate.valid md = Some true -> In (IFunc f) md -> lower_function sy f = Some pl ->
  numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  In (n,k) (Validate.temp_defs f) -> Validate.proof_class k = false ->
  let rc := assigned_context sy f pl (rev' ns) cm rm framed in
  nm_find n (rc_class rc) = Some k /\ usable_home rc n.
Proof.
  intros Valid Fn Lower Numbers Pass Def Value rc.
  pose proof (any_assignment _ _ _ _ _ _ _ _ _ framed Valid Fn Lower Numbers Pass) as Facts.
  destruct (checked_home _ _ _ _ _ _ _ Facts n k Def Value) as (i & Id & Name & Class & Home).
  pose proof (function_numbered f) as Numbered.
  assert (Unique : NoDup (rev' ns)).
  { unfold numbering in Numbers. rewrite Numbers in Numbered. exact (proj1 (proj2 Numbered)). }
  fold rc in Home.
  split.
  - exact (Amd64AllocatedDestination.chosen_class _ _ _ _ _ _ _ Unique Name Class).
  - unfold usable_home, numbered_home, numbered_location, key_pm_loc in *.
    pose proof (assigned_registers _ sy pl _ _ _ _ rm framed _ _ Numbers Id) as Reg.
    fold rc in Reg. rewrite Reg in Home |- *.
    destruct (zmap_find_nat i rm) as [r|] eqn:Place.
    + intro Saved. exact (build_rctx_used_callee_saved _ _ _ _ _ _ Place Saved).
    + destruct (slot (rc_cx rc) (KTmp n)) as [d|] eqn:Slot; [|discriminate].
      exists d. split; [reflexivity|]. eapply (slot_usable rc _ (KTmp n));
        [exact (assigned_frame _ _ _ _ _ _ _ _ Valid Fn Lower)|discriminate|exact Slot].
Qed.
