(** The frame allocator reuses a spill slot only after the last read
    of its old contents. We relate its scan of the fused blocks to
    the homes of [[temporary|temporaries]] in the located program.
    A [[root]] holds a [[capability]] and never shares an offset with
    a spilled address or scalar. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Cfg Validate Semantics Dominance Walk.
From Backend Require Import OrderNames OrderOperations LivenessNames LivenessCells
  LivenessRounds LivenessSweep LivenessTotal.
From Backend Require OrderProof CheckGuardProof.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi Layout Regs
  Amd64Layout Amd64Lowering Amd64Survives Amd64StaticUsesLines
  Amd64AllocatedDestination Amd64AllocatedOffsets Amd64AllocatedOverlap Amd64AllocatedDefs Amd64AllocatedFrame
  Amd64AllocatedTouches Amd64AllocatedPoints Amd64AllocatedCoverage
  Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedGraph
  LocatedStages LocatedFrameDemand LocatedSharedCaps.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## From a frame offset to a slot

    The compiler can omit the frame link when the function never
    reaches a safepoint. Either choice leaves the offsets in the
    allocated context unchanged. *)

Lemma slot_context sy f pl rc : allocated_context sy f pl = Some rc ->
  context_selection sy f pl rc.
Proof.
  unfold allocated_context, context_selection. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|] eqn:A; [|discriminate].
  intro E. injection E as <-. exists rm. now split.
Qed.

Lemma payload_slot f pl rc n off :
  HSlot off = pm_home (allocated_placement f pl rc) n ->
  slot (rc_cx rc) (KTmp n) = Some off.
Proof.
  cbn [pm_home allocated_placement temp_home].
  unfold temp_home. destruct (has_home _ _ _); [|discriminate].
  cbn [key_pm_loc]. destruct (nm_find _ _); [discriminate|].
  destruct (slot _ _); cbn; congruence.
Qed.

(** The snapshot is absent from the source definitions, but the frame
    pass sees it among the parameters. Fusion preserves all those
    pointer definitions, including the hidden one. *)
Lemma body_root md sy f pl d : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In (d,P) (function_temps f) ->
  let fr := pl_frame (entry_plan f pl) in
  Amd64AllocatedDestination.rooted (fr_roots fr) (fr_aliases fr) d.
Proof.
  intros V M L Def. unfold lower_function in L.
  destruct (fused_blocks _ _) as [bs|] eqn:F; [|discriminate].
  destruct (signature _ _) in L; [|discriminate]. destruct (return_protocol _) in L; [|discriminate].
  destruct (Abi.frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame in L; [|discriminate].
  destruct (all_some _ _) in L; [|discriminate]. destruct (public_object _) in L; [|discriminate].
  injection L as <-. unfold entry_plan, share_param_lowers.
  assert (Base : Amd64AllocatedDestination.rooted (fr_roots fr) (fr_aliases fr) d).
  { refine (Amd64AllocatedDestination.frame_root _ _ _ _ _ _ _ _ _ Frame).
    pose proof (fused_results_preserved _ (body_params f) _ _ F) as Kept.
    change (values_of (function_temps f) = values_of (frame_temps (body_params f) bs)) in Kept.
    assert (In (d,P) (values_of (function_temps f))) as Here by (apply filter_In; now split).
    rewrite Kept in Here. apply filter_In in Here as [Here _]. split; [exact Here|].
    intros k I Word. assert (In (d,k) (values_of (frame_temps (body_params f) bs))) as J
      by (apply filter_In; split; [exact I|cbn [snd]; now rewrite Word]).
    rewrite <- Kept in J. apply filter_In in J as [J _].
    exact (unique_class _ _ _ _ (valid_function_temps _ _ V M) J Def). }
  destruct (shared_flights _); [exact Base|now apply Amd64AllocatedDestination.shared_root].
Qed.

Lemma root_excludes_payload md f pl rc n d off :
  valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl ->
  context_selection (module_symbols md) f pl rc -> In (d,P) (function_temps f) ->
  HSlot off = pm_lower (allocated_placement f pl rc) d ->
  HSlot off = pm_home (allocated_placement f pl rc) n -> False.
Proof.
  intros V M L C Def Root Addr. apply payload_slot in Addr. symmetry in Root.
  apply lower_slot_home in Root as [_ Root]. unfold context_selection in C.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count]. destruct C as (rm & _ & Choice).
  rewrite Choice in Addr, Root. exact (Amd64AllocatedDestination.address_apart _ (rev' ns) cm rm _ _ _
    (Amd64EmitPools.entry_locals _ _ _ _ V M L) (body_root _ _ _ _ _ V M L Def) Addr Root).
Qed.

(** Only two payloads need an interval comparison. If both names
    occupy the same offset, they must refer to the same pool entry. *)
Lemma overlapping_payloads md f pl rc n d off x :
  valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl ->
  context_selection (module_symbols md) f pl rc ->
  overlap f x (fun a => a = n \/ a = d) ->
  HSlot off = pm_home (allocated_placement f pl rc) n ->
  HSlot off = pm_home (allocated_placement f pl rc) d -> n = d.
Proof.
  intros V M L C Both N D. apply payload_slot in N, D.
  assert (Sized : locals_sized (entry_plan f pl)).
  { pose proof (validated_locals _ _ _ _ V M L) as Locals.
    unfold entry_plan, share_param_lowers. destruct (shared_flights _); exact Locals. }
  unfold context_selection in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct C as (rm & _ & Choice). rewrite Choice in N,D. cbn [rc_cx] in N,D.
  destruct (allocated_offset_source _ (rev' ns) cm rm _ _ _ Sized N D) as (src & A & B).
  exact (lowered_sources _ _ _ _ _ L Both n d src (or_introl eq_refl) (or_intror eq_refl) A B).
Qed.

(** ## The two scans of the frame

    The forward scan sees definitions, uses and live entries. The
    backward scan sees the same definitions and uses, but it reads
    live exits instead of entries. We need both kinds of boundary
    when a value crosses a block without an explicit use there. *)

Lemma first_bound (R : Z -> Z -> Prop) skip n t ts v :
  (forall z, R z z) ->
  StronglySorted (fun a b : touch * Z => R (snd a) (snd b)) ts ->
  In t ts -> Amd64AllocatedTouches.mentions skip n t = true ->
  nm_find n (first_touches skip ts) = Some v -> R v (snd t).
Proof.
  intros Refl Sorted Here Read. rewrite Amd64AllocatedTouches.scan.
  induction Sorted as [|a ts Sorted IH Front]; [contradiction|].
  cbn [find]. destruct (Amd64AllocatedTouches.mentions skip n a) eqn:Seen.
  - intro E. injection E as <-. destruct Here as [<-|Later]; [apply Refl|].
    exact (proj1 (Forall_forall _ _) Front _ Later).
  - destruct Here as [<-|Later]; [congruence|now apply IH].
Qed.

Definition boundaries ts n lo hi :=
  (forall ns x, In (TouchLiveIn ns,x) ts -> In n ns -> lo <= x) /\
  (forall ns x, In (TouchLiveOut ns,x) ts -> In n ns -> x <= hi).

Lemma range_boundaries ps bs rs lin lout r :
  temp_liveness bs = Some (lin,lout) -> computed_ranges ps bs = Some rs -> In r rs ->
  boundaries (touch_log ps bs lin lout) (rg_name r) (rg_start r) (rg_stop r).
Proof.
  intro Live. unfold computed_ranges, temp_ranges. rewrite Live.
  destruct (all_some _ _) as [raw|] eqn:Ranges; [|discriminate].
  intros Done Here. injection Done as <-. apply CheckGuardProof.sort_members in Here.
  destruct (all_some_out _ _ _ _ Ranges Here) as [pair [At Found]].
  fold (touch_log ps bs lin lout) in Found.
  destruct (nm_find _ _) as [lo|] eqn:Lo in Found; [|discriminate].
  destruct (nm_find _ _) as [hi|] eqn:Hi in Found; [|discriminate].
  destruct (class_pool _) in Found; [|discriminate]. injection Found as <-.
  pose proof (log_order ps bs lin lout) as Sorted.
  unfold rev' in Lo. rewrite <- rev_alt in Lo.
  split; intros ns x Entry Member.
  - refine (first_bound Z.le false _ (TouchLiveIn ns,x) _ _ Z.le_refl
      (Amd64AllocatedTouches.chronological _ Sorted) _ _ Lo).
    + now rewrite <- in_rev.
    + apply existsb_exists. exists (fst pair). split; [exact Member|apply term_eqb_refl].
  - refine (first_bound (fun a b => b <= a) true _ (TouchLiveOut ns,x) _ _
      Z.le_refl Sorted Entry _ Hi).
    apply existsb_exists. exists (fst pair). split; [exact Member|apply term_eqb_refl].
Qed.

(** When subtraction removes a name from a boundary, the adjacent
    block must account for it. This implication needs no sorting
    invariant on either input. *)
Lemma boundary_difference n xs ys :
  In n xs -> In n (nsubtract xs ys) \/ In n ys.
Proof.
  unfold nsubtract, ord_subtract.
  match goal with |- context[subtract_steps _ ?k _ _] => generalize k end.
  intro fuel. revert xs ys. induction fuel as [|fuel IH]; intros [|x xs] [|y ys] H;
    try contradiction; try now left.
  cbn [subtract_steps]. destruct (term_compare x y) eqn:E.
  - apply OrderProof.term_compare_eq in E. subst y. destruct H as [<-|H]; [right; now left|].
    destruct (IH xs ys H); auto using in_cons.
  - destruct H as [<-|H]; [left; now left|].
    destruct (IH xs (y::ys) H); auto using in_cons.
  - destruct (IH (x::xs) ys H); auto using in_cons.
Qed.

Definition entry_names lin bs :=
  match bs with [] => [] | b::_ => names_at lin (fb_label b) end.

Definition exit_delta b := 1 + Zlength (fb_insts b).

(** A block that neither reads nor defines a name must pass it
    through unchanged. The two implications let us follow a missing
    entry backwards and a missing exit forwards in layout order. *)
Definition continuous bs lin lout n := forall b, In b bs ->
  (exists q, block_point b n q /\ 0 <= q <= exit_delta b) \/
  (In n (names_at lin (fb_label b)) <-> In n (names_at lout (fb_label b))).

Definition at_cut lin lout b n q :=
  0 <= q <= exit_delta b /\
  (In n (names_at lin (fb_label b)) \/ exists a, block_point b n a /\ a <= q) /\
  (In n (names_at lout (fb_label b)) \/ exists a, block_point b n a /\ q <= a).

Definition along bs p (P : fblock -> Z -> Prop) :=
  forall pre b post, bs = pre ++ b :: post -> P b (p + block_points pre).

Lemma along_cons b bs p P :
  along (b::bs) p P <-> P b p /\ along bs (p + exit_delta b + 1) P.
Proof.
  unfold along, exit_delta. split.
  - intro H. split.
    + specialize (H [] b bs eq_refl). now rewrite Z.add_0_r in H.
    + intros pre a post E. specialize (H (b::pre) a post (f_equal (cons b) E)).
      cbn [block_points] in H. replace (p + (1 + Zlength (fb_insts b)) + 1 + block_points pre)
        with (p + (2 + Zlength (fb_insts b) + block_points pre)) by lia. exact H.
  - intros [First Rest] [|c pre] a post E.
    + injection E as <- <-. now rewrite Z.add_0_r.
    + injection E as <- E. cbn [block_points]. specialize (Rest pre a post E).
      replace (p + (2 + Zlength (fb_insts b) + block_points pre))
        with (p + (1 + Zlength (fb_insts b)) + 1 + block_points pre) by lia. exact Rest.
Qed.

Lemma scan_intervals bs lin lout n lo hi prev p acc :
  continuous bs lin lout n ->
  boundaries (snd (block_touches bs lin lout prev p acc)) n lo hi ->
  along bs p (fun b x => forall q, block_point b n q -> lo <= x + q <= hi) ->
  (In n prev -> lo <= p) ->
  (In n (entry_names lin bs) -> p <= hi) /\
  along bs p (fun b x => forall q, at_cut lin lout b n q -> lo <= x + q <= hi).
Proof.
  revert prev p acc. induction bs as [|b bs IH]; intros prev p acc Flow Bounds Points Prior.
  { split; [intros []|intros [|? ?] a post E; discriminate]. }
  apply along_cons in Points as [Here Later].
  cbn [block_touches] in Bounds. rewrite Amd64AllocatedPoints.advance_insts in Bounds.
  replace (p + 1 + Zlength (fb_insts b)) with (p + exit_delta b) in Bounds by (unfold exit_delta; lia).
  assert (Start : In n (names_at lin (fb_label b)) -> lo <= p).
  { intro Live. destruct (boundary_difference _ _ prev Live) as [Fresh|Old]; [|auto].
    eapply (proj1 Bounds); [|exact Fresh]. apply Amd64AllocatedPoints.preserve_blocks.
    right. right. apply Amd64AllocatedPoints.preserve_insts. right. now left. }
  assert (Width : 0 <= exit_delta b) by (unfold exit_delta; rewrite Zlength_correct; lia).
  pose proof (Flow b (or_introl eq_refl)) as Pass.
  assert (Next : In n (names_at lout (fb_label b)) -> lo <= p + exit_delta b + 1).
  { intro Out. destruct Pass as [(q & Point & Limit)|Same].
    - specialize (Here q Point). lia.
    - specialize (Start (proj2 Same Out)). lia. }
  destruct (IH _ _ _ (fun a H => Flow a (or_intror H)) Bounds Later Next) as [Ahead Rest].
  assert (End : In n (names_at lout (fb_label b)) -> p + exit_delta b <= hi).
  { intro Out. destruct (boundary_difference _ _ (entry_names lin bs) Out) as [Last|More].
    - eapply (proj2 Bounds); [|exact Last]. apply Amd64AllocatedPoints.preserve_blocks. now left.
    - specialize (Ahead More). lia. }
  split.
  - intro Live. destruct Pass as [(q & Point & Limit)|Same].
    + specialize (Here q Point). lia.
    + specialize (End (proj1 Same Live)). lia.
  - apply along_cons. split; [|exact Rest]. intros q (Limit & Before & After). split.
    + destruct Before as [InB|(a & Point & Le)]; [specialize (Start InB)|specialize (Here a Point)]; lia.
    + destruct After as [Out|(a & Point & Le)]; [specialize (End Out)|specialize (Here a Point)]; lia.
Qed.

(** ## The last round of liveness

    A successful scan ends with a round that changes no entry.
    Each block occurs in that round, even when the function never
    reaches it. We can therefore read the equation for every block
    in the order in which the frame allocator lays them out. *)

Lemma stable_sweep bs succs order m flag :
  let run := sweep (visit_name bs succs) order m flag in
  snd run = false -> flag = false /\ fst run = m /\
    forall l, In l order -> names_at m l = LivenessNames.equation bs succs l m.
Proof.
  revert m flag. induction order as [|a rest IH]; intros m flag; cbn zeta.
  - intro F. split; [exact F|]. split; [reflexivity|intros l []].
  - rewrite sweep_cons. unfold visit_name, LivenessCells.replace.
    destruct (names_eqb _ _) eqn:Equal; cbn [fst snd]; intro Done.
    + destruct (IH _ _ Done) as [F [Same Stable]]. split; [exact F|]. split; [exact Same|].
      intros l [<-|Here]; [now apply names_equal|auto].
    + discriminate (proj1 (IH _ _ Done)).
Qed.

Lemma stable_rounds bs succs order fuel m :
  let run := iterate (pass order (visit_name bs succs)) fuel m in
  snd run = false -> forall l, In l order ->
    names_at (fst run) l = LivenessNames.equation bs succs l (fst run).
Proof.
  revert m. induction fuel as [|fuel IH]; intro m; cbn [iterate].
  - intro Done. destruct (stable_sweep _ _ _ _ _ Done) as [_ [Same All]].
    unfold pass in *. now rewrite Same.
  - destruct (snd (iterate _ _ _)) eqn:Change; apply IH.
Qed.

Lemma sorted_rounds bs succs order fuel :
  LivenessCells.ready names_at canonical
    (fst (iterate (pass order (visit_name bs succs)) fuel nm_empty)).
Proof.
  apply iterate_preserves.
  - intros m Good. unfold pass. generalize false as flag. revert m Good.
    induction order as [|a rest IH]; intros m Good flag; [exact Good|].
    rewrite sweep_cons. apply IH.
    exact (visit_good _ _ _ _ _ (name_visits bs succs [a]) a m (or_introl eq_refl) Good).
  - intro l. unfold names_at. rewrite nm_find_empty. constructor.
Qed.

Lemma traversal_member bs g b : In b bs -> In (fb_label b) (traversal g bs).
Proof.
  intro B. apply in_or_app. destruct (nm_mem (fb_label b) (reached (cfg_rpo g))) eqn:R.
  - left. unfold rev'. rewrite <- rev_alt, <- in_rev.
    unfold nm_mem, reached, nm_of_list in R. rewrite nm_find_fold_add, nm_find_empty in R.
    destruct (lookup _ _) as [u|] eqn:L; [|discriminate].
    destruct (lookup_some_in _ _ _ _ L) as (k & E & Here). apply term_eqb_eq in E. subst k.
    apply in_rev in Here. apply in_map_iff in Here as [x [Eq Member]]. now injection Eq as ->.
  - right. apply filter_In. split; [now apply in_map|now rewrite R].
Qed.

Lemma by_label {A} bs (f : fblock -> A) b :
  no_dups (map fb_label bs) = true -> In b bs ->
  nm_find (fb_label b) (nm_of_list (map (fun a => (fb_label a,f a)) bs)) = Some (f b).
Proof.
  intros Unique Member. unfold nm_of_list. rewrite nm_find_fold_add.
  rewrite (lookup_rev_unique _ _ _ (f b)); [reflexivity|now rewrite map_map|].
  apply in_map_iff. now exists b.
Qed.

Theorem frame_equation bs lin lout b n :
  no_dups (map fb_label bs) = true -> temp_liveness bs = Some (lin,lout) -> In b bs ->
  (In n (names_at lin (fb_label b)) <-> In n (fst (block_gen_kill b)) \/
    (In n (names_at lout (fb_label b)) /\ ~ In n (snd (block_gen_kill b)))).
Proof.
  intros Unique. unfold temp_liveness. fold (graph_blocks bs).
  destruct (func_cfg _) as [g|]; [|discriminate].
  fold (reached (cfg_rpo g)) (traversal g bs) (inputs bs). rewrite name_rounds.
  pose proof (sorted_rounds bs (cfg_succs g) (traversal g bs) 40) as Good.
  pose proof (stable_rounds bs (cfg_succs g) (traversal g bs) 40 nm_empty) as Stable.
  destruct (iterate _ _ _) as [m changed]. destruct changed; [discriminate|].
  cbn [fst snd] in *. intros E B. injection E as <- <-.
  rewrite (Stable eq_refl _ (traversal_member _ g _ B)),
    (proj2 (equation_spec bs (cfg_succs g) (fb_label b) _ Good)).
  unfold LivenessNames.demand, inputs. rewrite (by_label _ block_gen_kill _ Unique B).
  destruct (block_gen_kill b) as [gen kill]. cbn [fst snd].
  unfold names_at at 1. rewrite (by_label _ _ _ Unique B).
  rewrite <- (proj2 (names_out _ _ (fb_label b) (successors (cfg_succs g) (fb_label b))
    (edges_valid bs) Good) n). reflexivity.
Qed.

Definition event_name ev n := In n (ev_gen ev) \/ In n (ev_kill ev).

Lemma use_origin ns ev n :
  event_name (fold_left use_event ns ev) n -> In n ns \/ event_name ev n.
Proof.
  revert ev. induction ns as [|x ns IH]; intros ev H; [now right|].
  apply IH in H as [H|H]; [left; now right|]. unfold use_event in H.
  destruct (nm_mem _ _) in H; [now right|]. unfold event_name in *. cbn [ev_gen ev_kill In] in *. tauto.
Qed.

Lemma def_origin {A} (key : A -> name) xs ev n :
  event_name (fold_left (fun e a => def_event e (key a)) xs ev) n ->
  In n (map key xs) \/ event_name ev n.
Proof.
  revert ev. induction xs as [|x xs IH]; intros ev H; [now right|].
  apply IH in H as [H|H]; [left; now right|].
  unfold event_name in *. cbn [def_event ev_gen ev_kill map In] in *. tauto.
Qed.

Lemma instruction_origin ins ev n :
  event_name (fold_left (fun e i => fold_left (fun a d => def_event a (fst d))
    (finst_defs i) (fold_left use_event (finst_uses i) e)) ins ev) n ->
  (exists i, In i ins /\ (In n (map fst (finst_defs i)) \/ In n (finst_uses i))) \/
  event_name ev n.
Proof.
  revert ev. induction ins as [|i ins IH]; intros ev H; [now right|].
  apply IH in H as [(j & J & Use)|H].
  - left. exists j. split; [now right|exact Use].
  - apply (def_origin fst) in H as [Def|H]; [left; exists i; auto using in_eq|].
    apply use_origin in H as [Use|H]; [left; exists i; auto using in_eq|now right].
Qed.

(** Every name in the generator or kill set has a point in the
    block. A [[phi]] defines its result at zero and the jump reads
    its operands at the last point. *)
Lemma event_point b n :
  In n (fst (block_gen_kill b)) \/ In n (snd (block_gen_kill b)) ->
  exists q, block_point b n q /\ 0 <= q <= exit_delta b.
Proof.
  unfold block_gen_kill. cbn [fst snd]. rewrite !names_present. intro H.
  assert (Width : 0 <= exit_delta b) by (unfold exit_delta; rewrite Zlength_correct; lia).
  apply use_origin in H as [Jump|H].
  - exists (exit_delta b). split; [right; left; auto|lia].
  - apply instruction_origin in H as [(i & I & Hit)|H].
    + apply in_split in I as (pre & post & Split). exists (1 + Zlength pre). split.
      * right. right. exists pre,i,post. auto.
      * unfold exit_delta. rewrite Split, !Zlength_correct, length_app. lia.
    + assert (Ph : forall ps ev,
        fold_left (fun e p => match p with Phi d _ _ => def_event e d end) ps ev =
        fold_left (fun e p => def_event e (match p with Phi d _ _ => d end)) ps ev).
      { induction ps as [|[d k args] ps IH]; intro ev; [reflexivity|apply IH]. }
      rewrite Ph in H. apply (def_origin (fun p => match p with Phi d _ _ => d end)) in H as [Def|[]];
        try contradiction. exists 0. split; [left; auto|lia].
Qed.

Lemma frame_continuous bs lin lout n : no_dups (map fb_label bs) = true ->
  temp_liveness bs = Some (lin,lout) -> continuous bs lin lout n.
Proof.
  intros Unique Live b B. rewrite (frame_equation _ _ _ _ n Unique Live B).
  destruct (in_dec decide_name n (fst (block_gen_kill b))) as [Gen|Gen];
    [left; apply event_point; now left|].
  destruct (in_dec decide_name n (snd (block_gen_kill b))) as [Kill|Kill];
    [left; apply event_point; now right|right; tauto].
Qed.

Theorem range_at_cut ps bs rs lin lout r :
  no_dups (map fb_label bs) = true -> temp_liveness bs = Some (lin,lout) ->
  computed_ranges ps bs = Some rs -> In r rs ->
  along bs 1 (fun b x => forall q, at_cut lin lout b (rg_name r) q ->
    rg_start r <= x + q <= rg_stop r).
Proof.
  intros Unique Live Ranges Member.
  pose proof (range_boundaries _ _ _ _ _ _ Live Ranges Member) as Bounds.
  assert (Points : along bs 1 (fun b x => forall q, block_point b (rg_name r) q ->
    rg_start r <= x + q <= rg_stop r)).
  { intros pre b post E q P. subst bs. eapply ranges_cover_point; [exact Live|exact Ranges|exact Member|].
    apply spans_here. now apply block_touch. }
  unfold touch_log in Bounds.
  refine (proj2 (scan_intervals _ _ _ _ _ _ [] 1 [(TouchPlain (map snd ps),0)]
    (frame_continuous _ _ _ _ Unique Live) _ Points ltac:(intros []))).
  destruct (existsb _ _); [|exact Bounds]. destruct Bounds as [First Last].
  split; intros ns x Here; [apply (First ns)|apply (Last ns)]; now right.
Qed.

(** ## From an IR write to the frame

    Fusion can put two IR instructions at one point. The frame
    needs only a point for the result and evidence that the old
    value spans that point. Neither the pool number nor the offset
    appears in this obligation. *)

Definition covers_frame_writes md := forall f pl rc bs lin lout dst n d,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  temp_liveness bs = Some (lin,lout) -> coexist f dst n d ->
  let kept := materialized f (allocated_blocks pl) in
  has_home (function_temps f) kept n = true -> has_home (function_temps f) kept d = true ->
  (variadic_func f = true -> n <> va_snapshot) -> (variadic_func f = true -> d <> va_snapshot) ->
  exists b q, In b bs /\ block_point b d q /\ at_cut lin lout b n q.

Lemma frame_labels ps blocks bs : fused_blocks ps blocks = Some bs ->
  map fb_label bs = map b_label blocks.
Proof.
  unfold fused_blocks. generalize (single_proofs ps (map prepared_block blocks)).
  intro single. revert bs. induction blocks as [|b blocks IH]; intros bs Done.
  - injection Done as <-. reflexivity.
  - cbn [map all_some prepared_block b_insts] in Done.
    destruct (fused_insts _ _ _ _) in Done; [|discriminate].
    destruct (all_some _ _) as [tail|] eqn:T; [|discriminate]. injection Done as <-.
    cbn [map fb_label prepared_block b_label]. now rewrite (IH tail eq_refl).
Qed.

Lemma payload_kept f pl rc n off : HSlot off = pm_home (allocated_placement f pl rc) n ->
  has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true.
Proof.
  cbn [pm_home allocated_placement]. unfold temp_home. destruct (has_home _ _ _); congruence.
Qed.

(** The frame pass records the snapshot at both ends of the function.
    Any other temporary has a definition between those two points, so
    its range overlaps the snapshot even if neither has an explicit use. *)
Lemma snapshot_span ps bs lin lout n x : In (P,va_snapshot) ps ->
  touched n x (touch_log ps bs lin lout) -> spans_point (touch_log ps bs lin lout) va_snapshot x.
Proof.
  intros Param (ns & T & _). pose proof (log_order ps bs lin lout) as Order.
  assert (First : touched va_snapshot 0 (touch_log ps bs lin lout))
    by (apply parameter_touch; apply in_map_iff; exists (P,va_snapshot); auto).
  unfold touch_log in *. assert (Seen : existsb (fun p => class_eqb (fst p) P &&
    name_eqb (snd p) va_snapshot) ps = true) by (apply existsb_exists; exists (P,va_snapshot); now split).
  rewrite Seen in T, Order, First |- *.
  set (r := block_touches bs lin lout [] 1 [(TouchPlain (map snd ps),0)]) in *.
  exists 0, (fst r). split; [exact First|]. split; [exists [va_snapshot]; split; left; reflexivity|].
  assert (Last : forall t, In t ((TouchPlain [va_snapshot],fst r)::snd r) -> snd t <= fst r).
  { intros t [<-|I]; [reflexivity|]. inversion Order as [|? ? _ All]. now apply Forall_forall with (x:=t) in All. }
  split; [|exact (Last _ T)]. destruct T as [Eq|T].
  - injection Eq as _ E. destruct First as (ys & I & _). rewrite <- E. exact (Last _ I).
  - assert (Nonneg : forall prev p acc, 0 <= p -> Forall (fun u : touch * Z => 0 <= snd u) acc ->
        Forall (fun u => 0 <= snd u) (snd (block_touches bs lin lout prev p acc))).
    { clear -lin lout. induction bs as [|b bs IH]; intros prev p acc Pos Good; [exact Good|].
      cbn [block_touches]. apply IH; rewrite Amd64AllocatedPoints.advance_insts, Zlength_correct.
      - lia.
      - constructor; [cbn; lia|]. constructor; [cbn; lia|].
        enough (forall ins q ts, 0 <= q -> Forall (fun u : touch * Z => 0 <= snd u) ts ->
          Forall (fun u => 0 <= snd u) (snd (inst_touches ins q ts))) as H
          by (apply H; [lia|repeat constructor; auto]).
        induction ins as [|i ins Step]; intros q ts Q OK; [exact OK|].
        cbn [inst_touches fold_left fst snd]. apply Step; [lia|repeat constructor; auto]. }
    exact (proj1 (Forall_forall _ _) (Nonneg [] 1 [(TouchPlain (map snd ps),0)]
      ltac:(lia) ltac:(constructor; [reflexivity|constructor])) _ T).
Qed.

Lemma snapshot_overlap f bs lin lout n d : variadic_func f = true ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs -> temp_liveness bs = Some (lin,lout) ->
  (n = va_snapshot \/ d = va_snapshot) -> exists x, overlap f x (fun a => a = n \/ a = d).
Proof.
  intros Va F Live Either.
  assert (Param : In (P,va_snapshot) (body_params f)) by
    (unfold body_params; rewrite Va; apply in_or_app; right; now left).
  assert (Both : forall y, exists x, forall rs r, computed_ranges (body_params f) bs = Some rs ->
    In r rs -> (rg_name r = va_snapshot \/ rg_name r = y) -> rg_start r <= x <= rg_stop r).
  { intro y. destruct (in_dec decide_name y (map fst (frame_temps (body_params f) bs))) as [Y|Y].
    - destruct (definition_touch _ _ _ Y) as (x & Point). exists x. intros rs r R I E.
      eapply ranges_cover_point; [exact Live|exact R|exact I|]. destruct E as [->| ->].
      + exact (snapshot_span _ _ _ _ _ _ Param (Point lin lout)).
      + now apply spans_here.
    - exists 0. intros rs r R I [E|E].
      + eapply ranges_cover_point; [exact Live|exact R|exact I|]. rewrite E. apply spans_here, parameter_touch.
        apply in_map_iff. exists (P,va_snapshot). auto.
      + exfalso. apply Y. rewrite <- E. exact (proj1 (Amd64AllocatedCoverage.range_points _ _ _ _ R I)). }
  destruct Either as [->| ->]; [destruct (Both d) as [x H]|destruct (Both n) as [x H]].
  all: exists x; intros fs rs G _ R; rewrite F in G; injection G as <-; split;
    [exact (ranges_ordered _ _ _ R)|intros r I E; apply (H rs r R I); tauto].
Qed.

Theorem coexist_overlap md f pl rc dst n d :
  valid md = Some true -> covers_frame_writes md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> coexist f dst n d ->
  let kept := materialized f (allocated_blocks pl) in
  has_home (function_temps f) kept n = true -> has_home (function_temps f) kept d = true ->
  exists x, overlap f x (fun a => a = n \/ a = d).
Proof.
  intros V Cover M L C Both kept N D.
  destruct (fused_blocks (fn_params f) (fn_blocks f)) as [bs|] eqn:Fused;
    [|unfold lower_function in L; rewrite Fused in L; discriminate].
  destruct (temp_liveness bs) as [[lin lout]|] eqn:Live.
  2: { exists 0. intros fs rs F _ Ranges. rewrite Fused in F. injection F as <-.
       unfold temp_ranges in Ranges. rewrite Live in Ranges. discriminate. }
  assert (Cases : (variadic_func f = true /\ (n = va_snapshot \/ d = va_snapshot)) \/
    (variadic_func f = true -> n <> va_snapshot /\ d <> va_snapshot)).
  { destruct (variadic_func f); [|right; discriminate].
    destruct (decide_name n va_snapshot), (decide_name d va_snapshot); auto. }
  destruct Cases as [[Va Hidden]|Ordinary]; [exact (snapshot_overlap _ _ _ _ _ _ Va Fused Live Hidden)|].
  destruct (Cover _ _ _ _ _ _ _ _ _ M L C Fused Live Both N D
    (fun Va => proj1 (Ordinary Va)) (fun Va => proj2 (Ordinary Va))) as (b & q & B & Write & Old).
  destruct (facts _ _ V M) as (a & rest & _ & _ & Unique & _).
  rewrite <- (frame_labels _ _ _ Fused) in Unique.
  apply in_split in B as (pre & post & Split).
  exists (1 + block_points pre + q). intros fs rs F _ Ranges.
  rewrite Fused in F. injection F as <-. split; [exact (ranges_ordered _ _ _ Ranges)|].
  intros r Member [E|E].
  - apply (range_at_cut _ _ _ _ _ _ Unique Live Ranges Member pre b post Split q). now rewrite E.
  - eapply ranges_cover_point; [exact Live|exact Ranges|exact Member|].
    apply spans_here. rewrite Split, E. now apply block_touch.
Qed.

Theorem slot_aliases_from_cuts md : valid md = Some true -> plain_module md ->
  covers_frame_writes md -> slot_aliases md.
Proof.
  intros V Plain Cover f dst n d k j off M Both. unfold function_placement.
  destruct (lower_function _ _) as [pl|] eqn:L;
    [destruct (allocated_context _ _ _) as [rc|] eqn:C|];
    intros K J [N|[-> N]] [D|[-> D]]; try discriminate.
  - exfalso. destruct (coexist_overlap _ _ _ _ _ _ _ V Cover M L C Both
      (payload_kept _ _ _ _ _ N) (payload_kept _ _ _ _ _ D)) as [x Span].
    pose proof (overlapping_payloads _ _ _ _ _ _ _ _ V M L (slot_context _ _ _ _ C) Span N D) as Eq.
    destruct Both as (? & ? & ? & _ & _ & _ & Old & Def). apply Old. now rewrite Eq.
  - exfalso. exact (root_excludes_payload _ _ _ _ _ _ _ V M L (slot_context _ _ _ _ C) J D N).
  - exfalso. exact (root_excludes_payload _ _ _ _ _ _ _ V M L (slot_context _ _ _ _ C) K N D).
  - auto.
Qed.

(** ## Uses on incoming edges

    A predecessor must keep a value until its jump if the successor
    needs it on entry or a phi reads it on that edge. The frame
    solver records the latter uses by successor and then by predecessor. *)

Lemma pair_names (ps : list (name * name)) p n : In (p,n) ps ->
  let m := fold_left (fun m e => nm_add (fst e) (snd e :: names_at m (fst e)) m) ps nm_empty in
  In n (names_at m p).
Proof.
  enough (forall m, In (p,n) ps \/ In n (names_at m p) ->
    In n (names_at (fold_left (fun m e => nm_add (fst e) (snd e :: names_at m (fst e)) m) ps m) p))
    as Add by (intro H; apply Add; now left).
  induction ps as [|[a x] ps IH]; intros m H; [now destruct H|].
  cbn [fold_left fst snd]. apply IH. destruct H as [[Eq|Tail]|Old]; [|now left|].
  - injection Eq as -> ->. right. unfold names_at. rewrite nm_find_add, term_eqb_refl. now left.
  - right. unfold names_at. rewrite nm_find_add. destruct (name_eqb p a) eqn:E; [|exact Old].
    apply term_eqb_eq in E. subst a. now right.
Qed.

Lemma grouped_names (f : name -> list name) xs p : In p xs ->
  nm_find p (fold_left (fun m a => nm_add a (f a) m) xs nm_empty) = Some (f p).
Proof.
  enough (forall m, In p xs \/ nm_find p m = Some (f p) ->
    nm_find p (fold_left (fun m a => nm_add a (f a) m) xs m) = Some (f p))
    as Add by (intro H; apply Add; now left).
  induction xs as [|a xs IH]; intros m H; [now destruct H|].
  cbn [fold_left]. apply IH. rewrite nm_find_add. destruct (name_eqb p a) eqn:E.
  - apply term_eqb_eq in E. subst a. now right.
  - destruct H as [[<-|H]|H]; auto. now rewrite term_eqb_refl in E.
Qed.

Lemma phi_edge_member b p n d k pairs : In (Phi d k pairs) (fb_phis b) ->
  lookup p pairs = Some (Tmp n) -> In n (names_at (block_edge_uses b) p).
Proof.
  intros PhiDef Read. destruct (lookup_some_in _ _ _ _ Read) as (a & E & Pair).
  apply term_eqb_eq in E. subst a. unfold block_edge_uses.
  match goal with |- context[nsort (map fst ?ps)] =>
    assert (H : In (p,n) ps) end.
  { apply in_flat_map. exists (Phi d k pairs). split; [exact PhiDef|].
    apply in_flat_map. exists (p,Tmp n). split; [exact Pair|now left]. }
  unfold names_at at 1. rewrite (grouped_names (fun a => nsort (names_at _ a)) _ p).
  - apply names_present. now apply pair_names.
  - apply names_present. exact (in_map fst _ _ H).
Qed.

Lemma phi_table bs b : no_dups (map fb_label bs) = true -> In b bs -> fb_phis b <> [] ->
  nm_find (fb_label b) (phi_edge_uses bs) = Some (block_edge_uses b).
Proof.
  unfold phi_edge_uses. generalize (@nm_empty (nmap (list name))).
  induction bs as [|a bs IH]; intros m Unique B Ph; [contradiction|].
  cbn [map no_dups] in Unique. apply andb_true_iff in Unique as [Fresh U].
  cbn [fold_left]. destruct B as [<-|B]; [|now apply IH].
  destruct (fb_phis a) eqn:A; [contradiction|].
  apply negb_true_iff in Fresh. clear IH U A Ph.
  remember (nm_add (fb_label a) (block_edge_uses a) m) as start.
  assert (Hit : nm_find (fb_label a) start = Some (block_edge_uses a)).
  { subst start. now rewrite nm_find_add, term_eqb_refl. }
  clear Heqstart. revert start Hit Fresh. induction bs as [|b bs IH]; intros start Hit Fresh; auto.
  cbn [map Validate.mem] in Fresh. apply orb_false_iff in Fresh as [Other Tail].
  cbn [fold_left]. apply IH; [|exact Tail].
  destruct (fb_phis b); [exact Hit|]. now rewrite nm_find_add, Other.
Qed.

Lemma frame_exit bs lin lout b n :
  no_dups (map fb_label bs) = true -> temp_liveness bs = Some (lin,lout) -> In b bs ->
  coming (phi_edge_uses bs) lin (fb_label b) (jump_succs (fb_jump b)) n ->
  In n (names_at lout (fb_label b)).
Proof.
  intro Unique. unfold temp_liveness. fold (graph_blocks bs).
  destruct (func_cfg _) as [g|] eqn:Graph; [|discriminate].
  fold (reached (cfg_rpo g)) (traversal g bs) (inputs bs). rewrite name_rounds.
  pose proof (sorted_rounds bs (cfg_succs g) (traversal g bs) 40) as Good.
  destruct (iterate _ _ _) as [m changed]. destruct changed; [discriminate|].
  cbn [fst snd] in *. intros E B Incoming. injection E as <- <-.
  unfold names_at at 1. rewrite (by_label _ _ _ Unique B).
  rewrite (cfg_ok_succs _ _ (proj1 (func_cfg_ok _ _ Graph))).
  pose (a := mkBlock (fb_label b) [] [] (fb_jump b)).
  assert (Edge : nm_find (fb_label b) (block_succs (graph_blocks bs)) = Some (jump_succs (fb_jump b))).
  { apply (block_succs_find _ a).
    - unfold graph_blocks. now rewrite map_map.
    - apply in_map_iff. now exists b. }
  rewrite Edge. apply (proj2 (names_out _ _ _ _ (edges_valid bs) Good)). exact Incoming.
Qed.

(** ## Demand inside a fused block

    The frame solver scans instructions forward to collect reads that
    precede a definition. We run the demand argument backwards. At
    each step the solver has either recorded the read already or has
    yet to see a definition that could hide it. *)

Definition pending ev n (need : Prop) := In n (ev_gen ev) \/
  (nm_mem n (ev_defined ev) = false /\ ~ In n (ev_kill ev) /\ need).

Lemma pending_uses ns ev n last : pending ev n (In n ns \/ last) ->
  pending (fold_left use_event ns ev) n last.
Proof.
  revert ev. induction ns as [|a ns IH]; intros ev H.
  - unfold pending in *. cbn [fold_left In] in *. tauto.
  - apply IH. unfold use_event, pending in *. cbn [In] in H.
    destruct (nm_mem a (ev_defined ev)) eqn:E.
    + destruct H as [G|(Free & Old & [[->|Use]|Tail])]; try tauto. congruence.
    + cbn [ev_gen ev_defined ev_kill In]. tauto.
Qed.

Lemma pending_defs {A} (key : A -> name) xs ev n last :
  pending ev n (last /\ ~ In n (map key xs)) ->
  pending (fold_left (fun e a => def_event e (key a)) xs ev) n last.
Proof.
  revert ev. induction xs as [|a xs IH]; intros ev H.
  - unfold pending in *. cbn [fold_left] in *. tauto.
  - apply IH. unfold pending in *. cbn [map In def_event ev_gen ev_defined ev_kill] in *.
    rewrite nm_mem_add, orb_false_iff. destruct (name_eqb n (key a)) eqn:E; [|tauto].
    apply term_eqb_eq in E. subst n. tauto.
Qed.

Lemma pending_body ins ev n jump out :
  pending ev n (FD ins (In n jump \/ out) n) ->
  pending (fold_left use_event jump
    (fold_left (fun e i => fold_left (fun a d => def_event a (fst d))
      (finst_defs i) (fold_left use_event (finst_uses i) e)) ins ev)) n out.
Proof.
  revert ev. induction ins as [|i ins IH]; intros ev H; [now apply pending_uses|].
  apply IH. apply (pending_defs fst). now apply pending_uses.
Qed.

Definition end_read lout b n := In n (jump_uses (fb_jump b)) \/ In n (names_at lout (fb_label b)).

Lemma live_before_phis bs lin lout b n : no_dups (map fb_label bs) = true ->
  temp_liveness bs = Some (lin,lout) -> In b bs ->
  FD (fb_insts b) (end_read lout b n) n ->
  ~ In n (map Single.phi_name (fb_phis b)) -> In n (names_at lin (fb_label b)).
Proof.
  intros U Live B Need Old. rewrite (frame_equation _ _ _ _ _ U Live B).
  unfold block_gen_kill. cbn [fst snd]. rewrite !names_present.
  assert (Initial : pending (mkEvents nm_empty [] []) n
    (FD (fb_insts b) (end_read lout b n) n /\ ~ In n (map Single.phi_name (fb_phis b)))).
  { right. unfold nm_mem. cbn [ev_defined ev_kill In]. rewrite nm_find_empty. auto. }
  apply (pending_defs Single.phi_name) in Initial.
  assert (Ph : forall ps ev,
    fold_left (fun e p => match p with Phi d _ _ => def_event e d end) ps ev =
    fold_left (fun e p => def_event e (Single.phi_name p)) ps ev).
  { induction ps as [|[d k args] ps IH]; intro ev; [reflexivity|apply IH]. }
  rewrite Ph. unfold end_read in Initial. apply pending_body in Initial. unfold pending in Initial. tauto.
Qed.

Lemma past_definition pre rest n last : FD rest last n ->
  FD (pre ++ rest) last n \/
  exists left i right, pre = left ++ i :: right /\ In n (map fst (finst_defs i)).
Proof.
  intro Need. induction pre as [|i pre IH]; [now left|].
  destruct IH as [Earlier|(xs & j & ys & E & D)].
  - destruct (in_dec decide_name n (map fst (finst_defs i))) as [Def|Old].
    + right. exists [],i,pre. auto.
    + left. right. auto.
  - right. exists (i::xs),j,ys. now rewrite E.
Qed.

Lemma future_read rest n last : FD rest last n ->
  last \/ exists left i right, rest = left ++ i :: right /\ In n (finst_uses i).
Proof.
  induction rest as [|i rest IH]; [now left|]. intros [Use|[Later _]].
  - right. exists [],i,rest. auto.
  - destruct (IH Later) as [End|(xs & j & ys & E & U)]; [now left|].
    right. exists (i::xs),j,ys. now rewrite E.
Qed.

(** The point after a prefix is the point of its last instruction,
    or the phi point if the prefix is empty. A demand in the suffix
    supplies the right endpoint. Looking back through the prefix
    finds a definition or carries the demand to the block entry. *)
Theorem suffix_cut bs lin lout b n pre rest :
  no_dups (map fb_label bs) = true -> temp_liveness bs = Some (lin,lout) -> In b bs ->
  fb_insts b = pre ++ rest -> FD rest (end_read lout b n) n ->
  at_cut lin lout b n (Zlength pre).
Proof.
  intros U Live B Split Need.
  assert (Bounds : 0 <= Zlength pre <= exit_delta b).
  { unfold exit_delta. rewrite Split, !Zlength_correct, length_app. lia. }
  split; [exact Bounds|]. split.
  - destruct (past_definition pre _ _ _ Need) as [All|(xs & i & ys & E & Def)].
    + destruct (in_dec decide_name n (map Single.phi_name (fb_phis b))) as [Ph|Old].
      * right. exists 0. split; [left; auto|lia].
      * left. eapply live_before_phis; [exact U|exact Live|exact B|now rewrite Split|exact Old].
    + right. exists (1 + Zlength xs). split.
      * right. right. exists xs,i,(ys ++ rest). rewrite Split, E, <- app_assoc. auto.
      * rewrite E, !Zlength_correct, length_app. cbn [length]. lia.
  - destruct (future_read _ _ _ Need) as [[Jump|Out]|(xs & i & ys & E & Use)].
    + right. exists (exit_delta b). split; [right; left; auto|lia].
    + now left.
    + right. exists (1 + Zlength (pre ++ xs)). split.
      * right. right. exists (pre ++ xs),i,ys. rewrite Split, E, app_assoc. auto.
      * rewrite !Zlength_correct, length_app. lia.
Qed.

(** ## Following a needed name across blocks

    The IR names a block by its label and an instruction by the
    suffix that starts there. Fusion preserves the label, so we can
    use the frame's exit set directly at the end of each IR suffix. *)

Lemma fused_member f bs b : fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  In b (fn_blocks f) -> exists fis, fuses f b fis /\
    In (mkFBlock (b_label b) (b_phis b) fis (b_jump b)) bs.
Proof.
  unfold fused_blocks, fuses. intros F B.
  destruct (all_some_in _ _ _ _ F (in_map prepared_block _ _ B)) as (fb & Eq & Member).
  cbn [prepared_block b_label b_phis b_insts b_jump] in Eq.
  destruct (fused_insts _ _ _ _) as [fis|] eqn:E; [|discriminate].
  injection Eq as <-. exists fis. auto.
Qed.

Section Frame.
Context (md : module) (f : func) (pl : plan) (rc : rctx) (bs : list fblock)
  (lin lout : nmap (list name)) (V : valid md = Some true) (Plain : plain_module md)
  (Reads : no_dropped_reads md) (M : In (IFunc f) md)
  (L : lower_function (module_symbols md) f = Some pl)
  (C : allocated_context (module_symbols md) f pl = Some rc)
  (F : fused_blocks (fn_params f) (fn_blocks f) = Some bs)
  (Live : temp_liveness bs = Some (lin,lout)).

Local Lemma source_here b : In b (fn_blocks f) -> source_block md f pl rc bs b.
Proof. intro B. repeat split; assumption. Qed.

Lemma unique_frame_labels : no_dups (map fb_label bs) = true.
Proof.
  rewrite (frame_labels _ _ _ F). destruct (facts _ _ V M) as (a & rest & _ & _ & U & _). exact U.
Qed.

Definition frame_follows pt n :=
  match pt with
  | Snapshot _ _ => True
  | Enter l from => forall p b target, from = Some p -> find_block p (fn_blocks f) = Some b ->
      In target (jump_targets (b_jump b)) -> edge_label target = l -> In n (names_at lout p)
  | Exec l xs j => demand xs (In n (jump_uses j) \/ In n (names_at lout l)) n
  end.

Lemma predecessor_read l target p pred b n : find_block p (fn_blocks f) = Some pred ->
  In target (jump_targets (b_jump pred)) -> edge_label target = l ->
  find_block l (fn_blocks f) = Some b -> keep f pl n ->
  ((exists d k pairs, In (Phi d k pairs) (b_phis b) /\ lookup p pairs = Some (Tmp n)) \/
   (frame_follows (Exec l (b_insts b) (b_jump b)) n /\ ~ In n (map Single.phi_name (b_phis b)))) ->
  In n (names_at lout p).
Proof.
  intros Pred Target Dest Find K Use.
  destruct (find_block_in _ _ _ Pred) as [I E]. destruct (find_block_in _ _ _ Find) as [J G].
  rewrite <- G in *. subst p. destruct (fused_member _ _ _ F I) as (xs & _ & P).
  destruct (fused_member _ _ _ F J) as (ys & Fuse & B).
  apply (frame_exit _ _ _ _ _ unique_frame_labels Live P). exists (b_label b). split.
  - cbn [fb_jump]. rewrite <- Dest. destruct (b_jump pred); cbn in Target |- *; intuition congruence.
  - destruct Use as [(d & k & pairs & Def & Read)|[Next Old]].
    + right. unfold LivenessNames.edge_set.
      assert (Nonempty : b_phis b <> []) by (intro H; rewrite H in Def; contradiction).
      pose proof (phi_table _ _ unique_frame_labels B Nonempty) as Table.
      cbn [fb_label] in Table. rewrite Table. eapply phi_edge_member; [exact Def|exact Read].
    + left. apply (live_before_phis _ _ _ _ _ unique_frame_labels Live B); [|exact Old].
      exact (fused_demand _ _ _ _ _ _ _ _ _ V Plain Reads (source_here _ J) Fuse K Next).
Qed.

Lemma needed_in_frame pt n : keep f pl n -> needed f pt n ->
  (variadic_func f = true -> n <> va_snapshot) -> forall E, ready f E pt -> frame_follows pt n.
Proof.
  intros K Need. induction Need as [pt n U|l p b d k pairs n Find Def Src| |D pt dst ds n R Path Need IH Old];
    intros Ordinary Env Ready.
  - destruct pt as [| |l [|i rest] j]; try contradiction; now left.
  - intros q pred target E P T Lbl. injection E as <-. eapply predecessor_read; eauto 8.
  - exfalso. exact (Ordinary (cursor_variadic _ _ _ _ _ _ _ Ready) eq_refl).
  - specialize (IH K Ordinary _ (route_ready _ _ _ _ _ _ V M R Path)). destruct Path.
    + exact I.
    + intros p pred target E P T Lbl. eapply predecessor_read; eauto.
    + right. auto.
    + right. inversion R; subst. eapply IH; eauto.
Qed.

Lemma write_cut dst n d : coexist f dst n d -> keep f pl n -> keep f pl d ->
  (variadic_func f = true -> n <> va_snapshot) -> (variadic_func f = true -> d <> va_snapshot) ->
  exists b q, In b bs /\ block_point b d q /\ at_cut lin lout b n q.
Proof.
  intros (Dom & pt & ds & Ready & Path & Need & Old & Def) N D OldName NewName.
  pose proof (needed_in_frame _ _ N Need OldName _ (route_ready _ _ _ _ _ _ V M Ready Path)) as Next.
  destruct Path as [|l from b Find|l i rest j|]; [| | |contradiction].
  - destruct Def as [<-|[]]. exfalso. apply NewName; [now inversion Ready|reflexivity].
  - destruct (find_block_in _ _ _ Find) as [I E]. subst l.
    destruct (fused_member _ _ _ F I) as (xs & Fuse & B).
    eexists. exists 0. split; [exact B|]. split; [left; auto|].
    apply (suffix_cut _ _ _ _ _ [] xs unique_frame_labels Live B eq_refl).
    exact (fused_demand _ _ _ _ _ _ _ _ _ V Plain Reads (source_here _ I) Fuse N Next).
  - inversion Ready as [| |b k xs Find Reach Tail Bound Scope]; subst.
    pose proof (proj1 (find_block_in _ _ _ Find)) as I.
    destruct (fused_member _ _ _ F I) as (fis & Fuse & B).
    assert (Body : b_insts b = firstn k (b_insts b) ++ i :: rest)
      by (rewrite <- Tail; symmetry; apply firstn_skipn).
    destruct (fused_write md f pl rc bs b fis _ n d _ _ _ V Plain Reads
      (source_here _ I) Fuse N D Body Next Old Def) as (pre & fi & post & Eq & Write & Later).
    eexists. exists (Zlength (pre ++ [fi])). split; [exact B|]. split.
    + right. right. exists pre,fi,post. split; [exact Eq|]. split; [|now left].
      rewrite !Zlength_correct, length_app. cbn [length]. lia.
    + apply (suffix_cut _ _ _ _ _ _ post unique_frame_labels Live B); [|exact Later].
      rewrite <- app_assoc. exact Eq.
Qed.
End Frame.

Theorem frame_writes md : valid md = Some true -> plain_module md -> no_dropped_reads md ->
  covers_frame_writes md.
Proof.
  intros V Plain Reads f pl rc bs lin lout dst n d M L C F Live.
  exact (write_cut _ _ _ _ _ _ _ V Plain Reads M L C F Live dst n d).
Qed.

Theorem slots_sound md : valid md = Some true -> plain_module md -> no_dropped_reads md -> slot_aliases md.
Proof.
  intros V Plain Reads. exact (slot_aliases_from_cuts _ V Plain (frame_writes _ V Plain Reads)).
Qed.

Theorem frame_overlap_sound md : valid md = Some true -> plain_module md -> no_dropped_reads md ->
  frame_overlap md.
Proof.
  intros V Plain Reads f pl rc dst n d. exact (coexist_overlap _ _ _ _ _ _ _ V (frame_writes _ V Plain Reads)).
Qed.
