(** The frame allocator reuses a spill slot only after the last read
    of its old contents. We relate its scan of the fused blocks to
    the homes of [[temporary|temporaries]] in the located program.
    A [[root]] holds a [[capability]] and never shares an offset with
    a spilled address or scalar. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Cfg Validate Semantics Dominance.
From Backend Require Import OrderNames OrderOperations LivenessNames LivenessCells
  LivenessRounds LivenessSweep LivenessTotal.
From Backend Require OrderProof CheckGuardProof.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi Layout Regs
  Amd64Layout Amd64Lowering Amd64Survives Amd64StaticUsesLines
  Amd64AllocatedDestination Amd64AllocatedOffsets Amd64AllocatedOverlap
  Amd64AllocatedTouches Amd64AllocatedPoints Amd64AllocatedCoverage
  Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts.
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
  destruct (allocate_regs _ _ _ _) as [rm|] eqn:A; [|discriminate].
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

Lemma root_excludes_payload md f pl rc n d off :
  valid md = Some true -> In (IFunc f) md -> plain_function f = true ->
  lower_function (module_symbols md) f = Some pl ->
  context_selection (module_symbols md) f pl rc -> In (d,P) (function_temps f) ->
  HSlot off = pm_lower (allocated_placement f pl rc) d ->
  HSlot off = pm_home (allocated_placement f pl rc) n -> False.
Proof.
  intros V M Plain L C Def Root Addr. apply payload_slot in Addr.
  apply andb_true_iff in Plain as [Nonvar _]. apply negb_true_iff in Nonvar.
  unfold function_temps, body_params in Def. rewrite Nonvar in Def.
  destruct (selected_pointer_root _ _ _ _ _ _ V M L C Def) as [_ (r & Slot & Apart)].
  cbn [pm_lower allocated_placement] in Root. unfold lower_home in Root.
  destruct (has_home _ _ _) in Root; [|discriminate]. rewrite Slot in Root.
  injection Root as ->. exact (Apart n Addr).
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
  unfold demand, inputs. rewrite (by_label _ block_gen_kill _ Unique B).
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
  destruct (Cover _ _ _ _ _ _ _ _ _ M L C Fused Live Both N D) as (b & q & B & Write & Old).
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
  - exfalso. exact (root_excludes_payload _ _ _ _ _ _ _ V M (Plain f M) L (slot_context _ _ _ _ C) J D N).
  - exfalso. exact (root_excludes_payload _ _ _ _ _ _ _ V M (Plain f M) L (slot_context _ _ _ _ C) K N D).
  - auto.
Qed.
